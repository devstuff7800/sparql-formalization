# sparql-algebra-formalization

A Lean 4 formalization (no external libraries) of the SPARQL set algebra and its
algebraic equivalences, following

* **[SML10]** M. Schmidt, M. Meier, G. Lausen. *Foundations of SPARQL Query Optimization.*
  ICDT 2010. <https://www.openproceedings.org/2010/conf/icdt/Schmidt0L10.pdf> (primary)
* **[SML08]** the earlier arXiv version, <https://arxiv.org/abs/0812.3788>
* **[SPARQL11]** *SPARQL 1.1 Query Language*, W3C Rec. 2013,
  <https://www.w3.org/TR/sparql11-query/>

Build with `lake build`.

## Layout

| File | Contents |
|------|----------|
| `Algebra.lean`    | **Definitions only.** Mappings, `⋈ ∪ \ ⟕ σ π` (Def. 3), filter conditions (Def. 10), semantics `Alg.eval` (Def. 4), `cVars` (Def. 6), `pVars` (Def. 17), incompatibility property and fragment 𝒜̃ (Defs. 7–8), `A ≡ B`, `A ≡∅`, substitution `A^v_{?x}` |
| `Properties.lean` | Supporting results: Prop. 1 (`eval_cVars_bound`), Prop. 2 (`eval_pVars`), Lemma 2 (`Alg.IsTilde.incompatibility`), `≡` is an equivalence and a congruence, lemmas for `≡∅` |
| `Figure2.lean`    | All 37 rules of [SML10] Fig. 2, groups I–VI |
| `Lemma4.lean`     | (FElimI), (FElimII) |
| `Figure1.lean`    | The rules of [SML08] Fig. 1, each derived from its Fig. 2 counterpart |
| `Examples.lean`   | Worked rewrites, including Example 9 of [SML10] |
| `Optimizer/Semantics.lean`  | Algebra of the optimizer: SPARQL 1.1 `LeftJoin` with condition, `MINUS`, `Extend`, `Filter`, opaque expressions and black-box leaves (`Pat`, `Pat.eval`, `Pat.pv`, `Pat.cv`) |
| `Optimizer/ProjLemmas.lean` | Projection lemmas behind the rewrites: drop an `OPTIONAL` (`mLeftJoinP_drop`, `Figure2.OptElim`), remove a projection (`mProject_elim`, `Figure2.PElim`), drop a `BIND` (`mExtend_elim`) |
| `Optimizer/Optimize.lean`   | The reference optimizer `opt` and its correctness theorem `opt_correct` |

The query optimizer is described in [its own section](#verified-query-optimizer).

## Using the rules

Every rule has the form `A ≡ B`, which means `∀ D, A.eval D = B.eval D`. The side
conditions of the paper are hypotheses of the theorem. Steps can be chained with `calc`.
A rule can be applied to a subexpression with the congruence lemmas
(`Alg.Equiv.join_left`, `.filter`, `.proj`, …):

```lean
theorem example9 : C₁ ≡ C₁opt :=
  calc C₁
      ≡ filter (.neg (.bnd "n")) (leftJoin (tp t₁) (tp t₂)) :=
        Equiv.filter _ (LJ (tp t₁) (tp t₂) (.tp t₁)).symm
    _ ≡ C₁opt := FLBndI (tp t₁) (tp t₂) "n" _ _
```

## Differences from SPARQL 1.1

These are documented in detail at the top of `Algebra.lean`.

* **Set semantics.** Results are sets, which matches `SELECT DISTINCT`. By [SML10] Thm. 7,
  every Fig. 2 rule except (UIdem) and (FDecompII) also holds under SPARQL's bag semantics.
  That result is not formalized here.
* **`\` is not SPARQL 1.1 `MINUS`.** `\` is `Diff(Ω₁, Ω₂, true)` (§18.5). `MINUS` also keeps
  mappings whose domain is disjoint from that of every mapping in `Ω₂`.
* **`⟕` is `LeftJoin(Ω₁, Ω₂, true)`.** `OPTIONAL { … FILTER F }` is `LeftJoin(…, F)`, which
  is not the same as `σ_F(Ω₁ ⟕ Ω₂)`.
* **`LeftJoin` with a condition that raises an error.** The optimizer's semantics
  (`mLeftJoinP`) keeps the left solution when the condition raises an error for every
  compatible right solution, as the SPARQL 1.2 draft's `Diff` does and as engines do. The
  SPARQL 1.1 text of `Diff` drops it. The `OPTIONAL`-dropping rewrite relies on the 1.2
  reading (`docs/spec-check.md`, item 2).
* **Filters are two-valued** ([SML10] Def. 10). SPARQL 1.1 (§17.2) makes an unbound variable
  an error, so `¬(?x = c)` with `?x` unbound is *true* here and *error* (the solution is
  dropped) in SPARQL 1.1.

## Verified query optimizer

The optimizations of `query-util.ts` in
[multicardinal-table](https://github.com/LUMII-Syslab/multicardinal-table/blob/master/src/query-util.ts),
dropping useless `OPTIONAL`s and flattening subqueries, are reimplemented and verified in
three layers:

| Directory | Contents |
|-----------|----------|
| `SparqlAlgebraFormalization/Optimizer/` | Reference implementation `SparqlAlgebra.Opt.opt` in Lean and its correctness proof |
| `rust/core/` | Crate `sparql-opt-core`: the same optimizer in Rust, written for Aeneas (enums, `Box`, recursion, `u32` comparisons only) |
| `verification/` | Lean translation of `rust/core` by Charon and Aeneas (`SparqlOptCore/`, generated) and the proof that it computes the reference optimizer (`SparqlOptVerification/`) |
| `rust/optimizer/` | Crate `sparql-optimizer`: conversion between [`spargebra`](https://crates.io/crates/spargebra) queries and the core, plus WebAssembly bindings. Not verified; tested against a SPARQL engine |

### What is proved

`opt bag N p` is told which variables `N` of the result of `p` are used. For every RDF
document and every interpretation of the expressions and black boxes in `p` that satisfies
`Pat.WF` (below), it returns `p'` with

    π_N(⟦p'⟧) = π_N(⟦p⟧)                                   (SparqlAlgebra.Opt.opt_correct)

and `optFull` (`N` = all variables of `p`) returns a pattern with exactly the same results.
`verification/SparqlOptVerification/Refinement.lean` proves that the Rust functions never
fail and compute `opt`/`optFull` (`sparql_opt_core.opt_eq`, `opt_full_eq`), and
`Correctness.lean` combines the two (`sparql_opt_core.opt_correct`, `opt_full_correct`).
These theorems use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

The rewrites, with the conditions under which they are applied:

* **Drop `A OPTIONAL { B }` to `A`** when every variable of `N` that `B` can bind is certainly
  bound by `A`. This is a weaker, sound version of `dropUselessOptionals`, which only checks
  that the optional's variables are not used elsewhere. If `A` can leave a shared variable
  unbound, the optional can bind it, and the results differ.
* **Remove a projection `{ SELECT S { A } }`** when every variable of `N` that `A` can bind is
  in `S`. This covers both cases of `flattenUselessSubqueries` and the "TODO" one, and avoids
  variable capture: a variable hidden by the subquery stays hidden if a sibling uses it.
* **Remove an unused `BIND`**, and a `DISTINCT` under a `DISTINCT`.

### Preconditions and modelling assumptions

* **Set semantics.** The proofs are about sets of solutions, i.e. `SELECT DISTINCT`.
  Dropping an `OPTIONAL` or a `DISTINCT` can change the number of copies of a solution, so
  `sparql-optimizer` does it only under `DISTINCT`, in `ASK`, in `CONSTRUCT` without blank
  nodes in the template, or everywhere with the option `set_semantics`. Elsewhere it calls
  the core with `bag = true`, which only removes projections and `BIND`s. That these keep
  multiplicities is argued but not formalized. (`query-util.ts` drops optionals of
  non-`DISTINCT` queries, which can change the number of results.)
* **Expressions are deterministic and local** (`Interp.ExprOK`): an expression's value
  depends only on the variables it reads. Queries with `RAND()`, `UUID()`, `STRUUID()` or
  `BNODE()` are not optimized.
* **No `EXISTS`.** Queries with `EXISTS` or `NOT EXISTS` are not optimized: SPARQL 1.1
  defines them by substituting the current solution into the pattern, and engines interpret
  that differently (`docs/decisions/02-expressions-no-exists.md`).
* **Black boxes** (`Interp.LeafOK`): property paths, `VALUES`, `GRAPH`, `SERVICE`,
  `GROUP BY`, `LIMIT`/`OFFSET`, `REDUCED`, … are leaves with a list of variables they can
  bind and a list they certainly bind. The glue computes these lists; their correctness is
  an assumption, as is the correctness of the glue in general. Subpatterns of black boxes
  are optimized separately with `optFull`.
* **Blank nodes** in a basic graph pattern are modelled as variables hidden by a projection.
* **Printing is checked at run time.** spargebra does not print every pattern faithfully,
  so the glue rewrites the optimized pattern before printing. `optimize` then prints the
  result, parses it again and compares it with the optimized query, up to rewrites that keep
  the meaning (associativity of join, `SELECT *` projections, how spargebra prints
  `GROUP BY`). If they differ, the original query is returned. `optimize_with_report` says
  whether and why a query was returned unchanged.

### Building and testing

```bash
lake build                                       # reference implementation and its proof
cd verification && lake build                    # refinement proof (needs Aeneas + Mathlib)
cd rust && cargo test --release                  # differential tests against spareval
cd rust && cargo build --release --target wasm32-unknown-unknown -p sparql-optimizer --features wasm
```

`verification/extract.sh` regenerates `verification/SparqlOptCore/` from `rust/core`
(`--check` verifies that it is up to date); it needs `charon` and `aeneas` built from the
Aeneas commit pinned in `verification/lakefile.toml`. `verification/install-aeneas.sh DIR`
downloads them from that commit's nightly release (Linux x86-64) and installs the Rust
toolchain Charon needs; CI uses it to run `extract.sh --check`.

The differential tests (`rust/optimizer/tests/differential.rs`) evaluate hand-written and
random queries before and after optimization on random datasets with
[`spareval`](https://crates.io/crates/spareval), comparing multisets of solutions (sets with
`set_semantics`). `RANDOM_QUERIES` and `RANDOM_SEED` set the number of random queries and
the seed.

From JavaScript (after `wasm-bindgen --target web` or `wasm-pack`):

```js
import init, { optimize } from "./sparql_optimizer.js";
await init();
optimize("SELECT DISTINCT ?x WHERE { ?x a ?c OPTIONAL { ?x ?p ?o } }");
// "SELECT DISTINCT ?x WHERE { ?x <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> ?c . }"
optimize(query, true); // set_semantics: also drop OPTIONALs in queries without DISTINCT
```

### Playground

`web/` is a small browser front end (TypeScript, no framework, built with Vite): type a
query and see the optimized query, optionally as a diff against the parsed input. It needs
`wasm-pack` and the `wasm32-unknown-unknown` target.

```bash
cd web && npm install
npm run dev      # builds the wasm package into web/pkg and starts the dev server
npm run build    # static site in web/dist
```
