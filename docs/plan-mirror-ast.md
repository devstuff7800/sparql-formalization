# Plan: verifying the spargebra layer with a mirror AST

## Goal

Today only `rust/core` (the optimizer on `Pat`) is verified. The spargebra glue in
`rust/optimizer/src/lib.rs` also makes decisions that matter for correctness:
- the possible/certain variable lists of black boxes,
- set or bag mode,
- blank nodes,
- ORDER BY,
- fresh variables,
- the non-determinism check,
- the printer workarounds (`canon_*`).

None of that is proved, and bag mode (the default for queries without `DISTINCT`) has no
proof at all.

At the end of this plan:

* All of that logic lives once, in `rust/core`, on an Aeneas-friendly **mirror** of
  spargebra's AST. It is extracted to Lean and proved there.
* The proofs about the existing optimizer keep going through the **Lean reference** `opt`,
  which stays. New mirror code is written **in Rust only** and proved directly against its
  Aeneas translation, with no Lean copy.
* What remains unverified is:
  - the parser, which defines what a query means,
  - a mechanical conversion between spargebra and the mirror,
  - Charon/Aeneas.
* Two runtime checks cover the unverified parts on every query; if a check fails, the query
  is returned unchanged:
  - a round trip of the conversion,
  - re-parsing the output.
* Random differential testing shrinks to a small smoke test.

## Trust boundary at the end

| Component | Status |
|-----------|--------|
| spargebra parser | trusted: defines what a query means |
| spargebra ↔ mirror conversion (glue) | unverified, checked at runtime: `from_mirror(to_mirror(q)) == q` |
| interning tables (IRIs, literals, variables, blank nodes ↔ `u32`) | unverified, covered by the same round trip |
| spargebra printer | unverified, checked at runtime: the re-parsed output's mirror must equal the core's output, up to the proved rewrites of `prints_faithfully` |
| fresh variable names (`__unbound{i}`) | unverified, a few lines (choose a name not in the variable table) |
| Charon + Aeneas | trusted; CI checks that the extraction is up to date |
| Everything else | proved in Lean |

## Phase 0: quick wins (independent of the rest)

1. **CI: check that the extraction is up to date.** Add a job that downloads the Aeneas
   nightly release of the commit pinned in `verification/lakefile.toml` (it bundles
   `charon`) and runs `verification/extract.sh --check`. Without it, `rust/core` can change
   while the proofs keep checking the old translation. See
   [decision 03](decisions/03-ci-extraction-check.md).
2. **Output check in the current glue.** After printing, re-parse the result and compare it
   with the pattern that was printed. On a mismatch, return the original query. This
   already makes the `canon_*` code fail safe, before it is moved into the core.

   *Done; finding:* an exact comparison is impossible, even for queries straight from
   spargebra's parser. The printer prints `GROUP BY` as a subquery with fresh aggregate
   variables, prints patterns under modifiers and the patterns of `CONSTRUCT`/`ASK` as
   `SELECT *` subqueries, and the parser groups joins its own way. The check therefore
   compares up to three rewrites that keep the meaning (`prints_faithfully` in
   `rust/optimizer/src/lib.rs`). In Phase 2 these rewrites move into the core with the
   printer workarounds, and are proved there.
3. **Report fallbacks.** Have `optimize` return whether it optimized or fell back, and why,
   so tests can track how often each check fires.
4. **Do not optimize queries with `EXISTS`/`NOT EXISTS`**, like queries with `RAND()`
   ([decision 02](decisions/02-expressions-no-exists.md)).
5. **Document the `LeftJoin` error reading.** `mLeftJoinP` treats a condition that raises
   an error as "not true", which is the SPARQL 1.2 draft's `Diff`, not the literal 1.1
   text. Say so in `Semantics.lean` and the README ([spec check](spec-check.md), item 2).

## Phase 1: Lean reference work (kept, extended)

1. **Generalize the payloads of the reference `Opt.Pat`.** Replace `leaf (id : Nat)` and
   `Expr.id : Nat` with type parameters (`L` for leaves, `E` for expressions). That lets the
   Rust `Pat` carry the mirror subpattern or expression itself, instead of an id into a
   table kept by the glue. The change is mechanical: `opt` never inspects ids. Update
   `Refinement.lean` to match.
2. **Bag semantics for `Pat`.** Define `Pat.evalBag` with multisets (Mathlib's `Multiset`,
   or finitely supported functions). Put it in the `verification/` package, which already
   depends on Mathlib, so the root formalization stays library-free.
3. Prove **`opt_correct_bag`**: with `bag = true`, `opt` preserves `π_N` of the bag
   semantics. Prove that the set semantics is the support of the bag semantics, so the
   existing `opt_correct` is reused for set mode.

## Phase 2: the mirror AST in `rust/core` (Rust only)

Do a **spike first**: a tiny version of each type, extracted with the pinned Aeneas, to
confirm that it accepts generic enums and moving `Box` payloads through `opt`. Without
`EXISTS`, `GraphPattern` and `Expression` are not mutually recursive.

### 2.1 Types (`rust/core/src/ast.rs`)

They follow spargebra 0.4 variant for variant, with:
- `u32` ids for IRIs and literals,
- separate id spaces for variables and blank nodes,
- linked lists instead of `Vec`.

* `GraphPattern`: `Bgp`, `Path`, `Join`, `LeftJoin`, `Filter`, `Union`, `Graph`, `Extend`,
  `Minus`, `Values`, `OrderBy`, `Project`, `Distinct`, `Reduced`, `Slice`, `Group`,
  `Service`.
* `Expression`: the compact form `Var | Bound | Const | Op(OpId, ExprList)`, where
  `OpId` separates the non-deterministic functions (`Rand`, `Uuid`, `StrUuid`, `BNode`)
  from an opaque id for every other operator and function. There is no `Exists` variant:
  `to_mirror` returns `None` for a query with `EXISTS` ([decision 02](decisions/02-expressions-no-exists.md)).
* `PropertyPathExpression`: an opaque id. The core only needs the path's subject and
  object.
* `Values` rows: lists of `Option<u32>`.
* `Group` aggregates: mirrored, so that their variables and expressions are visible.
* `Slice` start/length: carried through unchanged.
* `Query`: `Select` / `Construct` / `Ask` / `Describe`, with the template for `CONSTRUCT`.

Features that are off by default (`sparql-12`, `sep-0002`, `sep-0006`/`Lateral`):
`to_mirror` returns `None` and the query is not optimized.

### 2.2 Move the glue's logic into the core, one function at a time

Keep the differential tests green and re-extract after each step.

1. Variable sets: `pattern_vars`, `in_scope_vars` (no longer through spargebra's
   `on_in_scope_variable`), expression reads.
2. `has_nondeterministic_function`.
3. **Lowering** (`to_pat`):
   - BGPs, with blank nodes as projected-away variables,
   - the variable lists of `VALUES`, paths and `GRAPH`,
   - `GROUP`, `SLICE`, `REDUCED` and `SERVICE` as black boxes, optimized inside with
     `opt_full`,
   - ORDER BY as an always-true condition.

   With the payloads of Phase 1, a black box carries its mirror subpattern, so the glue
   keeps no table of black boxes or expressions.
4. **Raising** (`from_pat`): merging BGPs. Blank nodes keep their distinct ids. On output,
   the glue prints blank node `i` as label `b{i}`, which is injective, so labels never
   collide. This replaces the current `blank_labels` renaming.
5. **Printer canonicalization** (`canon_select` / `canon_group` / `canon_seq` /
   `canon_atom`): pure algebra rewriting. It only uses associativity of join,
   `Join(Bgp[], P) = P`, and `π_V(P) = P` when `V` contains every in-scope variable of `P`.
6. **Query root**: `optimize_select_root` and the choice of mode for `CONSTRUCT`/`ASK`.
7. **Fresh variable for an empty projection**: the glue passes an unused variable id (the
   next one in its table), and the core checks at runtime that the id does not occur in
   the query. Choosing the printed name stays in the glue.

### 2.3 What remains in `rust/optimizer`

* `to_mirror` / `from_mirror` and the interning tables: a mechanical transcription,
  possibly generated by a macro.
* The two runtime checks from the trust-boundary table, with fallback to the original query.
* The WebAssembly bindings.
* The option `preserve_order_dependent` (off by default), which leaves the inside of
  `Slice`, `Reduced` and `Group` untouched ([decision 01](decisions/01-order-and-slice.md)).
  It is passed to the core, which implements it.

## Phase 3: Lean semantics of the mirror and the proofs

1. **Semantics of the mirror** (in `verification/`, using Mathlib):
   - multisets of solutions over an RDF dataset with named graphs;
   - opaque parameters for each operator id (a function of its argument values; `None` is
     an error), each path id (a relation on terms), each aggregate, and `SERVICE`;
   - `VALUES`, `GRAPH`, `GROUP`, `Project` and `Distinct` are modelled concretely;
   - `Slice`, `Reduced`, `OrderBy` and aggregates map their input multiset to a *set of
     possible results* ([decision 01](decisions/01-order-and-slice.md)), so a query
     evaluates to a set of possible results.
2. **Locality of expressions is proved, not assumed**: an expression depends only on the
   variables it reads, by induction, given that each operator depends only on the results
   of its arguments (§17.2). This replaces the `Interp.ExprOK` assumption.
3. **The variable lists of black boxes are proved, not assumed**, for `VALUES`, paths,
   `GRAPH`, `GROUP`, `Slice` and `Reduced`. Only `SERVICE` keeps an assumption (its results
   come from outside).
4. **Spec theorems for each new Rust function**, proved against the Aeneas translation with
   `progress` and `@[progress]` lemmas. No Lean copy:
   - Lowering: the semantics of the mirror pattern, restricted as the mode requires, equals
     `Pat.eval` / `Pat.evalBag` of the lowered pattern under an interpretation built from
     the mirror semantics, and that interpretation satisfies `Pat.WF`.
   - Raising, then canonicalization: preserve the semantics.
   - Query root: correct mode selection.
5. **Top-level theorem** `optimize_query_correct`. For every query `q` without `EXISTS`
   or non-deterministic functions, the optimized query has the same **set of possible
   results** as `q`, where a possible result is:
   - for a `SELECT` without `DISTINCT`, a multiset of solutions, or a sequence with
     `ORDER BY`;
   - in the set cases (`DISTINCT`, `ASK`, `CONSTRUCT` without blank nodes, or the
     `set_semantics` option), a set of solutions.

   It also states that the core never fails (no panics).

## Phase 4: testing

* Keep the hand-written queries in `differential.rs` as a smoke test, and a short random
  run (`RANDOM_QUERIES` small) in CI.
* Add a test that the fallback rate on the hand-written queries is zero, so the runtime
  checks do not silently disable the optimizer.
* Remove the larger random campaign from the regular workflow.

## Decisions

* [01: order, `LIMIT`/`OFFSET` and order-dependent operators](decisions/01-order-and-slice.md):
  a set of possible results, proved equal; an opt-in mode that leaves the inside of
  order-dependent operators untouched.
* [02: expressions and `EXISTS`](decisions/02-expressions-no-exists.md): compact
  expression mirror; queries with `EXISTS` are not optimized.
* [03: CI extraction check](decisions/03-ci-extraction-check.md): download the pinned
  Aeneas nightly release.
* [Spec check](spec-check.md): the model against the SPARQL 1.1 text.
