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
* **Filters are two-valued** ([SML10] Def. 10). SPARQL 1.1 (§17.2) makes an unbound variable
  an error, so `¬(?x = c)` with `?x` unbound is *true* here and *error* (the solution is
  dropped) in SPARQL 1.1.
