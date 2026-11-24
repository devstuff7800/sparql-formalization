import SparqlAlgebraFormalization.Lemma4

/-!
# Worked rewrites

Two examples of proving that a query rewrite preserves results, using the rules of
`Figure2` together with the congruence lemmas from `Properties.lean`.
-/

namespace SparqlAlgebra
namespace Examples

open Alg Figure2

/-! ## Example 9 of [SML10]: from `OPTIONAL` + `!bound` to `\`

The SPARQL query

```sparql
SELECT * WHERE {
  ?p :type :Person
  OPTIONAL { ?p :type :Person . ?p :name ?n }
  FILTER (!bound(?n))
}
```

is translated to `C₁ := σ_{¬bnd(?n)}(⟦t₁⟧ ⟕ (⟦t₁⟧ ⋈ ⟦t₂⟧))`, where `t₁ = (?p, type, Person)`
and `t₂ = (?p, name, ?n)`. By (L̃J) and (FLBndI), `C₁ ≡ ⟦t₁⟧ \ ⟦t₂⟧`. -/

/-- `(?p, type, Person)`. -/
def t₁ : TriplePattern String String := ⟨.inl "p", .inr "type", .inr "Person"⟩
/-- `(?p, name, ?n)`. -/
def t₂ : TriplePattern String String := ⟨.inl "p", .inr "name", .inl "n"⟩

/-- `C₁` of Example 9. -/
def C₁ : Alg String String :=
  filter (.neg (.bnd "n")) (leftJoin (tp t₁) (join (tp t₁) (tp t₂)))

/-- `C₁^opt` of Example 9. -/
def C₁opt : Alg String String := diff (tp t₁) (tp t₂)

theorem example9 : C₁ ≡ C₁opt :=
  calc C₁
      ≡ filter (.neg (.bnd "n")) (leftJoin (tp t₁) (tp t₂)) :=
        Equiv.filter _ (LJ (tp t₁) (tp t₂) (.tp t₁)).symm
    _ ≡ C₁opt :=
        FLBndI (tp t₁) (tp t₂) "n"
          (show t₂.vars "n" from Or.inr (Or.inr rfl))
          (by simp [Alg.pVars, TriplePattern.vars, t₁])

/-! ## A generic rewrite: push a filter into a join, then distribute

`σ_R(A₁ ⋈ (A₂ ∪ A₃)) ≡ (σ_R(A₁) ⋈ A₂) ∪ (σ_R(A₁) ⋈ A₃)` when every variable of `R` is
certain in `A₁`. -/

theorem filter_join_union {Var Term : Type} (R : Cond Var Term) (A₁ A₂ A₃ : Alg Var Term)
    (hR : ∀ x, R.vars x → A₁.cVars x) :
    filter R (join A₁ (union A₂ A₃)) ≡
      union (join (filter R A₁) A₂) (join (filter R A₁) A₃) :=
  calc filter R (join A₁ (union A₂ A₃))
      ≡ join (filter R A₁) (union A₂ A₃) := FJPush R A₁ _ fun x hx => Or.inl (hR x hx)
    _ ≡ union (join (filter R A₁) A₂) (join (filter R A₁) A₃) := JUDistL _ _ _

end Examples
end SparqlAlgebra
