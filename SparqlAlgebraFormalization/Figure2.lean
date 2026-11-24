import SparqlAlgebraFormalization.Properties

/-!
# Figure 2 of [SML10]: algebraic equivalences

All rewriting rules of Figure 2 of Schmidt, Meier, Lausen, *Foundations of SPARQL Query
Optimization*, ICDT 2010, under the rule names used in the paper.

* `A ≡ B` means `∀ D, A.eval D = B.eval D` (`Alg.Equiv`).
* `A ≡∅` means that `A` has an empty result on every document (`Alg.EquivEmpty`). This
  form is used for the rules whose right side is `∅`.
* The paper marks rules that hold only for the fragment 𝒜̃ with a tilde: (J̃Idem), (L̃Idem),
  (L̃J). They are named `JIdem`, `LIdem` and `LJ` here and take `IsTilde` hypotheses.
* A set of variables is a predicate `Var → Prop`. For example `S ∪ pVars(A)` is written
  `fun x => S x ∨ A.pVars x`.

To use a rule inside a larger expression, combine it with the congruence lemmas
`Alg.Equiv.join_left` etc. from `Properties.lean`. Chains of rules can be written with
`calc`. `Examples.lean` has a complete worked rewrite.

(FElimI) and (FElimII) are in `Lemma4.lean`.
-/

namespace SparqlAlgebra
namespace Figure2

variable {Var Term : Type}

open Alg

/-! ## Group I: idempotence and inverse -/

/-- (UIdem) `A ∪ A ≡ A`. -/
theorem UIdem (A : Alg Var Term) : union A A ≡ A := fun D => by
  funext μ
  simp only [Alg.eval, mUnion, or_self]

/-- (J̃Idem) `Ã ⋈ Ã ≡ Ã`. -/
theorem JIdem (A : Alg Var Term) (hA : A.IsTilde) : join A A ≡ A := fun D => by
  have hP := hA.incompatibility D
  funext μ
  simp only [Alg.eval, mJoin]
  apply propext
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    obtain rfl := hP a b ha hb hab
    rw [merge_self]
    exact ha
  · intro hμ
    exact ⟨μ, μ, hμ, hμ, compatible_refl μ, (merge_self μ).symm⟩

/-- (L̃Idem) `Ã ⟕ Ã ≡ Ã`. -/
theorem LIdem (A : Alg Var Term) (hA : A.IsTilde) : leftJoin A A ≡ A := fun D => by
  have hP := hA.incompatibility D
  funext μ
  simp only [Alg.eval, mLeftJoin, mUnion, mJoin, mDiff]
  apply propext
  constructor
  · rintro (⟨a, b, ha, hb, hab, rfl⟩ | ⟨hμ, hn⟩)
    · obtain rfl := hP a b ha hb hab
      rw [merge_self]
      exact ha
    · exact absurd (compatible_refl μ) (hn μ hμ)
  · intro hμ
    exact Or.inl ⟨μ, μ, hμ, hμ, compatible_refl μ, (merge_self μ).symm⟩

/-- (Inv) `A \ A ≡ ∅`. -/
theorem Inv (A : Alg Var Term) : (diff A A) ≡∅ := fun D => by
  funext μ
  simp only [Alg.eval, mDiff, mEmpty]
  apply propext
  constructor
  · rintro ⟨hμ, hn⟩
    exact absurd (compatible_refl μ) (hn μ hμ)
  · exact False.elim

/-! ## Group II: associativity, commutativity, distributivity -/

/-- (UAss) `(A₁ ∪ A₂) ∪ A₃ ≡ A₁ ∪ (A₂ ∪ A₃)`. -/
theorem UAss (A₁ A₂ A₃ : Alg Var Term) :
    union (union A₁ A₂) A₃ ≡ union A₁ (union A₂ A₃) := fun D => by
  funext μ
  simp only [Alg.eval, mUnion, or_assoc]

/-- (JAss) `(A₁ ⋈ A₂) ⋈ A₃ ≡ A₁ ⋈ (A₂ ⋈ A₃)`. -/
theorem JAss (A₁ A₂ A₃ : Alg Var Term) :
    join (join A₁ A₂) A₃ ≡ join A₁ (join A₂ A₃) := fun D => by
  funext μ
  simp only [Alg.eval, mJoin]
  apply propext
  constructor
  · rintro ⟨m, c, ⟨a, b, ha, hb, hab, rfl⟩, hc, hmc, rfl⟩
    have h := (compat_merge_iff hab).1 hmc
    exact ⟨a, merge b c, ha, ⟨b, c, hb, hc, h.2, rfl⟩,
      (compat_merge_right h.2).2 ⟨hab, h.1⟩, merge_assoc a b c⟩
  · rintro ⟨a, q, ha, ⟨b, c, hb, hc, hbc, rfl⟩, hac, rfl⟩
    have h := (compat_merge_right hbc).1 hac
    exact ⟨merge a b, c, ⟨a, b, ha, hb, h.1, rfl⟩, hc,
      (compat_merge_iff h.1).2 ⟨h.2, hbc⟩, (merge_assoc a b c).symm⟩

/-- (UComm) `A₁ ∪ A₂ ≡ A₂ ∪ A₁`. -/
theorem UComm (A₁ A₂ : Alg Var Term) : union A₁ A₂ ≡ union A₂ A₁ := fun D => by
  funext μ
  simp only [Alg.eval, mUnion, or_comm]

/-- (JComm) `A₁ ⋈ A₂ ≡ A₂ ⋈ A₁`. -/
theorem JComm (A₁ A₂ : Alg Var Term) : join A₁ A₂ ≡ join A₂ A₁ := fun D => by
  funext μ
  simp only [Alg.eval, mJoin]
  apply propext
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨b, a, hb, ha, hab.symm, merge_comm_of_compat hab⟩
  · rintro ⟨b, a, hb, ha, hba, rfl⟩
    exact ⟨a, b, ha, hb, hba.symm, merge_comm_of_compat hba⟩

/-- (JUDistR) `(A₁ ∪ A₂) ⋈ A₃ ≡ (A₁ ⋈ A₃) ∪ (A₂ ⋈ A₃)`. -/
theorem JUDistR (A₁ A₂ A₃ : Alg Var Term) :
    join (union A₁ A₂) A₃ ≡ union (join A₁ A₃) (join A₂ A₃) := fun D => by
  funext μ
  simp only [Alg.eval, mJoin, mUnion]
  apply propext
  constructor
  · rintro ⟨m, c, hm | hm, hc, hmc, rfl⟩
    · exact Or.inl ⟨m, c, hm, hc, hmc, rfl⟩
    · exact Or.inr ⟨m, c, hm, hc, hmc, rfl⟩
  · rintro (⟨m, c, hm, hc, hmc, rfl⟩ | ⟨m, c, hm, hc, hmc, rfl⟩)
    · exact ⟨m, c, Or.inl hm, hc, hmc, rfl⟩
    · exact ⟨m, c, Or.inr hm, hc, hmc, rfl⟩

/-- (JUDistL) `A₁ ⋈ (A₂ ∪ A₃) ≡ (A₁ ⋈ A₂) ∪ (A₁ ⋈ A₃)`. -/
theorem JUDistL (A₁ A₂ A₃ : Alg Var Term) :
    join A₁ (union A₂ A₃) ≡ union (join A₁ A₂) (join A₁ A₃) := fun D => by
  funext μ
  simp only [Alg.eval, mJoin, mUnion]
  apply propext
  constructor
  · rintro ⟨m, c, hm, hc | hc, hmc, rfl⟩
    · exact Or.inl ⟨m, c, hm, hc, hmc, rfl⟩
    · exact Or.inr ⟨m, c, hm, hc, hmc, rfl⟩
  · rintro (⟨m, c, hm, hc, hmc, rfl⟩ | ⟨m, c, hm, hc, hmc, rfl⟩)
    · exact ⟨m, c, hm, Or.inl hc, hmc, rfl⟩
    · exact ⟨m, c, hm, Or.inr hc, hmc, rfl⟩

/-- (MUDistR) `(A₁ ∪ A₂) \ A₃ ≡ (A₁ \ A₃) ∪ (A₂ \ A₃)`. -/
theorem MUDistR (A₁ A₂ A₃ : Alg Var Term) :
    diff (union A₁ A₂) A₃ ≡ union (diff A₁ A₃) (diff A₂ A₃) := fun D => by
  funext μ
  simp only [Alg.eval, mDiff, mUnion]
  apply propext
  constructor
  · rintro ⟨hm | hm, hn⟩
    · exact Or.inl ⟨hm, hn⟩
    · exact Or.inr ⟨hm, hn⟩
  · rintro (⟨hm, hn⟩ | ⟨hm, hn⟩)
    · exact ⟨Or.inl hm, hn⟩
    · exact ⟨Or.inr hm, hn⟩

/-- (LUDistR) `(A₁ ∪ A₂) ⟕ A₃ ≡ (A₁ ⟕ A₃) ∪ (A₂ ⟕ A₃)`. -/
theorem LUDistR (A₁ A₂ A₃ : Alg Var Term) :
    leftJoin (union A₁ A₂) A₃ ≡ union (leftJoin A₁ A₃) (leftJoin A₂ A₃) := fun D => by
  funext μ
  simp only [Alg.eval, mLeftJoin, mUnion, mJoin, mDiff]
  apply propext
  constructor
  · rintro (⟨m, c, hm | hm, hc, hmc, rfl⟩ | ⟨hm | hm, hn⟩)
    · exact Or.inl (Or.inl ⟨m, c, hm, hc, hmc, rfl⟩)
    · exact Or.inr (Or.inl ⟨m, c, hm, hc, hmc, rfl⟩)
    · exact Or.inl (Or.inr ⟨hm, hn⟩)
    · exact Or.inr (Or.inr ⟨hm, hn⟩)
  · rintro (((⟨m, c, hm, hc, hmc, rfl⟩) | ⟨hm, hn⟩) | ((⟨m, c, hm, hc, hmc, rfl⟩) | ⟨hm, hn⟩))
    · exact Or.inl ⟨m, c, Or.inl hm, hc, hmc, rfl⟩
    · exact Or.inr ⟨Or.inl hm, hn⟩
    · exact Or.inl ⟨m, c, Or.inr hm, hc, hmc, rfl⟩
    · exact Or.inr ⟨Or.inr hm, hn⟩

/-! ## Group III: projection pushing

Rules (PJPush), (PMPush) and (PLPush) use `S'' := pVars(A₁) ∩ pVars(A₂)` and
`S' := S ∪ S''`. -/

section ProjectionHelpers

/-- Two projections give the same set when they agree on every input mapping. -/
theorem mProject_congr {S T : Var → Prop} {Ω : MappingSet Var Term}
    (h : ∀ ν, Ω ν → restrict S ν = restrict T ν) : mProject S Ω = mProject T Ω := by
  funext μ
  apply propext
  constructor
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨ν, hν, h ν hν⟩
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨ν, hν, (h ν hν).symm⟩

theorem mProject_union (S : Var → Prop) (Ω₁ Ω₂ : MappingSet Var Term) :
    mProject S (mUnion Ω₁ Ω₂) = mUnion (mProject S Ω₁) (mProject S Ω₂) := by
  funext μ
  apply propext
  constructor
  · rintro ⟨ν, hν | hν, rfl⟩
    · exact Or.inl ⟨ν, hν, rfl⟩
    · exact Or.inr ⟨ν, hν, rfl⟩
  · rintro (⟨ν, hν, rfl⟩ | ⟨ν, hν, rfl⟩)
    · exact ⟨ν, Or.inl hν, rfl⟩
    · exact ⟨ν, Or.inr hν, rfl⟩

theorem restrict_restrict_of_sub {S S' : Var → Prop} (h : ∀ x, S x → S' x)
    (ν : Mapping Var Term) : restrict S (restrict S' ν) = restrict S ν := by
  rw [restrict_restrict]
  exact restrict_congr fun x _ => ⟨And.left, fun hS => ⟨hS, h x hS⟩⟩

/-- The core of (PJPush), stated for mapping sets: the domains of the results of `Ωᵢ` are
contained in `Pᵢ`, and `S'` contains `S` and `P₁ ∩ P₂`. -/
theorem mProject_join_push {Ω₁ Ω₂ : MappingSet Var Term} {P₁ P₂ S S' : Var → Prop}
    (h₁ : ∀ μ, Ω₁ μ → ∀ x, Bound μ x → P₁ x) (h₂ : ∀ μ, Ω₂ μ → ∀ x, Bound μ x → P₂ x)
    (hS : ∀ x, S x → S' x) (hP : ∀ x, P₁ x → P₂ x → S' x) :
    mProject S (mJoin Ω₁ Ω₂) = mProject S (mJoin (mProject S' Ω₁) (mProject S' Ω₂)) := by
  funext μ
  apply propext
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, rfl⟩
    refine ⟨merge (restrict S' a) (restrict S' b),
      ⟨restrict S' a, restrict S' b, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hab.restrict S' S', rfl⟩, ?_⟩
    rw [← restrict_merge, restrict_restrict_of_sub hS]
  · rintro ⟨_, ⟨_, _, ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩, hc, rfl⟩, rfl⟩
    have hab : Compatible a b := (compatible_restrict_iff fun x hxa hxb =>
      let h := hP x (h₁ a ha x hxa) (h₂ b hb x hxb); ⟨h, h⟩).1 hc
    refine ⟨merge a b, ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    rw [← restrict_merge, restrict_restrict_of_sub hS]

/-- The core of (PMPush), stated for mapping sets: `S'` contains `S`, and `S'` and `Q`
both contain `P₁ ∩ P₂`. -/
theorem mProject_diff_push {Ω₁ Ω₂ : MappingSet Var Term} {P₁ P₂ S S' Q : Var → Prop}
    (h₁ : ∀ μ, Ω₁ μ → ∀ x, Bound μ x → P₁ x) (h₂ : ∀ μ, Ω₂ μ → ∀ x, Bound μ x → P₂ x)
    (hS : ∀ x, S x → S' x) (hP : ∀ x, P₁ x → P₂ x → S' x ∧ Q x) :
    mProject S (mDiff Ω₁ Ω₂) = mProject S (mDiff (mProject S' Ω₁) (mProject Q Ω₂)) := by
  funext μ
  apply propext
  constructor
  · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
    refine ⟨restrict S' a, ⟨⟨a, ha, rfl⟩, ?_⟩, (restrict_restrict_of_sub hS a).symm⟩
    rintro _ ⟨b, hb, rfl⟩ hc
    exact hn b hb ((compatible_restrict_iff fun x hxa hxb =>
      hP x (h₁ a ha x hxa) (h₂ b hb x hxb)).1 hc)
  · rintro ⟨_, ⟨⟨a, ha, rfl⟩, hn⟩, rfl⟩
    exact ⟨a, ⟨ha, fun b hb hc => hn _ ⟨b, hb, rfl⟩ (hc.restrict S' Q)⟩,
      restrict_restrict_of_sub hS a⟩

end ProjectionHelpers

/-- (PBaseI) `π_{pVars(A) ∪ S}(A) ≡ A`. -/
theorem PBaseI (A : Alg Var Term) (S : Var → Prop) :
    proj (fun x => A.pVars x ∨ S x) A ≡ A := fun D => by
  funext μ
  simp only [Alg.eval, mProject]
  apply propext
  constructor
  · rintro ⟨ν, hν, rfl⟩
    rw [restrict_eq_self fun x hx => Or.inl (eval_pVars D A ν hν x hx)]
    exact hν
  · intro hμ
    exact ⟨μ, hμ, (restrict_eq_self fun x hx => Or.inl (eval_pVars D A μ hμ x hx)).symm⟩

/-- (PBaseII) `π_S(A) ≡ π_{S ∩ pVars(A)}(A)`. -/
theorem PBaseII (A : Alg Var Term) (S : Var → Prop) :
    proj S A ≡ proj (fun x => S x ∧ A.pVars x) A := fun D =>
  mProject_congr fun ν hν => restrict_congr fun x hx =>
    ⟨fun hS => ⟨hS, eval_pVars D A ν hν x hx⟩, And.left⟩

/-- (PFPush) `π_S(σ_R(A)) ≡ π_S(σ_R(π_{S ∪ vars(R)}(A)))`. -/
theorem PFPush (A : Alg Var Term) (S : Var → Prop) (R : Cond Var Term) :
    proj S (filter R A) ≡ proj S (filter R (proj (fun x => S x ∨ R.vars x) A)) := fun D => by
  funext μ
  simp only [Alg.eval, mProject, mSelect]
  apply propext
  have hSR : ∀ x, S x → S x ∨ R.vars x := fun _ => Or.inl
  have hR : ∀ y, R.vars y → S y ∨ R.vars y := fun _ => Or.inr
  constructor
  · rintro ⟨ν, ⟨hν, hRν⟩, rfl⟩
    exact ⟨_, ⟨⟨ν, hν, rfl⟩, (sat_restrict_iff hR).2 hRν⟩,
      (restrict_restrict_of_sub hSR ν).symm⟩
  · rintro ⟨_, ⟨⟨ν, hν, rfl⟩, hRν⟩, rfl⟩
    exact ⟨ν, ⟨hν, (sat_restrict_iff hR).1 hRν⟩, restrict_restrict_of_sub hSR ν⟩

/-- (PMerge) `π_{S₁}(π_{S₂}(A)) ≡ π_{S₁ ∩ S₂}(A)`. -/
theorem PMerge (A : Alg Var Term) (S₁ S₂ : Var → Prop) :
    proj S₁ (proj S₂ A) ≡ proj (fun x => S₁ x ∧ S₂ x) A := fun D => by
  funext μ
  simp only [Alg.eval, mProject]
  apply propext
  constructor
  · rintro ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
    exact ⟨ν, hν, restrict_restrict S₁ S₂ ν⟩
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨_, ⟨ν, hν, rfl⟩, (restrict_restrict S₁ S₂ ν).symm⟩

/-- (PUPush) `π_S(A₁ ∪ A₂) ≡ π_S(A₁) ∪ π_S(A₂)`. -/
theorem PUPush (A₁ A₂ : Alg Var Term) (S : Var → Prop) :
    proj S (union A₁ A₂) ≡ union (proj S A₁) (proj S A₂) := fun _ =>
  mProject_union S _ _

/-- (PJPush) `π_S(A₁ ⋈ A₂) ≡ π_S(π_{S'}(A₁) ⋈ π_{S'}(A₂))`, where
`S' = S ∪ (pVars(A₁) ∩ pVars(A₂))`. -/
theorem PJPush (A₁ A₂ : Alg Var Term) (S : Var → Prop) :
    let S' := fun x => S x ∨ (A₁.pVars x ∧ A₂.pVars x)
    proj S (join A₁ A₂) ≡ proj S (join (proj S' A₁) (proj S' A₂)) := fun D =>
  mProject_join_push (eval_pVars D A₁) (eval_pVars D A₂) (fun _ => Or.inl)
    (fun _ h₁ h₂ => Or.inr ⟨h₁, h₂⟩)

/-- (PMPush) `π_S(A₁ \ A₂) ≡ π_S(π_{S'}(A₁) \ π_{S''}(A₂))`, where
`S'' = pVars(A₁) ∩ pVars(A₂)` and `S' = S ∪ S''`. -/
theorem PMPush (A₁ A₂ : Alg Var Term) (S : Var → Prop) :
    let S'' := fun x => A₁.pVars x ∧ A₂.pVars x
    let S' := fun x => S x ∨ S'' x
    proj S (diff A₁ A₂) ≡ proj S (diff (proj S' A₁) (proj S'' A₂)) := fun D =>
  mProject_diff_push (eval_pVars D A₁) (eval_pVars D A₂) (fun _ => Or.inl)
    (fun _ h₁ h₂ => ⟨Or.inr ⟨h₁, h₂⟩, h₁, h₂⟩)

/-- (PLPush) `π_S(A₁ ⟕ A₂) ≡ π_S(π_{S'}(A₁) ⟕ π_{S'}(A₂))`, where
`S' = S ∪ (pVars(A₁) ∩ pVars(A₂))`. -/
theorem PLPush (A₁ A₂ : Alg Var Term) (S : Var → Prop) :
    let S' := fun x => S x ∨ (A₁.pVars x ∧ A₂.pVars x)
    proj S (leftJoin A₁ A₂) ≡ proj S (leftJoin (proj S' A₁) (proj S' A₂)) := fun D => by
  let S' : Var → Prop := fun x => S x ∨ (A₁.pVars x ∧ A₂.pVars x)
  have hS : ∀ x, S x → S' x := fun _ => Or.inl
  have hP : ∀ x, A₁.pVars x → A₂.pVars x → S' x := fun _ h₁ h₂ => Or.inr ⟨h₁, h₂⟩
  simp only [Alg.eval, mLeftJoin, mProject_union]
  rw [mProject_join_push (eval_pVars D A₁) (eval_pVars D A₂) hS hP,
    mProject_diff_push (Q := S') (eval_pVars D A₁) (eval_pVars D A₂) hS
      (fun x h₁ h₂ => ⟨hP x h₁ h₂, hP x h₁ h₂⟩)]

/-! ## Group IV: filter decomposition and elimination -/

/-- (FDecompI) `σ_{R₁ ∧ R₂}(A) ≡ σ_{R₁}(σ_{R₂}(A))`. -/
theorem FDecompI (R₁ R₂ : Cond Var Term) (A : Alg Var Term) :
    filter (.conj R₁ R₂) A ≡ filter R₁ (filter R₂ A) := fun D => by
  funext μ
  simp only [Alg.eval, mSelect, Cond.sat]
  apply propext
  constructor
  · rintro ⟨hm, h1, h2⟩
    exact ⟨⟨hm, h2⟩, h1⟩
  · rintro ⟨⟨hm, h2⟩, h1⟩
    exact ⟨hm, h1, h2⟩

/-- (FDecompII) `σ_{R₁ ∨ R₂}(A) ≡ σ_{R₁}(A) ∪ σ_{R₂}(A)`. -/
theorem FDecompII (R₁ R₂ : Cond Var Term) (A : Alg Var Term) :
    filter (.disj R₁ R₂) A ≡ union (filter R₁ A) (filter R₂ A) := fun D => by
  funext μ
  simp only [Alg.eval, mSelect, mUnion, Cond.sat]
  apply propext
  constructor
  · rintro ⟨hm, h | h⟩
    · exact Or.inl ⟨hm, h⟩
    · exact Or.inr ⟨hm, h⟩
  · rintro (⟨hm, h⟩ | ⟨hm, h⟩)
    · exact ⟨hm, Or.inl h⟩
    · exact ⟨hm, Or.inr h⟩

/-- (FReord) `σ_{R₁}(σ_{R₂}(A)) ≡ σ_{R₂}(σ_{R₁}(A))`. -/
theorem FReord (R₁ R₂ : Cond Var Term) (A : Alg Var Term) :
    filter R₁ (filter R₂ A) ≡ filter R₂ (filter R₁ A) := fun D => by
  funext μ
  simp only [Alg.eval, mSelect]
  apply propext
  constructor
  · rintro ⟨⟨hm, h2⟩, h1⟩
    exact ⟨⟨hm, h1⟩, h2⟩
  · rintro ⟨⟨hm, h1⟩, h2⟩
    exact ⟨⟨hm, h2⟩, h1⟩

/-- (FBndI) `σ_{bnd(?x)}(A) ≡ A`, if `?x ∈ cVars(A)`. -/
theorem FBndI (A : Alg Var Term) (x : Var) (hx : A.cVars x) :
    filter (.bnd x) A ≡ A := fun D => by
  funext μ
  simp only [Alg.eval, mSelect, Cond.sat]
  exact propext ⟨And.left, fun h => ⟨h, eval_cVars_bound D A μ h x hx⟩⟩

/-- (FBndII) `σ_{bnd(?x)}(A) ≡ ∅`, if `?x ∉ pVars(A)`. -/
theorem FBndII (A : Alg Var Term) (x : Var) (hx : ¬ A.pVars x) :
    (filter (.bnd x) A) ≡∅ := fun D => by
  funext μ
  simp only [Alg.eval, mSelect, Cond.sat, mEmpty]
  exact propext ⟨fun ⟨h, hb⟩ => hx (eval_pVars D A μ h x hb), False.elim⟩

/-- (FBndIII) `σ_{¬bnd(?x)}(A) ≡ ∅`, if `?x ∈ cVars(A)`. -/
theorem FBndIII (A : Alg Var Term) (x : Var) (hx : A.cVars x) :
    (filter (.neg (.bnd x)) A) ≡∅ := fun D => by
  funext μ
  simp only [Alg.eval, mSelect, Cond.sat, mEmpty]
  exact propext ⟨fun ⟨h, hn⟩ => hn (eval_cVars_bound D A μ h x hx), False.elim⟩

/-- (FBndIV) `σ_{¬bnd(?x)}(A) ≡ A`, if `?x ∉ pVars(A)`. -/
theorem FBndIV (A : Alg Var Term) (x : Var) (hx : ¬ A.pVars x) :
    filter (.neg (.bnd x)) A ≡ A := fun D => by
  funext μ
  simp only [Alg.eval, mSelect, Cond.sat]
  exact propext ⟨And.left, fun h => ⟨h, fun hb => hx (eval_pVars D A μ h x hb)⟩⟩

/-! ## Group V: filter pushing -/

/-- (FUPush) `σ_R(A₁ ∪ A₂) ≡ σ_R(A₁) ∪ σ_R(A₂)`. -/
theorem FUPush (R : Cond Var Term) (A₁ A₂ : Alg Var Term) :
    filter R (union A₁ A₂) ≡ union (filter R A₁) (filter R A₂) := fun D => by
  funext μ
  simp only [Alg.eval, mUnion, mSelect]
  apply propext
  constructor
  · rintro ⟨hm | hm, hr⟩
    · exact Or.inl ⟨hm, hr⟩
    · exact Or.inr ⟨hm, hr⟩
  · rintro (⟨hm, hr⟩ | ⟨hm, hr⟩)
    · exact ⟨Or.inl hm, hr⟩
    · exact ⟨Or.inr hm, hr⟩

/-- (FMPush) `σ_R(A₁ \ A₂) ≡ σ_R(A₁) \ A₂`. -/
theorem FMPush (R : Cond Var Term) (A₁ A₂ : Alg Var Term) :
    filter R (diff A₁ A₂) ≡ diff (filter R A₁) A₂ := fun D => by
  funext μ
  simp only [Alg.eval, mSelect, mDiff]
  exact propext ⟨fun ⟨⟨hm, hn⟩, hR⟩ => ⟨⟨hm, hR⟩, hn⟩, fun ⟨⟨hm, hR⟩, hn⟩ => ⟨⟨hm, hn⟩, hR⟩⟩

/-- The side condition of (FJPush) and (FLPush):
for all `?x ∈ vars(R)`, `?x ∈ cVars(A₁)` or `?x ∉ pVars(A₂)`. -/
def FPushCond (R : Cond Var Term) (A₁ A₂ : Alg Var Term) : Prop :=
  ∀ x, R.vars x → A₁.cVars x ∨ ¬ A₂.pVars x

/-- Under `FPushCond`, `R` has the same value on `μ₁ ∪ μ₂` and on `μ₁`. -/
theorem FPushCond.sat_iff {R : Cond Var Term} {A₁ A₂ : Alg Var Term}
    (h : FPushCond R A₁ A₂) {D : Document Term} {a b : Mapping Var Term}
    (ha : A₁.eval D a) (hb : A₂.eval D b) : R.sat (merge a b) ↔ R.sat a :=
  sat_merge_iff fun y hy => (h y hy).elim (fun hc => Or.inl (eval_cVars_bound D A₁ a ha y hc))
    (fun hp => Or.inr (eval_not_pVars D A₂ hb hp))

/-- (FJPush) `σ_R(A₁ ⋈ A₂) ≡ σ_R(A₁) ⋈ A₂`, if for all `?x ∈ vars(R)`:
`?x ∈ cVars(A₁) ∨ ?x ∉ pVars(A₂)`. -/
theorem FJPush (R : Cond Var Term) (A₁ A₂ : Alg Var Term) (hR : FPushCond R A₁ A₂) :
    filter R (join A₁ A₂) ≡ join (filter R A₁) A₂ := fun D => by
  funext μ
  simp only [Alg.eval, mSelect, mJoin]
  apply propext
  constructor
  · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩, hR'⟩
    exact ⟨a, b, ⟨ha, (hR.sat_iff ha hb).1 hR'⟩, hb, hab, rfl⟩
  · rintro ⟨a, b, ⟨ha, hRa⟩, hb, hab, rfl⟩
    exact ⟨⟨a, b, ha, hb, hab, rfl⟩, (hR.sat_iff ha hb).2 hRa⟩

/-- (FLPush) `σ_R(A₁ ⟕ A₂) ≡ σ_R(A₁) ⟕ A₂`, under the side condition of (FJPush).
Proved as in [SML10] App. C.2, from (FUPush), (FJPush) and (FMPush). -/
theorem FLPush (R : Cond Var Term) (A₁ A₂ : Alg Var Term) (hR : FPushCond R A₁ A₂) :
    filter R (leftJoin A₁ A₂) ≡ leftJoin (filter R A₁) A₂ :=
  calc filter R (leftJoin A₁ A₂)
      ≡ filter R (union (join A₁ A₂) (diff A₁ A₂)) :=
        Equiv.filter R (leftJoin_equiv_union A₁ A₂)
    _ ≡ union (filter R (join A₁ A₂)) (filter R (diff A₁ A₂)) := FUPush R _ _
    _ ≡ union (join (filter R A₁) A₂) (diff (filter R A₁) A₂) :=
        Equiv.union (FJPush R A₁ A₂ hR) (FMPush R A₁ A₂)
    _ ≡ leftJoin (filter R A₁) A₂ := (leftJoin_equiv_union _ _).symm

/-! ## Group VI: minus and left outer join rewriting -/

/-- (MReord) `(A₁ \ A₂) \ A₃ ≡ (A₁ \ A₃) \ A₂`. -/
theorem MReord (A₁ A₂ A₃ : Alg Var Term) :
    diff (diff A₁ A₂) A₃ ≡ diff (diff A₁ A₃) A₂ := fun D => by
  funext μ
  simp only [Alg.eval, mDiff]
  exact propext ⟨fun ⟨⟨h, h₂⟩, h₃⟩ => ⟨⟨h, h₃⟩, h₂⟩, fun ⟨⟨h, h₃⟩, h₂⟩ => ⟨⟨h, h₂⟩, h₃⟩⟩

/-- (MMUCorr) `(A₁ \ A₂) \ A₃ ≡ A₁ \ (A₂ ∪ A₃)`. -/
theorem MMUCorr (A₁ A₂ A₃ : Alg Var Term) :
    diff (diff A₁ A₂) A₃ ≡ diff A₁ (union A₂ A₃) := fun D => by
  funext μ
  simp only [Alg.eval, mDiff, mUnion]
  apply propext
  constructor
  · rintro ⟨⟨h, h₂⟩, h₃⟩
    exact ⟨h, fun ν hν => hν.elim (h₂ ν) (h₃ ν)⟩
  · rintro ⟨h, h₂₃⟩
    exact ⟨⟨h, fun ν hν => h₂₃ ν (Or.inl hν)⟩, fun ν hν => h₂₃ ν (Or.inr hν)⟩

/-- (MJ) `A₁ \ A₂ ≡ A₁ \ (A₁ ⋈ A₂)`. -/
theorem MJ (A₁ A₂ : Alg Var Term) : diff A₁ A₂ ≡ diff A₁ (join A₁ A₂) := fun D => by
  funext μ
  simp only [Alg.eval, mDiff, mJoin]
  apply propext
  constructor
  · rintro ⟨h, hn⟩
    refine ⟨h, ?_⟩
    rintro _ ⟨a, b, _, hb, hab, rfl⟩ hc
    exact hn b hb ((compat_merge_right hab).1 hc).2
  · rintro ⟨h, hn⟩
    refine ⟨h, fun ν hν hc => hn _ ⟨μ, ν, h, hν, hc, rfl⟩ ?_⟩
    exact (compat_merge_right hc).2 ⟨compatible_refl μ, hc⟩

/-- (L̃J) `Ã₁ ⟕ Ã₂ ≡ Ã₁ ⟕ (Ã₁ ⋈ Ã₂)`. Proved as in [SML10] App. C.2, from (J̃Idem),
(JAss) and (MJ). Only `Ã₁` must be in 𝒜̃. -/
theorem LJ (A₁ A₂ : Alg Var Term) (h₁ : A₁.IsTilde) :
    leftJoin A₁ A₂ ≡ leftJoin A₁ (join A₁ A₂) :=
  calc leftJoin A₁ A₂
      ≡ union (join A₁ A₂) (diff A₁ A₂) := leftJoin_equiv_union A₁ A₂
    _ ≡ union (join A₁ (join A₁ A₂)) (diff A₁ (join A₁ A₂)) := by
        refine Equiv.union ?_ (MJ A₁ A₂)
        calc join A₁ A₂ ≡ join (join A₁ A₁) A₂ := ((JIdem A₁ h₁).join_left A₂).symm
          _ ≡ join A₁ (join A₁ A₂) := JAss A₁ A₁ A₂
    _ ≡ leftJoin A₁ (join A₁ A₂) := (leftJoin_equiv_union _ _).symm

/-- (FLBndI) `σ_{¬bnd(?x)}(A₁ ⟕ A₂) ≡ A₁ \ A₂`, if `?x ∈ cVars(A₂) \ pVars(A₁)`.
Proved as in [SML10] App. C.2, from (FUPush), (FBndIII) and (FBndIV). -/
theorem FLBndI (A₁ A₂ : Alg Var Term) (x : Var) (hx₂ : A₂.cVars x) (hx₁ : ¬ A₁.pVars x) :
    filter (.neg (.bnd x)) (leftJoin A₁ A₂) ≡ diff A₁ A₂ :=
  calc filter (.neg (.bnd x)) (leftJoin A₁ A₂)
      ≡ filter (.neg (.bnd x)) (union (join A₁ A₂) (diff A₁ A₂)) :=
        Equiv.filter _ (leftJoin_equiv_union A₁ A₂)
    _ ≡ union (filter (.neg (.bnd x)) (join A₁ A₂)) (filter (.neg (.bnd x)) (diff A₁ A₂)) :=
        FUPush _ _ _
    _ ≡ filter (.neg (.bnd x)) (diff A₁ A₂) :=
        EquivEmpty.union_left (FBndIII (join A₁ A₂) x (Or.inr hx₂)) _
    _ ≡ diff A₁ A₂ := FBndIV (diff A₁ A₂) x hx₁

/-- (FLBndII) `σ_{bnd(?x)}(A₁ ⟕ A₂) ≡ A₁ ⋈ A₂`, if `?x ∈ cVars(A₂) \ pVars(A₁)`.
Proved as in [SML10] App. C.2, from (FUPush), (FBndII) and (FBndI). -/
theorem FLBndII (A₁ A₂ : Alg Var Term) (x : Var) (hx₂ : A₂.cVars x) (hx₁ : ¬ A₁.pVars x) :
    filter (.bnd x) (leftJoin A₁ A₂) ≡ join A₁ A₂ :=
  calc filter (.bnd x) (leftJoin A₁ A₂)
      ≡ filter (.bnd x) (union (join A₁ A₂) (diff A₁ A₂)) :=
        Equiv.filter _ (leftJoin_equiv_union A₁ A₂)
    _ ≡ union (filter (.bnd x) (join A₁ A₂)) (filter (.bnd x) (diff A₁ A₂)) := FUPush _ _ _
    _ ≡ filter (.bnd x) (join A₁ A₂) :=
        EquivEmpty.union_right _ (FBndII (diff A₁ A₂) x hx₁)
    _ ≡ join A₁ A₂ := FBndI (join A₁ A₂) x (Or.inr hx₂)

end Figure2
end SparqlAlgebra
