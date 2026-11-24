import SparqlAlgebraFormalization.Figure2

/-!
# Figure 1 of [SML08] (arXiv:0812.3788), derived from [SML10]

The earlier version of the paper lists its rules in Figure 1. Each one is a special case
of a rule in Figure 2 of [SML10], and this file derives each one from its [SML10]
counterpart. New proofs should use `Figure2` directly. This file shows that the earlier
formalization still holds under the new definitions.

| [SML08] Fig. 1 | [SML10] Fig. 2 | what [SML10] changes                          |
|----------------|----------------|-----------------------------------------------|
| JIdem, LIdem   | J̃Idem, L̃Idem   | fragment 𝒜⁻ widened to 𝒜̃                       |
| SUPush         | FUPush         | renamed                                       |
| SDecompI/II    | FDecompI/II    | renamed                                       |
| SReord         | FReord         | renamed                                       |
| BndI–IV        | FBndI–IV       | `safeVars` = `cVars`; `vars` → `pVars`        |
| BndV           | FLBndII        | `vars(A₁)` → `pVars(A₁)`                      |
| SJPush, SLPush | FJPush, FLPush | `vars(R) ⊆ cVars(A₁)` → `FPushCond`           |
| SMPush         | FMPush         | side condition dropped                        |

The remaining rules (UIdem, Inv, UAss, JAss, UComm, JComm, JUDistR, JUDistL, MUDistR,
LUDistR) have the same name and statement in both versions.
-/

namespace SparqlAlgebra
namespace Figure1

variable {Var Term : Type}

open Alg

/-- Proposition 1 of [SML08]: 𝒜⁻ expressions have the incompatibility property. -/
theorem isMinus_incompat {A : Alg Var Term} (hA : A.IsMinus) : A.HasIncompatibilityProperty :=
  hA.isTilde.incompatibility

/-! ## Group I -/

theorem UIdem (A : Alg Var Term) : union A A ≡ A := Figure2.UIdem A
theorem JIdem (A : Alg Var Term) (hA : A.IsMinus) : join A A ≡ A := Figure2.JIdem A hA.isTilde
theorem LIdem (A : Alg Var Term) (hA : A.IsMinus) : leftJoin A A ≡ A :=
  Figure2.LIdem A hA.isTilde
theorem Inv (A : Alg Var Term) : (diff A A) ≡∅ := Figure2.Inv A

/-! ## Groups II–IV -/

theorem UAss (A₁ A₂ A₃ : Alg Var Term) : union (union A₁ A₂) A₃ ≡ union A₁ (union A₂ A₃) :=
  Figure2.UAss A₁ A₂ A₃
theorem JAss (A₁ A₂ A₃ : Alg Var Term) : join (join A₁ A₂) A₃ ≡ join A₁ (join A₂ A₃) :=
  Figure2.JAss A₁ A₂ A₃
theorem UComm (A₁ A₂ : Alg Var Term) : union A₁ A₂ ≡ union A₂ A₁ := Figure2.UComm A₁ A₂
theorem JComm (A₁ A₂ : Alg Var Term) : join A₁ A₂ ≡ join A₂ A₁ := Figure2.JComm A₁ A₂
theorem JUDistR (A₁ A₂ A₃ : Alg Var Term) :
    join (union A₁ A₂) A₃ ≡ union (join A₁ A₃) (join A₂ A₃) := Figure2.JUDistR A₁ A₂ A₃
theorem JUDistL (A₁ A₂ A₃ : Alg Var Term) :
    join A₁ (union A₂ A₃) ≡ union (join A₁ A₂) (join A₁ A₃) := Figure2.JUDistL A₁ A₂ A₃
theorem MUDistR (A₁ A₂ A₃ : Alg Var Term) :
    diff (union A₁ A₂) A₃ ≡ union (diff A₁ A₃) (diff A₂ A₃) := Figure2.MUDistR A₁ A₂ A₃
theorem LUDistR (A₁ A₂ A₃ : Alg Var Term) :
    leftJoin (union A₁ A₂) A₃ ≡ union (leftJoin A₁ A₃) (leftJoin A₂ A₃) :=
  Figure2.LUDistR A₁ A₂ A₃

/-! ## Group V: filter decomposition and elimination -/

theorem SUPush (R : Cond Var Term) (A₁ A₂ : Alg Var Term) :
    filter R (union A₁ A₂) ≡ union (filter R A₁) (filter R A₂) := Figure2.FUPush R A₁ A₂
theorem SDecompI (R₁ R₂ : Cond Var Term) (A : Alg Var Term) :
    filter (.conj R₁ R₂) A ≡ filter R₁ (filter R₂ A) := Figure2.FDecompI R₁ R₂ A
theorem SDecompII (R₁ R₂ : Cond Var Term) (A : Alg Var Term) :
    filter (.disj R₁ R₂) A ≡ union (filter R₁ A) (filter R₂ A) := Figure2.FDecompII R₁ R₂ A
theorem SReord (R₁ R₂ : Cond Var Term) (A : Alg Var Term) :
    filter R₁ (filter R₂ A) ≡ filter R₂ (filter R₁ A) := Figure2.FReord R₁ R₂ A

/-- (BndI) `σ_{bnd(?x)}(A) ≡ A`, if `?x ∈ safeVars(A)`. -/
theorem BndI (A : Alg Var Term) (x : Var) (hx : A.cVars x) : filter (.bnd x) A ≡ A :=
  Figure2.FBndI A x hx

/-- (BndII) `σ_{bnd(?x)}(A) ≡ ∅`, if `?x ∉ vars(A)`. -/
theorem BndII (A : Alg Var Term) (x : Var) (hx : ¬ A.vars x) : (filter (.bnd x) A) ≡∅ :=
  Figure2.FBndII A x fun h => hx (A.pVars_sub_vars x h)

/-- (BndIII) `σ_{¬bnd(?x)}(A) ≡ ∅`, if `?x ∈ safeVars(A)`. -/
theorem BndIII (A : Alg Var Term) (x : Var) (hx : A.cVars x) :
    (filter (.neg (.bnd x)) A) ≡∅ :=
  Figure2.FBndIII A x hx

/-- (BndIV) `σ_{¬bnd(?x)}(A) ≡ A`, if `?x ∉ vars(A)`. -/
theorem BndIV (A : Alg Var Term) (x : Var) (hx : ¬ A.vars x) :
    filter (.neg (.bnd x)) A ≡ A :=
  Figure2.FBndIV A x fun h => hx (A.pVars_sub_vars x h)

/-- (BndV) `σ_{bnd(?x)}(A₁ ⟕ A₂) ≡ A₁ ⋈ A₂`, if `?x ∈ safeVars(A₂) \ vars(A₁)`. -/
theorem BndV (A₁ A₂ : Alg Var Term) (x : Var) (hx₂ : A₂.cVars x) (hx₁ : ¬ A₁.vars x) :
    filter (.bnd x) (leftJoin A₁ A₂) ≡ join A₁ A₂ :=
  Figure2.FLBndII A₁ A₂ x hx₂ fun h => hx₁ (A₁.pVars_sub_vars x h)

/-! ## Group VI: filter pushing -/

/-- (SJPush) `σ_R(A₁ ⋈ A₂) ≡ σ_R(A₁) ⋈ A₂`, if `vars(R) ⊆ safeVars(A₁)`. -/
theorem SJPush (R : Cond Var Term) (A₁ A₂ : Alg Var Term) (hR : ∀ y, R.vars y → A₁.cVars y) :
    filter R (join A₁ A₂) ≡ join (filter R A₁) A₂ :=
  Figure2.FJPush R A₁ A₂ fun y hy => Or.inl (hR y hy)

/-- (SMPush) `σ_R(A₁ \ A₂) ≡ σ_R(A₁) \ A₂`. [SML08] requires `vars(R) ⊆ safeVars(A₁)`;
[SML10] shows that the condition is not needed. -/
theorem SMPush (R : Cond Var Term) (A₁ A₂ : Alg Var Term) (_hR : ∀ y, R.vars y → A₁.cVars y) :
    filter R (diff A₁ A₂) ≡ diff (filter R A₁) A₂ :=
  Figure2.FMPush R A₁ A₂

/-- (SLPush) `σ_R(A₁ ⟕ A₂) ≡ σ_R(A₁) ⟕ A₂`, if `vars(R) ⊆ safeVars(A₁)`. -/
theorem SLPush (R : Cond Var Term) (A₁ A₂ : Alg Var Term) (hR : ∀ y, R.vars y → A₁.cVars y) :
    filter R (leftJoin A₁ A₂) ≡ leftJoin (filter R A₁) A₂ :=
  Figure2.FLPush R A₁ A₂ fun y hy => Or.inl (hR y hy)

end Figure1
end SparqlAlgebra
