import SparqlAlgebraFormalization.Lemmas

/-!
# Figure 1: SPARQL algebra equivalences

Formalizes the rewriting rules of Figure 1 of Schmidt, Meier, Lausen,
*Foundations of SPARQL Query Optimization* (arXiv:0812.3788).
Each rule is stated as an equality of mapping sets, `Alg.eval D _ = Alg.eval D _`,
for every document `D`. Rules that depend on the fragment 𝔸⁻ take the hypothesis
`A.IsMinus`, and the `safeVars` / `vars` side conditions are stated as hypotheses.

The key auxiliary result is
Proposition 1 (the incompatibility property of 𝔸⁻): distinct mappings produced by a
𝔸⁻-expression are incompatible. It is `isMinus_pairwise` below.
-/

namespace SparqlAlgebra
namespace Figure1

variable {Var Term : Type}

/-! ## Incompatibility property (Proposition 1) -/

/-- The incompatibility property: distinct mappings in `Ω` are incompatible. -/
def Pairwise (Ω : MappingSet Var Term) : Prop :=
  ∀ μ ν, Ω μ → Ω ν → Compatible μ ν → μ = ν

theorem tp_pairwise (t : TriplePattern Var Term) (D : Document Term) :
    Pairwise (t.eval D) := by
  intro μ ν hμ hν hc
  obtain ⟨hμ1, _⟩ := hμ
  obtain ⟨hν1, _⟩ := hν
  exact eq_of_same_dom hμ1 hν1 hc

theorem join_pairwise {Ω₁ Ω₂ : MappingSet Var Term} (hA : Pairwise Ω₁) (hB : Pairwise Ω₂) :
    Pairwise (mJoin Ω₁ Ω₂) := by
  intro μ ν hμ hν hc
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hμ
  obtain ⟨a', b', ha', hb', hab', rfl⟩ := hν
  have e1 : a = a' := hA a a' ha ha'
    (fun x p q hp hq => hc x p q (merge_some_left hp) (merge_some_left hq))
  have e2 : b = b' := hB b b' hb hb'
    (fun x p q hp hq => hc x p q (merge_some_of_right hab hp) (merge_some_of_right hab' hq))
  subst e1
  subst e2
  rfl

theorem mixed_pairwise {Ω₁ Ω₂ : MappingSet Var Term} (hA : Pairwise Ω₁) (μ ν : Mapping Var Term)
    (hμ : mJoin Ω₁ Ω₂ μ) (hν : mDiff Ω₁ Ω₂ ν) (hc : Compatible μ ν) : False := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hμ
  obtain ⟨hν1, hνn⟩ := hν
  have e : a = ν := hA a ν ha hν1 (fun x p q hp hq => hc x p q (merge_some_left hp) hq)
  subst e
  exact hνn b hb hab

theorem leftJoin_pairwise {Ω₁ Ω₂ : MappingSet Var Term} (hA : Pairwise Ω₁)
    (hB : Pairwise Ω₂) : Pairwise (mLeftJoin Ω₁ Ω₂) := by
  intro μ ν hμ hν hc
  rcases hμ with hμ | hμ <;> rcases hν with hν | hν
  · exact join_pairwise hA hB μ ν hμ hν hc
  · exact (mixed_pairwise hA μ ν hμ hν hc).elim
  · exact (mixed_pairwise hA ν μ hν hμ hc.symm).elim
  · exact hA μ ν hμ.1 hν.1 hc

theorem filter_pairwise {Ω : MappingSet Var Term} (hA : Pairwise Ω) (R : Cond Var Term) :
    Pairwise (mSelect R Ω) := by
  intro μ ν hμ hν hc
  exact hA μ ν hμ.1 hν.1 hc

/-- **Proposition 1.** For every 𝔸⁻-expression, distinct mappings in its result are incompatible. -/
theorem isMinus_pairwise (D : Document Term) (A : Alg Var Term) (hA : A.IsMinus) :
    Pairwise (A.eval D) := by
  induction hA with
  | tp t => exact tp_pairwise t D
  | join A B _ _ ihA ihB => exact join_pairwise ihA ihB
  | diff A B _ _ ihA _ => exact fun μ ν hμ hν hc => ihA μ ν hμ.1 hν.1 hc
  | leftJoin A B _ _ ihA ihB => exact leftJoin_pairwise ihA ihB
  | filter R A _ ihA => exact fun μ ν hμ hν hc => ihA μ ν hμ.1 hν.1 hc

/-! ## Group I: idempotence and inverse -/

/-- (UIdem) `A ∪ A ≡ A`. -/
theorem UIdem (D : Document Term) (A : Alg Var Term) :
    Alg.eval D (.union A A) = Alg.eval D A := by
  funext μ
  simp only [Alg.eval, mUnion, or_self]

/-- (JIdem) `A⁻ ⋈ A⁻ ≡ A⁻`. -/
theorem JIdem (D : Document Term) (A : Alg Var Term) (hA : A.IsMinus) :
    Alg.eval D (.join A A) = Alg.eval D A := by
  have hP := isMinus_pairwise D A hA
  funext μ
  simp only [Alg.eval, mJoin]
  apply propext
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    have e := hP a b ha hb hab
    subst e
    rw [merge_self]
    exact ha
  · intro hμ
    exact ⟨μ, μ, hμ, hμ, compatible_refl μ, (merge_self μ).symm⟩

/-- (LIdem) `A⁻ ⟕ A⁻ ≡ A⁻`. -/
theorem LIdem (D : Document Term) (A : Alg Var Term) (hA : A.IsMinus) :
    Alg.eval D (.leftJoin A A) = Alg.eval D A := by
  have hP := isMinus_pairwise D A hA
  funext μ
  simp only [Alg.eval, mLeftJoin, mUnion, mJoin, mDiff]
  apply propext
  constructor
  · rintro (⟨a, b, ha, hb, hab, rfl⟩ | ⟨hμ, hn⟩)
    · have e := hP a b ha hb hab
      subst e
      rw [merge_self]
      exact ha
    · exact absurd (compatible_refl μ) (hn μ hμ)
  · intro hμ
    exact Or.inl ⟨μ, μ, hμ, hμ, compatible_refl μ, (merge_self μ).symm⟩

/-- (Inv) `A \ A ≡ ∅`. -/
theorem Inv (D : Document Term) (A : Alg Var Term) :
    Alg.eval D (.diff A A) = mEmpty := by
  funext μ
  simp only [Alg.eval, mDiff, mEmpty]
  apply propext
  constructor
  · rintro ⟨hμ, hn⟩
    exact absurd (compatible_refl μ) (hn μ hμ)
  · intro h
    exact h.elim

/-! ## Group II: associativity -/

/-- (UAss) `(A₁ ∪ A₂) ∪ A₃ ≡ A₁ ∪ (A₂ ∪ A₃)`. -/
theorem UAss (D : Document Term) (A₁ A₂ A₃ : Alg Var Term) :
    Alg.eval D (.union (.union A₁ A₂) A₃) = Alg.eval D (.union A₁ (.union A₂ A₃)) := by
  funext μ
  simp only [Alg.eval, mUnion, or_assoc]

/-- (JAss) `(A₁ ⋈ A₂) ⋈ A₃ ≡ A₁ ⋈ (A₂ ⋈ A₃)`. -/
theorem JAss (D : Document Term) (A₁ A₂ A₃ : Alg Var Term) :
    Alg.eval D (.join (.join A₁ A₂) A₃) = Alg.eval D (.join A₁ (.join A₂ A₃)) := by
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

/-! ## Group III: commutativity -/

/-- (UComm) `A₁ ∪ A₂ ≡ A₂ ∪ A₁`. -/
theorem UComm (D : Document Term) (A₁ A₂ : Alg Var Term) :
    Alg.eval D (.union A₁ A₂) = Alg.eval D (.union A₂ A₁) := by
  funext μ
  simp only [Alg.eval, mUnion, or_comm]

/-- (JComm) `A₁ ⋈ A₂ ≡ A₂ ⋈ A₁`. -/
theorem JComm (D : Document Term) (A₁ A₂ : Alg Var Term) :
    Alg.eval D (.join A₁ A₂) = Alg.eval D (.join A₂ A₁) := by
  funext μ
  simp only [Alg.eval, mJoin]
  apply propext
  constructor
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨b, a, hb, ha, hab.symm, merge_comm_of_compat hab⟩
  · rintro ⟨b, a, hb, ha, hba, rfl⟩
    exact ⟨a, b, ha, hb, hba.symm, merge_comm_of_compat hba⟩

/-! ## Group IV: distributivity -/

/-- (JUDistR) `(A₁ ∪ A₂) ⋈ A₃ ≡ (A₁ ⋈ A₃) ∪ (A₂ ⋈ A₃)`. -/
theorem JUDistR (D : Document Term) (A₁ A₂ A₃ : Alg Var Term) :
    Alg.eval D (.join (.union A₁ A₂) A₃) =
      Alg.eval D (.union (.join A₁ A₃) (.join A₂ A₃)) := by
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
theorem JUDistL (D : Document Term) (A₁ A₂ A₃ : Alg Var Term) :
    Alg.eval D (.join A₁ (.union A₂ A₃)) =
      Alg.eval D (.union (.join A₁ A₂) (.join A₁ A₃)) := by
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
theorem MUDistR (D : Document Term) (A₁ A₂ A₃ : Alg Var Term) :
    Alg.eval D (.diff (.union A₁ A₂) A₃) =
      Alg.eval D (.union (.diff A₁ A₃) (.diff A₂ A₃)) := by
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
theorem LUDistR (D : Document Term) (A₁ A₂ A₃ : Alg Var Term) :
    Alg.eval D (.leftJoin (.union A₁ A₂) A₃) =
      Alg.eval D (.union (.leftJoin A₁ A₃) (.leftJoin A₂ A₃)) := by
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

/-! ## Group V: filter decomposition and elimination -/

/-- (SUPush) `σ_R(A₁ ∪ A₂) ≡ σ_R(A₁) ∪ σ_R(A₂)`. -/
theorem SUPush (D : Document Term) (R : Cond Var Term) (A₁ A₂ : Alg Var Term) :
    Alg.eval D (.filter R (.union A₁ A₂)) =
      Alg.eval D (.union (.filter R A₁) (.filter R A₂)) := by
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

/-- (SDecompI) `σ_{R₁ ∧ R₂}(A) ≡ σ_{R₁}(σ_{R₂}(A))`. -/
theorem SDecompI (D : Document Term) (R₁ R₂ : Cond Var Term) (A : Alg Var Term) :
    Alg.eval D (.filter (.conj R₁ R₂) A) = Alg.eval D (.filter R₁ (.filter R₂ A)) := by
  funext μ
  simp only [Alg.eval, mSelect, Cond.sat]
  apply propext
  constructor
  · rintro ⟨hm, h1, h2⟩
    exact ⟨⟨hm, h2⟩, h1⟩
  · rintro ⟨⟨hm, h2⟩, h1⟩
    exact ⟨hm, h1, h2⟩

/-- (SDecompII) `σ_{R₁ ∨ R₂}(A) ≡ σ_{R₁}(A) ∪ σ_{R₂}(A)`. -/
theorem SDecompII (D : Document Term) (R₁ R₂ : Cond Var Term) (A : Alg Var Term) :
    Alg.eval D (.filter (.disj R₁ R₂) A) =
      Alg.eval D (.union (.filter R₁ A) (.filter R₂ A)) := by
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

/-- (SReord) `σ_{R₁}(σ_{R₂}(A)) ≡ σ_{R₂}(σ_{R₁}(A))`. -/
theorem SReord (D : Document Term) (R₁ R₂ : Cond Var Term) (A : Alg Var Term) :
    Alg.eval D (.filter R₁ (.filter R₂ A)) = Alg.eval D (.filter R₂ (.filter R₁ A)) := by
  funext μ
  simp only [Alg.eval, mSelect]
  apply propext
  constructor
  · rintro ⟨⟨hm, h2⟩, h1⟩
    exact ⟨⟨hm, h1⟩, h2⟩
  · rintro ⟨⟨hm, h1⟩, h2⟩
    exact ⟨⟨hm, h2⟩, h1⟩

/-- (BndI) `σ_{bnd(?x)}(A₁) ≡ A₁`, if `?x ∈ safeVars(A₁)`. -/
theorem BndI (D : Document Term) (A : Alg Var Term) (x : Var) (hx : A.safeVars x) :
    Alg.eval D (.filter (.bnd x) A) = Alg.eval D A := by
  funext μ
  simp only [Alg.eval, mSelect, Cond.sat]
  apply propext
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    exact ⟨h, eval_safe_bound D A μ h x hx⟩

/-- (BndII) `σ_{bnd(?x)}(A₁) ≡ ∅`, if `?x ∉ vars(A₁)`. -/
theorem BndII (D : Document Term) (A : Alg Var Term) (x : Var) (hx : ¬ A.vars x) :
    Alg.eval D (.filter (.bnd x) A) = mEmpty := by
  funext μ
  simp only [Alg.eval, mSelect, Cond.sat, mEmpty]
  apply propext
  constructor
  · rintro ⟨h, hb⟩
    exact absurd (eval_vars D A μ h x hb) hx
  · intro h
    exact h.elim

/-- (BndIII) `σ_{¬bnd(?x)}(A₁) ≡ ∅`, if `?x ∈ safeVars(A₁)`. -/
theorem BndIII (D : Document Term) (A : Alg Var Term) (x : Var) (hx : A.safeVars x) :
    Alg.eval D (.filter (.neg (.bnd x)) A) = mEmpty := by
  funext μ
  simp only [Alg.eval, mSelect, Cond.sat, mEmpty]
  apply propext
  constructor
  · rintro ⟨h, hn⟩
    exact absurd (eval_safe_bound D A μ h x hx) hn
  · intro h
    exact h.elim

/-- (BndIV) `σ_{¬bnd(?x)}(A₁) ≡ A₁`, if `?x ∉ vars(A₁)`. -/
theorem BndIV (D : Document Term) (A : Alg Var Term) (x : Var) (hx : ¬ A.vars x) :
    Alg.eval D (.filter (.neg (.bnd x)) A) = Alg.eval D A := by
  funext μ
  simp only [Alg.eval, mSelect, Cond.sat]
  apply propext
  constructor
  · rintro ⟨h, _⟩
    exact h
  · intro h
    exact ⟨h, fun hb => hx (eval_vars D A μ h x hb)⟩

/-- (BndV) `σ_{bnd(?x)}(A₁ ⟕ A₂) ≡ A₁ ⋈ A₂`, if `?x ∈ safeVars(A₂) \ vars(A₁)`. -/
theorem BndV (D : Document Term) (A₁ A₂ : Alg Var Term) (x : Var)
    (hx₂ : A₂.safeVars x) (hx₁ : ¬ A₁.vars x) :
    Alg.eval D (.filter (.bnd x) (.leftJoin A₁ A₂)) = Alg.eval D (.join A₁ A₂) := by
  funext μ
  simp only [Alg.eval, mSelect, Cond.sat, mLeftJoin, mUnion, mJoin, mDiff]
  apply propext
  constructor
  · rintro ⟨(⟨a, b, ha, hb, hab, rfl⟩ | ⟨hm, hn⟩), hbnd⟩
    · exact ⟨a, b, ha, hb, hab, rfl⟩
    · exact absurd (eval_vars D A₁ μ hm x hbnd) hx₁
  · rintro ⟨a, b, ha, hb, hab, rfl⟩
    refine ⟨Or.inl ⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    exact (bound_merge_iff a b x).2 (Or.inr (eval_safe_bound D A₂ b hb x hx₂))

/-! ## Group VI: filter pushing

The rules for `⋈` and `⟕` (SJPush, SLPush) need `vars(R) ⊆ safeVars(A₁)`: a join
on a mapping that leaves a variable of `R` unbound must not change the value of `R`.
The rule for `\` (SMPush) is stated with the same hypothesis, as in the paper, but
it does not need it: the filter there is applied to the mapping of `A₁` itself. -/

/-- (SJPush) `σ_R(A₁ ⋈ A₂) ≡ σ_R(A₁) ⋈ A₂`, if `vars(R) ⊆ safeVars(A₁)`. -/
theorem SJPush (D : Document Term) (R : Cond Var Term) (A₁ A₂ : Alg Var Term)
    (hR : ∀ y, R.vars y → A₁.safeVars y) :
    Alg.eval D (.filter R (.join A₁ A₂)) = Alg.eval D (.join (.filter R A₁) A₂) := by
  funext μ
  simp only [Alg.eval, mSelect, mJoin]
  apply propext
  constructor
  · rintro ⟨⟨a, b, ha, hb, hab, rfl⟩, hR'⟩
    refine ⟨a, b, ⟨ha, ?_⟩, hb, hab, rfl⟩
    exact (sat_merge_iff (fun y hy => eval_safe_bound D A₁ a ha y (hR y hy))).1 hR'
  · rintro ⟨a, b, ⟨ha, hRa⟩, hb, hab, rfl⟩
    refine ⟨⟨a, b, ha, hb, hab, rfl⟩, ?_⟩
    exact (sat_merge_iff (fun y hy => eval_safe_bound D A₁ a ha y (hR y hy))).2 hRa

/-- (SMPush) `σ_R(A₁ \ A₂) ≡ σ_R(A₁) \ A₂`, if `vars(R) ⊆ safeVars(A₁)`. -/
theorem SMPush (D : Document Term) (R : Cond Var Term) (A₁ A₂ : Alg Var Term)
    (_hR : ∀ y, R.vars y → A₁.safeVars y) :
    Alg.eval D (.filter R (.diff A₁ A₂)) = Alg.eval D (.diff (.filter R A₁) A₂) := by
  funext μ
  simp only [Alg.eval, mSelect, mDiff]
  apply propext
  constructor
  · rintro ⟨⟨hm, hn⟩, hR⟩
    exact ⟨⟨hm, hR⟩, hn⟩
  · rintro ⟨⟨hm, hR⟩, hn⟩
    exact ⟨⟨hm, hn⟩, hR⟩

/-- (SLPush) `σ_R(A₁ ⟕ A₂) ≡ σ_R(A₁) ⟕ A₂`, if `vars(R) ⊆ safeVars(A₁)`. -/
theorem SLPush (D : Document Term) (R : Cond Var Term) (A₁ A₂ : Alg Var Term)
    (hR : ∀ y, R.vars y → A₁.safeVars y) :
    Alg.eval D (.filter R (.leftJoin A₁ A₂)) =
      Alg.eval D (.leftJoin (.filter R A₁) A₂) := by
  funext μ
  simp only [Alg.eval, mSelect, mLeftJoin, mUnion, mJoin, mDiff]
  apply propext
  constructor
  · rintro ⟨(⟨a, b, ha, hb, hab, rfl⟩ | ⟨hm, hn⟩), hR'⟩
    · refine Or.inl ⟨a, b, ⟨ha, ?_⟩, hb, hab, rfl⟩
      exact (sat_merge_iff (fun y hy => eval_safe_bound D A₁ a ha y (hR y hy))).1 hR'
    · exact Or.inr ⟨⟨hm, hR'⟩, hn⟩
  · rintro (⟨a, b, ⟨ha, hRa⟩, hb, hab, rfl⟩ | ⟨⟨hm, hR⟩, hn⟩)
    · exact ⟨Or.inl ⟨a, b, ha, hb, hab, rfl⟩,
        (sat_merge_iff (fun y hy => eval_safe_bound D A₁ a ha y (hR y hy))).2 hRa⟩
    · exact ⟨Or.inr ⟨hm, hn⟩, hR⟩

end Figure1
end SparqlAlgebra
