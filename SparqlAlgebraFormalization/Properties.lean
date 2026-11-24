import SparqlAlgebraFormalization.Algebra

/-!
# Basic properties of the SPARQL set algebra

Supporting results for the equivalence proofs:

* facts about compatibility, `merge` and restriction of mappings;
* `mProject_iff_paper`, which shows that `mProject` is the projection of [SML10] Def. 3;
* **Proposition 1** (`eval_cVars_bound`) and **Proposition 2** (`eval_pVars`) of [SML10];
* **Lemma 2** of [SML10] (`Alg.IsTilde.incompatibility`): 𝒜̃ expressions have the
  incompatibility property;
* `≡` is an equivalence relation and a congruence for every operator, so a rule can be
  applied to any subexpression. There are also lemmas for `≡∅`.
-/

namespace SparqlAlgebra

variable {Var Term : Type}

/-! ## Compatibility and merge -/

theorem Compatible.symm {μ ν : Mapping Var Term} (h : Compatible μ ν) : Compatible ν μ :=
  fun x a b hν hμ => (h x b a hμ hν).symm

theorem compatible_refl (μ : Mapping Var Term) : Compatible μ μ :=
  fun _ _ _ h₁ h₂ => Option.some.inj (h₁.symm.trans h₂)

theorem merge_some_left {μ ν : Mapping Var Term} {x : Var} {a : Term}
    (h : μ x = some a) : merge μ ν x = some a := by
  show (μ x).or (ν x) = some a
  rw [h] <;> rfl

theorem merge_none_left {μ ν : Mapping Var Term} {x : Var}
    (h : μ x = none) : merge μ ν x = ν x := by
  show (μ x).or (ν x) = ν x
  rw [h] <;> rfl

theorem merge_none_right {μ ν : Mapping Var Term} {x : Var}
    (h : ν x = none) : merge μ ν x = μ x := by
  show (μ x).or (ν x) = μ x
  rw [h]
  cases μ x <;> rfl

theorem merge_some_right {μ ν : Mapping Var Term} {x : Var} {b : Term}
    (hμ : μ x = none) (h : ν x = some b) : merge μ ν x = some b := by
  rw [merge_none_left hμ, h]

/-- If `μ₁ ∼ μ₂`, the values of `μ₂` survive the merge. -/
theorem merge_some_of_right {μ ν : Mapping Var Term} (hc : Compatible μ ν) {x : Var} {b : Term}
    (h : ν x = some b) : merge μ ν x = some b := by
  cases ha : μ x with
  | none => exact merge_some_right ha h
  | some a =>
    have e : a = b := hc x a b ha h
    subst e
    exact merge_some_left ha

theorem merge_eq_left_of_bound {μ ν : Mapping Var Term} {x : Var} (h : Bound μ x) :
    merge μ ν x = μ x := by
  obtain ⟨v, hv⟩ := h
  rw [merge_some_left hv, hv]

theorem bound_merge_iff (μ ν : Mapping Var Term) (x : Var) :
    Bound (merge μ ν) x ↔ Bound μ x ∨ Bound ν x := by
  constructor
  · rintro ⟨a, h⟩
    cases hμ : μ x with
    | some b => exact Or.inl ⟨b, hμ⟩
    | none =>
      rw [merge_none_left hμ] at h
      exact Or.inr ⟨a, h⟩
  · rintro (⟨a, h⟩ | ⟨a, h⟩)
    · exact ⟨a, merge_some_left h⟩
    · cases hμ : μ x with
      | some b => exact ⟨b, merge_some_left hμ⟩
      | none => exact ⟨a, merge_some_right hμ h⟩

theorem merge_comm_of_compat {μ ν : Mapping Var Term} (hc : Compatible μ ν) :
    merge μ ν = merge ν μ := by
  funext x
  show (μ x).or (ν x) = (ν x).or (μ x)
  cases ha : μ x with
  | none =>
    cases hb : ν x with
    | none => rfl
    | some z => rfl
  | some y =>
    cases hb : ν x with
    | none => rfl
    | some z =>
      have e : y = z := hc x y z ha hb
      subst e
      rfl

theorem merge_assoc (a b c : Mapping Var Term) :
    merge (merge a b) c = merge a (merge b c) := by
  funext x
  show ((a x).or (b x)).or (c x) = (a x).or ((b x).or (c x))
  cases a x <;> cases b x <;> cases c x <;> rfl

theorem merge_self (μ : Mapping Var Term) : merge μ μ = μ := by
  funext x
  show (μ x).or (μ x) = μ x
  cases μ x <;> rfl

theorem compat_merge_iff {a b c : Mapping Var Term} (hab : Compatible a b) :
    Compatible (merge a b) c ↔ Compatible a c ∧ Compatible b c := by
  constructor
  · intro h
    exact ⟨fun x p q hp hq => h x p q (merge_some_left hp) hq,
           fun x p q hp hq => h x p q (merge_some_of_right hab hp) hq⟩
  · rintro ⟨hac, hbc⟩ x p q hp hq
    cases ha : a x with
    | some r =>
      have hr : merge a b x = some r := merge_some_left ha
      have e : r = p := Option.some.inj (hr.symm.trans hp)
      subst e
      exact hac x r q ha hq
    | none =>
      have e : merge a b x = b x := merge_none_left (ν := b) ha
      have hbp : b x = some p := by
        rw [← e]
        exact hp
      exact hbc x p q hbp hq

theorem compat_merge_right {a b c : Mapping Var Term} (hbc : Compatible b c) :
    Compatible a (merge b c) ↔ Compatible a b ∧ Compatible a c := by
  constructor
  · intro h
    have h' := (compat_merge_iff hbc).1 h.symm
    exact ⟨h'.1.symm, h'.2.symm⟩
  · intro h
    exact ((compat_merge_iff hbc).2 ⟨h.1.symm, h.2.symm⟩).symm

theorem not_bound_iff {μ : Mapping Var Term} {x : Var} : ¬ Bound μ x ↔ μ x = none := by
  constructor
  · intro h
    cases hx : μ x with
    | none => rfl
    | some a => exact absurd ⟨a, hx⟩ h
  · rintro h ⟨a, ha⟩
    rw [h] at ha
    cases ha

/-- Two compatible mappings with the same domain `P` are equal. -/
theorem eq_of_same_dom {μ ν : Mapping Var Term} {P : Var → Prop}
    (hμ : ∀ x, Bound μ x ↔ P x) (hν : ∀ x, Bound ν x ↔ P x) (hc : Compatible μ ν) :
    μ = ν := by
  funext x
  by_cases hp : P x
  · obtain ⟨a, ha⟩ := (hμ x).2 hp
    obtain ⟨b, hb⟩ := (hν x).2 hp
    rw [ha, hb, hc x a b ha hb]
  · rw [not_bound_iff.1 (fun h => hp ((hμ x).1 h)), not_bound_iff.1 (fun h => hp ((hν x).1 h))]

/-! ## Restriction (projection on mappings) -/

open Classical in
theorem restrict_apply_pos {S : Var → Prop} {ν : Mapping Var Term} {x : Var} (h : S x) :
    restrict S ν x = ν x := by
  simp [restrict, h]

open Classical in
theorem restrict_apply_neg {S : Var → Prop} {ν : Mapping Var Term} {x : Var} (h : ¬ S x) :
    restrict S ν x = none := by
  simp [restrict, h]

theorem bound_restrict {S : Var → Prop} {ν : Mapping Var Term} {x : Var} :
    Bound (restrict S ν) x ↔ S x ∧ Bound ν x := by
  by_cases hS : S x
  · rw [Bound, restrict_apply_pos hS]
    exact ⟨fun h => ⟨hS, h⟩, fun h => h.2⟩
  · rw [Bound, restrict_apply_neg hS]
    constructor
    · rintro ⟨_, h⟩
      cases h
    · intro h
      exact absurd h.1 hS

theorem restrict_restrict (S T : Var → Prop) (ν : Mapping Var Term) :
    restrict S (restrict T ν) = restrict (fun x => S x ∧ T x) ν := by
  funext x
  by_cases hS : S x <;> by_cases hT : T x
  · rw [restrict_apply_pos hS, restrict_apply_pos hT, restrict_apply_pos ⟨hS, hT⟩]
  · rw [restrict_apply_pos hS, restrict_apply_neg hT, restrict_apply_neg (fun h => hT h.2)]
  · rw [restrict_apply_neg hS, restrict_apply_neg (fun h => hS h.1)]
  · rw [restrict_apply_neg hS, restrict_apply_neg (fun h => hS h.1)]

/-- Restricting to a superset of the domain does nothing. -/
theorem restrict_eq_self {S : Var → Prop} {ν : Mapping Var Term}
    (h : ∀ x, Bound ν x → S x) : restrict S ν = ν := by
  funext x
  by_cases hS : S x
  · rw [restrict_apply_pos hS]
  · rw [restrict_apply_neg hS, not_bound_iff.1 (fun hb => hS (h x hb))]

/-- Two restrictions agree when the sets agree on the domain of `ν`. -/
theorem restrict_congr {S T : Var → Prop} {ν : Mapping Var Term}
    (h : ∀ x, Bound ν x → (S x ↔ T x)) : restrict S ν = restrict T ν := by
  funext x
  by_cases hb : Bound ν x
  · by_cases hS : S x
    · rw [restrict_apply_pos hS, restrict_apply_pos ((h x hb).1 hS)]
    · rw [restrict_apply_neg hS, restrict_apply_neg (fun hT => hS ((h x hb).2 hT))]
  · have hn := not_bound_iff.1 hb
    by_cases hS : S x <;> by_cases hT : T x <;>
      simp only [restrict_apply_pos, restrict_apply_neg, hS, hT, hn, not_false_eq_true]

theorem restrict_merge (S : Var → Prop) (μ ν : Mapping Var Term) :
    restrict S (merge μ ν) = merge (restrict S μ) (restrict S ν) := by
  funext x
  by_cases hS : S x
  · show restrict S (merge μ ν) x = ((restrict S μ) x).or ((restrict S ν) x)
    rw [restrict_apply_pos hS, restrict_apply_pos hS, restrict_apply_pos hS]
    rfl
  · show restrict S (merge μ ν) x = ((restrict S μ) x).or ((restrict S ν) x)
    rw [restrict_apply_neg hS, restrict_apply_neg hS, restrict_apply_neg hS]
    rfl

theorem restrict_some {S : Var → Prop} {ν : Mapping Var Term} {x : Var} {a : Term}
    (h : restrict S ν x = some a) : S x ∧ ν x = some a := by
  by_cases hS : S x
  · rw [restrict_apply_pos hS] at h
    exact ⟨hS, h⟩
  · rw [restrict_apply_neg hS] at h
    cases h

theorem Compatible.restrict {μ ν : Mapping Var Term} (S T : Var → Prop)
    (h : Compatible μ ν) : Compatible (restrict S μ) (restrict T ν) :=
  fun x a b ha hb => h x a b (restrict_some ha).2 (restrict_some hb).2

/-- Restrictions preserve compatibility in both directions when every variable shared by
`μ` and `ν` is kept by both restrictions. -/
theorem compatible_restrict_iff {μ ν : Mapping Var Term} {S T : Var → Prop}
    (h : ∀ x, Bound μ x → Bound ν x → S x ∧ T x) :
    Compatible (restrict S μ) (restrict T ν) ↔ Compatible μ ν := by
  refine ⟨fun hc x a b ha hb => ?_, Compatible.restrict S T⟩
  obtain ⟨hS, hT⟩ := h x ⟨a, ha⟩ ⟨b, hb⟩
  exact hc x a b (by rw [restrict_apply_pos hS]; exact ha) (by rw [restrict_apply_pos hT]; exact hb)

open Classical in
/-- `mProject` is the projection of [SML10] Def. 3:
`π_S(Ω) = {μ₁ | ∃μ₂ : μ₁ ∪ μ₂ ∈ Ω ∧ dom(μ₁) ⊆ S ∧ dom(μ₂) ∩ S = ∅}`. -/
theorem mProject_iff_paper (S : Var → Prop) (Ω : MappingSet Var Term) (μ₁ : Mapping Var Term) :
    mProject S Ω μ₁ ↔ ∃ μ₂, Ω (merge μ₁ μ₂) ∧ (∀ x, Bound μ₁ x → S x) ∧
      (∀ x, Bound μ₂ x → ¬ S x) := by
  constructor
  · rintro ⟨ν, hν, rfl⟩
    refine ⟨restrict (fun x => ¬ S x) ν, ?_, fun x hx => (bound_restrict.1 hx).1,
      fun x hx => (bound_restrict.1 hx).1⟩
    have e : merge (restrict S ν) (restrict (fun x => ¬ S x) ν) = ν := by
      funext x
      show ((restrict S ν) x).or ((restrict (fun x => ¬ S x) ν) x) = ν x
      by_cases hS : S x
      · rw [restrict_apply_pos hS, restrict_apply_neg (S := fun x => ¬ S x) (not_not_intro hS)]
        cases ν x <;> rfl
      · rw [restrict_apply_neg hS, restrict_apply_pos (S := fun x => ¬ S x) hS]
        rfl
    rw [e]
    exact hν
  · rintro ⟨μ₂, hΩ, h₁, h₂⟩
    refine ⟨merge μ₁ μ₂, hΩ, ?_⟩
    funext x
    by_cases hS : S x
    · rw [restrict_apply_pos hS, merge_none_right
        (not_bound_iff.1 (fun hb => h₂ x hb hS))]
    · rw [restrict_apply_neg hS]
      exact not_bound_iff.1 (fun hb => hS (h₁ x hb))

/-! ## Filter conditions depend only on their variables -/

theorem Cond.sat_congr {R : Cond Var Term} {μ ν : Mapping Var Term}
    (h : ∀ y, R.vars y → μ y = ν y) : R.sat μ ↔ R.sat ν := by
  induction R with
  | bnd x =>
    have hx : μ x = ν x := h x rfl
    simp only [Cond.sat, Bound, hx]
  | eqTerms c d => exact Iff.rfl
  | eqConst x c =>
    have hx : μ x = ν x := h x rfl
    simp only [Cond.sat, hx]
  | eqVar x z =>
    have hx : μ x = ν x := h x (Or.inl rfl)
    have hz : μ z = ν z := h z (Or.inr rfl)
    simp only [Cond.sat, hx, hz]
  | neg R ih => exact not_congr (ih h)
  | conj R S ihR ihS =>
    exact and_congr (ihR (fun y hy => h y (Or.inl hy))) (ihS (fun y hy => h y (Or.inr hy)))
  | disj R S ihR ihS =>
    exact or_congr (ihR (fun y hy => h y (Or.inl hy))) (ihS (fun y hy => h y (Or.inr hy)))

/-- If every variable of `R` is bound in `a` or unbound in `b`, then `R` holds on `a ∪ b`
exactly when it holds on `a`. -/
theorem sat_merge_iff {R : Cond Var Term} {a b : Mapping Var Term}
    (hR : ∀ y, R.vars y → Bound a y ∨ b y = none) : R.sat (merge a b) ↔ R.sat a :=
  Cond.sat_congr fun y hy => (hR y hy).elim merge_eq_left_of_bound merge_none_right

theorem sat_restrict_iff {R : Cond Var Term} {S : Var → Prop} {ν : Mapping Var Term}
    (h : ∀ y, R.vars y → S y) : R.sat (restrict S ν) ↔ R.sat ν :=
  Cond.sat_congr fun y hy => restrict_apply_pos (h y hy)

/-! ## Domains of result mappings ([SML10] Props. 1 and 2) -/

/-- **Proposition 2** of [SML10]: every variable bound in a result mapping of `A` is in
`pVars(A)`. -/
theorem eval_pVars (D : Document Term) (A : Alg Var Term) :
    ∀ μ, A.eval D μ → ∀ x, Bound μ x → A.pVars x := by
  induction A with
  | tp t => exact fun μ h x hx => (h.1 x).1 hx
  | union A B ihA ihB =>
    rintro μ (h | h) x hx
    · exact Or.inl (ihA μ h x hx)
    · exact Or.inr (ihB μ h x hx)
  | join A B ihA ihB =>
    rintro μ ⟨a, b, ha, hb, _, rfl⟩ x hx
    rcases (bound_merge_iff a b x).1 hx with h1 | h1
    · exact Or.inl (ihA a ha x h1)
    · exact Or.inr (ihB b hb x h1)
  | diff A B ihA _ => exact fun μ h x hx => ihA μ h.1 x hx
  | leftJoin A B ihA ihB =>
    rintro μ (⟨a, b, ha, hb, _, rfl⟩ | ⟨h1, _⟩) x hx
    · rcases (bound_merge_iff a b x).1 hx with h2 | h2
      · exact Or.inl (ihA a ha x h2)
      · exact Or.inr (ihB b hb x h2)
    · exact Or.inl (ihA μ h1 x hx)
  | filter R A ihA => exact fun μ h x hx => ihA μ h.1 x hx
  | proj S A ihA =>
    rintro μ ⟨ν, hν, rfl⟩ x hx
    have hb := bound_restrict.1 hx
    exact ⟨ihA ν hν x hb.2, hb.1⟩

/-- A variable outside `pVars(A)` is unbound in every result mapping of `A`. -/
theorem eval_not_pVars (D : Document Term) (A : Alg Var Term) {μ : Mapping Var Term}
    (h : A.eval D μ) {x : Var} (hx : ¬ A.pVars x) : μ x = none :=
  not_bound_iff.1 fun hb => hx (eval_pVars D A μ h x hb)

/-- **Proposition 1** of [SML10]: every variable in `cVars(A)` is bound in every result
mapping of `A`. -/
theorem eval_cVars_bound (D : Document Term) (A : Alg Var Term) :
    ∀ μ, A.eval D μ → ∀ x, A.cVars x → Bound μ x := by
  induction A with
  | tp t => exact fun μ h x hx => (h.1 x).2 hx
  | union A B ihA ihB =>
    rintro μ (h | h) x hx
    · exact ihA μ h x hx.1
    · exact ihB μ h x hx.2
  | join A B ihA ihB =>
    rintro μ ⟨a, b, ha, hb, _, rfl⟩ x (hx | hx)
    · exact (bound_merge_iff a b x).2 (Or.inl (ihA a ha x hx))
    · exact (bound_merge_iff a b x).2 (Or.inr (ihB b hb x hx))
  | diff A B ihA _ => exact fun μ h x hx => ihA μ h.1 x hx
  | leftJoin A B ihA _ =>
    rintro μ (⟨a, b, ha, _, _, rfl⟩ | ⟨h1, _⟩) x hx
    · exact (bound_merge_iff a b x).2 (Or.inl (ihA a ha x hx))
    · exact ihA μ h1 x hx
  | filter R A ihA => exact fun μ h x hx => ihA μ h.1 x hx
  | proj S A ihA =>
    rintro μ ⟨ν, hν, rfl⟩ x hx
    exact bound_restrict.2 ⟨hx.2, ihA ν hν x hx.1⟩

/-- `pVars(A) ⊆ vars(A)`. Side conditions stated with `vars`, as in [SML08], therefore
imply the ones stated with `pVars`. -/
theorem Alg.pVars_sub_vars (A : Alg Var Term) : ∀ x, A.pVars x → A.vars x := by
  induction A with
  | tp t => exact fun _ h => h
  | union A B ihA ihB | join A B ihA ihB | leftJoin A B ihA ihB =>
    rintro x (h | h)
    · exact Or.inl (ihA x h)
    · exact Or.inr (ihB x h)
  | diff A B ihA _ => exact fun x h => Or.inl (ihA x h)
  | filter R A ihA => exact ihA
  | proj S A ihA => exact fun x h => ⟨h.2, ihA x h.1⟩

/-- A variable outside `vars(A)` is unbound in every result mapping of `A`. -/
theorem eval_vars (D : Document Term) (A : Alg Var Term) :
    ∀ μ, A.eval D μ → ∀ x, Bound μ x → A.vars x :=
  fun μ h x hx => A.pVars_sub_vars x (eval_pVars D A μ h x hx)

/-! ## The incompatibility property ([SML10] Def. 7, Lemma 2) -/

theorem tp_incompat (t : TriplePattern Var Term) (D : Document Term) :
    IncompatibilityProperty (t.eval D) :=
  fun _ _ hμ hν hc => eq_of_same_dom hμ.1 hν.1 hc

theorem join_incompat {Ω₁ Ω₂ : MappingSet Var Term} (hA : IncompatibilityProperty Ω₁)
    (hB : IncompatibilityProperty Ω₂) : IncompatibilityProperty (mJoin Ω₁ Ω₂) := by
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

theorem mixed_incompat {Ω₁ Ω₂ : MappingSet Var Term} (hA : IncompatibilityProperty Ω₁)
    (μ ν : Mapping Var Term) (hμ : mJoin Ω₁ Ω₂ μ) (hν : mDiff Ω₁ Ω₂ ν)
    (hc : Compatible μ ν) : False := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hμ
  obtain ⟨hν1, hνn⟩ := hν
  have e : a = ν := hA a ν ha hν1 (fun x p q hp hq => hc x p q (merge_some_left hp) hq)
  subst e
  exact hνn b hb hab

theorem leftJoin_incompat {Ω₁ Ω₂ : MappingSet Var Term} (hA : IncompatibilityProperty Ω₁)
    (hB : IncompatibilityProperty Ω₂) : IncompatibilityProperty (mLeftJoin Ω₁ Ω₂) := by
  intro μ ν hμ hν hc
  rcases hμ with hμ | hμ <;> rcases hν with hν | hν
  · exact join_incompat hA hB μ ν hμ hν hc
  · exact (mixed_incompat hA μ ν hμ hν hc).elim
  · exact (mixed_incompat hA ν μ hν hμ hc.symm).elim
  · exact hA μ ν hμ.1 hν.1 hc

/-- If the results of `A` all have domain `cVars(A)`, two compatible results are equal. -/
theorem incompat_of_exact_dom {Ω : MappingSet Var Term} {P : Var → Prop}
    (h : ∀ μ, Ω μ → ∀ x, Bound μ x ↔ P x) : IncompatibilityProperty Ω :=
  fun μ ν hμ hν hc => eq_of_same_dom (h μ hμ) (h ν hν) hc

/-- **Lemma 2** of [SML10]: every 𝒜̃ expression has the incompatibility property. -/
theorem Alg.IsTilde.incompatibility {A : Alg Var Term} (hA : A.IsTilde) :
    A.HasIncompatibilityProperty := by
  intro D
  induction hA with
  | tp t => exact tp_incompat t D
  | join _ _ ihA ihB => exact join_incompat ihA ihB
  | diff _ _ ihA _ => exact fun μ ν hμ hν hc => ihA μ ν hμ.1 hν.1 hc
  | leftJoin _ _ ihA ihB => exact leftJoin_incompat ihA ihB
  | filter R _ ihA => exact fun μ ν hμ hν hc => ihA μ ν hμ.1 hν.1 hc
  | @proj S A _ hS ihA =>
    rcases hS with hS | hS
    · rintro _ _ ⟨μ, hμ, rfl⟩ ⟨ν, hν, rfl⟩ hc
      rw [restrict_eq_self (fun x hx => hS x (eval_pVars D A μ hμ x hx)),
        restrict_eq_self (fun x hx => hS x (eval_pVars D A ν hν x hx))] at hc ⊢
      exact ihA μ ν hμ hν hc
    · refine incompat_of_exact_dom (P := S) ?_
      rintro _ ⟨μ, hμ, rfl⟩ x
      exact ⟨fun hx => (bound_restrict.1 hx).1,
        fun hx => bound_restrict.2 ⟨hx, eval_cVars_bound D A μ hμ x (hS x hx)⟩⟩
  | @union A B _ _ h₁ h₂ h₃ _ _ =>
    refine incompat_of_exact_dom (P := A.cVars) ?_
    rintro μ (hμ | hμ) x
    · exact ⟨fun hx => (h₁ x).1 (eval_pVars D A μ hμ x hx), eval_cVars_bound D A μ hμ x⟩
    · exact ⟨fun hx => (h₂ x).2 (eval_pVars D B μ hμ x hx),
        fun hx => eval_cVars_bound D B μ hμ x ((h₃ x).1 ((h₂ x).1 hx))⟩

/-- The fragment 𝒜⁻ of [SML08] is contained in 𝒜̃. -/
theorem Alg.IsMinus.isTilde {A : Alg Var Term} (h : A.IsMinus) : A.IsTilde := by
  induction h with
  | tp t => exact .tp t
  | join _ _ _ _ ihA ihB => exact .join ihA ihB
  | diff _ _ _ _ ihA ihB => exact .diff ihA ihB
  | leftJoin _ _ _ _ ihA ihB => exact .leftJoin ihA ihB
  | filter R _ _ ihA => exact .filter R ihA

/-! ## `≡` is a congruence

`≡` is reflexive, symmetric and transitive, and it is preserved by every operator.
`calc` can chain `≡` steps. A rule can be applied to a subexpression with the congruence
lemmas, e.g. `(Figure2.JComm A B).join_left C : ((A ⋈ B) ⋈ C) ≡ ((B ⋈ A) ⋈ C)`. -/

namespace Alg.Equiv

open Alg

@[refl] theorem refl (A : Alg Var Term) : A ≡ A := fun _ => rfl

@[symm] theorem symm {A B : Alg Var Term} (h : A ≡ B) : B ≡ A := fun D => (h D).symm

theorem trans {A B C : Alg Var Term} (h₁ : A ≡ B) (h₂ : B ≡ C) : A ≡ C :=
  fun D => (h₁ D).trans (h₂ D)

instance : Trans (@Alg.Equiv Var Term) (@Alg.Equiv Var Term) (@Alg.Equiv Var Term) :=
  ⟨trans⟩

/-- `≡` gives membership-wise equality. -/
theorem mem_iff {A B : Alg Var Term} (h : A ≡ B) (D : Document Term) (μ : Mapping Var Term) :
    A.eval D μ ↔ B.eval D μ := by
  rw [h D]

theorem union {A A' B B' : Alg Var Term} (hA : A ≡ A') (hB : B ≡ B') :
    Alg.union A B ≡ Alg.union A' B' := fun D => by simp only [Alg.eval, hA D, hB D]

theorem join {A A' B B' : Alg Var Term} (hA : A ≡ A') (hB : B ≡ B') :
    Alg.join A B ≡ Alg.join A' B' := fun D => by simp only [Alg.eval, hA D, hB D]

theorem diff {A A' B B' : Alg Var Term} (hA : A ≡ A') (hB : B ≡ B') :
    Alg.diff A B ≡ Alg.diff A' B' := fun D => by simp only [Alg.eval, hA D, hB D]

theorem leftJoin {A A' B B' : Alg Var Term} (hA : A ≡ A') (hB : B ≡ B') :
    Alg.leftJoin A B ≡ Alg.leftJoin A' B' := fun D => by simp only [Alg.eval, hA D, hB D]

theorem filter (R : Cond Var Term) {A A' : Alg Var Term} (hA : A ≡ A') :
    Alg.filter R A ≡ Alg.filter R A' := fun D => by simp only [Alg.eval, hA D]

theorem proj (S : Var → Prop) {A A' : Alg Var Term} (hA : A ≡ A') :
    Alg.proj S A ≡ Alg.proj S A' := fun D => by simp only [Alg.eval, hA D]

theorem union_left {A A' : Alg Var Term} (h : A ≡ A') (B : Alg Var Term) :
    Alg.union A B ≡ Alg.union A' B := union h (refl B)
theorem union_right (A : Alg Var Term) {B B' : Alg Var Term} (h : B ≡ B') :
    Alg.union A B ≡ Alg.union A B' := union (refl A) h
theorem join_left {A A' : Alg Var Term} (h : A ≡ A') (B : Alg Var Term) :
    Alg.join A B ≡ Alg.join A' B := join h (refl B)
theorem join_right (A : Alg Var Term) {B B' : Alg Var Term} (h : B ≡ B') :
    Alg.join A B ≡ Alg.join A B' := join (refl A) h
theorem diff_left {A A' : Alg Var Term} (h : A ≡ A') (B : Alg Var Term) :
    Alg.diff A B ≡ Alg.diff A' B := diff h (refl B)
theorem diff_right (A : Alg Var Term) {B B' : Alg Var Term} (h : B ≡ B') :
    Alg.diff A B ≡ Alg.diff A B' := diff (refl A) h
theorem leftJoin_left {A A' : Alg Var Term} (h : A ≡ A') (B : Alg Var Term) :
    Alg.leftJoin A B ≡ Alg.leftJoin A' B := leftJoin h (refl B)
theorem leftJoin_right (A : Alg Var Term) {B B' : Alg Var Term} (h : B ≡ B') :
    Alg.leftJoin A B ≡ Alg.leftJoin A B' := leftJoin (refl A) h

end Alg.Equiv

/-- `A₁ ⟕ A₂ ≡ (A₁ ⋈ A₂) ∪ (A₁ \ A₂)`: the definition of `⟕` (the step "by semantics" in
[SML10] App. C.2). -/
theorem Alg.leftJoin_equiv_union (A₁ A₂ : Alg Var Term) :
    Alg.leftJoin A₁ A₂ ≡ Alg.union (Alg.join A₁ A₂) (Alg.diff A₁ A₂) := fun _ => rfl

/-! ## Expressions with empty results (`≡∅`)

Fig. 2 has rules whose right side is `∅`, e.g. (Inv) and (FBndII). There is no `∅`
expression in 𝒜, so these rules are stated with `≡∅`. The lemmas below let an empty
subexpression be removed from its surrounding expression. -/

namespace Alg.EquivEmpty

theorem congr {A B : Alg Var Term} (h : A ≡ B) (hA : A ≡∅) : B ≡∅ :=
  fun D => (h D).symm.trans (hA D)

theorem union_left {A : Alg Var Term} (hA : A ≡∅) (B : Alg Var Term) : Alg.union A B ≡ B :=
  fun D => by
    funext μ
    simp only [Alg.eval, mUnion, hA D, mEmpty, false_or]

theorem union_right (A : Alg Var Term) {B : Alg Var Term} (hB : B ≡∅) : Alg.union A B ≡ A :=
  fun D => by
    funext μ
    simp only [Alg.eval, mUnion, hB D, mEmpty, or_false]

theorem join_left {A : Alg Var Term} (hA : A ≡∅) (B : Alg Var Term) : (Alg.join A B) ≡∅ :=
  fun D => by
    funext μ
    simp only [Alg.eval, mJoin, hA D, mEmpty, false_and, exists_false]

theorem join_right (A : Alg Var Term) {B : Alg Var Term} (hB : B ≡∅) : (Alg.join A B) ≡∅ :=
  fun D => by
    funext μ
    simp only [Alg.eval, mJoin, hB D, mEmpty, false_and, and_false, exists_false]

theorem diff_left {A : Alg Var Term} (hA : A ≡∅) (B : Alg Var Term) : (Alg.diff A B) ≡∅ :=
  fun D => by
    funext μ
    simp only [Alg.eval, mDiff, hA D, mEmpty, false_and]

theorem diff_right (A : Alg Var Term) {B : Alg Var Term} (hB : B ≡∅) : Alg.diff A B ≡ A :=
  fun D => by
    funext μ
    simp only [Alg.eval, mDiff, hB D, mEmpty, false_imp_iff, implies_true, and_true]

theorem leftJoin_left {A : Alg Var Term} (hA : A ≡∅) (B : Alg Var Term) :
    (Alg.leftJoin A B) ≡∅ :=
  fun D => by
    funext μ
    simp only [Alg.eval, mLeftJoin, mUnion, mJoin, mDiff, hA D, mEmpty, false_and,
      exists_false, or_self]

theorem leftJoin_right (A : Alg Var Term) {B : Alg Var Term} (hB : B ≡∅) :
    Alg.leftJoin A B ≡ A :=
  fun D => by
    funext μ
    simp only [Alg.eval, mLeftJoin, mUnion, mJoin, mDiff, hB D, mEmpty, false_and,
      and_false, exists_false, false_imp_iff, implies_true, and_true, false_or]

theorem filter (R : Cond Var Term) {A : Alg Var Term} (hA : A ≡∅) : (Alg.filter R A) ≡∅ :=
  fun D => by
    funext μ
    simp only [Alg.eval, mSelect, hA D, mEmpty, false_and]

theorem proj (S : Var → Prop) {A : Alg Var Term} (hA : A ≡∅) : (Alg.proj S A) ≡∅ :=
  fun D => by
    funext μ
    simp only [Alg.eval, mProject, hA D, mEmpty, false_and, exists_false]

end Alg.EquivEmpty

end SparqlAlgebra
