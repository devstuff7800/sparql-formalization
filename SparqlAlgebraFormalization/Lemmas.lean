import SparqlAlgebraFormalization.Algebra

/-!
# Auxiliary lemmas

Basic facts about compatibility and merge of mappings, and about domains of
evaluated expressions (`vars` / `safeVars`). These are used to prove the
equivalences of Figure 1.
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

theorem merge_some_right {μ ν : Mapping Var Term} {x : Var} {b : Term}
    (hμ : μ x = none) (h : ν x = some b) : merge μ ν x = some b := by
  rw [merge_none_left hμ, h]

/-- If `μ₁ ∼ μ₂` then values of `μ₂` survive the merge. -/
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

/-- Two mappings with the same domain (given by `P`) that are compatible are equal. -/
theorem eq_of_same_dom {μ ν : Mapping Var Term} {P : Var → Prop}
    (hμ : ∀ x, Bound μ x ↔ P x) (hν : ∀ x, Bound ν x ↔ P x) (hc : Compatible μ ν) :
    μ = ν := by
  funext x
  by_cases hp : P x
  · obtain ⟨a, ha⟩ := (hμ x).2 hp
    obtain ⟨b, hb⟩ := (hν x).2 hp
    rw [ha, hb, hc x a b ha hb]
  · have h1 : μ x = none := by
      cases h : μ x with
      | none => rfl
      | some a => exact absurd ((hμ x).1 ⟨a, h⟩) hp
    have h2 : ν x = none := by
      cases h : ν x with
      | none => rfl
      | some a => exact absurd ((hν x).1 ⟨a, h⟩) hp
    rw [h1, h2]

/-! ## Restriction (projection) -/

open Classical in
theorem bound_restrict {S : Var → Prop} {ν : Mapping Var Term} {x : Var} :
    Bound (restrict S ν) x ↔ S x ∧ Bound ν x := by
  by_cases hS : S x
  · simp [Bound, restrict, hS]
  · simp [Bound, restrict, hS]

/-! ## Filter conditions only depend on the variables they mention -/

theorem Cond.sat_congr {R : Cond Var Term} {μ ν : Mapping Var Term}
    (h : ∀ y, R.vars y → μ y = ν y) : R.sat μ ↔ R.sat ν := by
  induction R with
  | bnd x =>
    have hx : μ x = ν x := h x rfl
    simp only [Cond.sat, Bound, hx]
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

/-- If all variables of `R` are bound in `a`, then `R` holds on `a ∪ b` iff it holds on `a`. -/
theorem sat_merge_iff {R : Cond Var Term} {a b : Mapping Var Term}
    (hR : ∀ y, R.vars y → Bound a y) : R.sat (merge a b) ↔ R.sat a :=
  Cond.sat_congr (fun y hy => merge_eq_left_of_bound (hR y hy))

/-! ## Domains of evaluated expressions -/

/-- Mappings produced by `A` only bind variables from `vars(A)`. -/
theorem eval_vars {Var Term : Type} (D : Document Term) (A : Alg Var Term) :
    ∀ μ, A.eval D μ → ∀ x, Bound μ x → A.vars x := by
  induction A with
  | tp t =>
    intro μ h x hx
    exact (h.1 x).1 hx
  | union A B ihA ihB =>
    intro μ h x hx
    rcases h with h | h
    · exact Or.inl (ihA μ h x hx)
    · exact Or.inr (ihB μ h x hx)
  | join A B ihA ihB =>
    intro μ h x hx
    obtain ⟨a, b, ha, hb, _, rfl⟩ := h
    rcases (bound_merge_iff a b x).1 hx with h1 | h1
    · exact Or.inl (ihA a ha x h1)
    · exact Or.inr (ihB b hb x h1)
  | diff A B ihA _ =>
    intro μ h x hx
    obtain ⟨h1, _⟩ := h
    exact Or.inl (ihA μ h1 x hx)
  | leftJoin A B ihA ihB =>
    intro μ h x hx
    rcases h with ⟨a, b, ha, hb, _, rfl⟩ | ⟨h1, _⟩
    · rcases (bound_merge_iff a b x).1 hx with h2 | h2
      · exact Or.inl (ihA a ha x h2)
      · exact Or.inr (ihB b hb x h2)
    · exact Or.inl (ihA μ h1 x hx)
  | filter R A ihA =>
    intro μ h x hx
    exact ihA μ h.1 x hx
  | proj S A ihA =>
    intro μ h x hx
    obtain ⟨ν, hν, rfl⟩ := h
    have hb := bound_restrict.1 hx
    exact ⟨hb.1, ihA ν hν x hb.2⟩

/-- Variables in `safeVars(A)` are bound in every mapping produced by `A`. -/
theorem eval_safe_bound {Var Term : Type} (D : Document Term) (A : Alg Var Term) :
    ∀ μ, A.eval D μ → ∀ x, A.safeVars x → Bound μ x := by
  induction A with
  | tp t =>
    intro μ h x hx
    exact (h.1 x).2 hx
  | union A B ihA ihB =>
    intro μ h x hx
    rcases h with h | h
    · exact ihA μ h x hx.1
    · exact ihB μ h x hx.2
  | join A B ihA ihB =>
    intro μ h x hx
    obtain ⟨a, b, ha, hb, _, rfl⟩ := h
    rcases hx with hx | hx
    · exact (bound_merge_iff a b x).2 (Or.inl (ihA a ha x hx))
    · exact (bound_merge_iff a b x).2 (Or.inr (ihB b hb x hx))
  | diff A B ihA _ =>
    intro μ h x hx
    obtain ⟨h1, _⟩ := h
    exact ihA μ h1 x hx
  | leftJoin A B ihA ihB =>
    intro μ h x hx
    rcases h with ⟨a, b, ha, _, _, rfl⟩ | ⟨h1, _⟩
    · exact (bound_merge_iff a b x).2 (Or.inl (ihA a ha x hx))
    · exact ihA μ h1 x hx
  | filter R A ihA =>
    intro μ h x hx
    exact ihA μ h.1 x hx
  | proj S A ihA =>
    intro μ h x hx
    obtain ⟨ν, hν, rfl⟩ := h
    exact bound_restrict.2 ⟨hx.2, ihA ν hν x hx.1⟩

end SparqlAlgebra
