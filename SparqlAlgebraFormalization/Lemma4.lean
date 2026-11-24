import SparqlAlgebraFormalization.Figure2

/-!
# Lemma 4 of [SML10]: filter elimination by substitution

Let `A` be built from triple patterns with `⋈` and `∪` only (`Alg.IsJoinUnion`), and let
`?x, ?y ∈ cVars(A)`. Then

* (FElimI)  `π_{S∖{?x}}(σ_{?x=?y}(A)) ≡ π_{S∖{?x}}(A^{?y}_{?x})`;
* (FElimII) `π_{S∖{?x}}(σ_{?x=c}(A)) ≡ π_{S∖{?x}}(A^{c}_{?x})`.

`A^v_{?x}` is `A.subst x v`. The projection must remove `?x`, because the right side no
longer binds it.

## Proof structure

Both rules follow from one statement about `A.subst x v` (`eval_subst`):
`μ ∈ ⟦A^v_{?x}⟧` iff `μ` is the image of some `ν ∈ ⟦A⟧` under a relation `Rel`, where
`Rel ν μ` says that `μ` is `ν` with `?x` renamed to `v`. The structure `SubstRel` lists
what `Rel` must satisfy for the induction over `⋈` and `∪` to go through. `relVar` (for
`v = ?y`) and `relConst` (for `v = c`) are the two instances.
-/

namespace SparqlAlgebra
namespace Lemma4

variable {Var Term : Type} [DecidableEq Var]

open Alg

/-! ## Generic induction -/

/-- A relation between mappings of `A` and mappings of `A^v_{?x}` that commutes with
triple-pattern evaluation and with `⋈`. -/
structure SubstRel (Var Term : Type) [DecidableEq Var] (x : Var) (v : Var ⊕ Term) where
  /-- `Rel ν μ`: `μ` is `ν` with `?x` renamed to `v`. -/
  Rel : Mapping Var Term → Mapping Var Term → Prop
  /-- The mappings `ν` that have an image. -/
  Good : Mapping Var Term → Prop
  rel_good : ∀ {ν μ}, Rel ν μ → Good ν
  unique : ∀ {ν μ μ'}, Rel ν μ → Rel ν μ' → μ = μ'
  exists_rel : ∀ {ν}, Good ν → ∃ μ, Rel ν μ
  good_left : ∀ {ν₁ ν₂}, Good (merge ν₁ ν₂) → Good ν₁
  good_right : ∀ {ν₁ ν₂}, Compatible ν₁ ν₂ → Good (merge ν₁ ν₂) → Good ν₂
  compat_iff : ∀ {ν₁ ν₂ μ₁ μ₂}, Rel ν₁ μ₁ → Rel ν₂ μ₂ →
    (Compatible μ₁ μ₂ ↔ Compatible ν₁ ν₂ ∧ Good (merge ν₁ ν₂))
  rel_merge : ∀ {ν₁ ν₂ μ₁ μ₂}, Rel ν₁ μ₁ → Rel ν₂ μ₂ → Compatible ν₁ ν₂ →
    Good (merge ν₁ ν₂) → Rel (merge ν₁ ν₂) (merge μ₁ μ₂)
  tp : ∀ (t : TriplePattern Var Term) (D : Document Term) μ,
    (t.subst x v).eval D μ ↔ ∃ ν, t.eval D ν ∧ Rel ν μ

/-- The results of `A^v_{?x}` are the images of the results of `A`. -/
theorem eval_subst {x : Var} {v : Var ⊕ Term} (Rl : SubstRel Var Term x v) (D : Document Term)
    {A : Alg Var Term} (hA : A.IsJoinUnion) :
    ∀ μ, (A.subst x v).eval D μ ↔ ∃ ν, A.eval D ν ∧ Rl.Rel ν μ := by
  induction hA with
  | tp t => exact Rl.tp t D
  | @union A B _ _ ihA ihB =>
    intro μ
    simp only [Alg.subst, Alg.eval, mUnion, ihA, ihB]
    constructor
    · rintro (⟨ν, h, r⟩ | ⟨ν, h, r⟩)
      · exact ⟨ν, Or.inl h, r⟩
      · exact ⟨ν, Or.inr h, r⟩
    · rintro ⟨ν, h | h, r⟩
      · exact Or.inl ⟨ν, h, r⟩
      · exact Or.inr ⟨ν, h, r⟩
  | @join A B _ _ ihA ihB =>
    intro μ
    simp only [Alg.subst, Alg.eval, mJoin]
    constructor
    · rintro ⟨μ₁, μ₂, h₁, h₂, hc, rfl⟩
      obtain ⟨ν₁, hν₁, r₁⟩ := (ihA μ₁).1 h₁
      obtain ⟨ν₂, hν₂, r₂⟩ := (ihB μ₂).1 h₂
      obtain ⟨hc', hg⟩ := (Rl.compat_iff r₁ r₂).1 hc
      exact ⟨merge ν₁ ν₂, ⟨ν₁, ν₂, hν₁, hν₂, hc', rfl⟩, Rl.rel_merge r₁ r₂ hc' hg⟩
    · rintro ⟨_, ⟨ν₁, ν₂, hν₁, hν₂, hc, rfl⟩, r⟩
      have hg := Rl.rel_good r
      obtain ⟨μ₁, r₁⟩ := Rl.exists_rel (Rl.good_left hg)
      obtain ⟨μ₂, r₂⟩ := Rl.exists_rel (Rl.good_right hc hg)
      exact ⟨μ₁, μ₂, (ihA μ₁).2 ⟨ν₁, hν₁, r₁⟩, (ihB μ₂).2 ⟨ν₂, hν₂, r₂⟩,
        (Rl.compat_iff r₁ r₂).2 ⟨hc, hg⟩, Rl.unique r (Rl.rel_merge r₁ r₂ hc hg)⟩

/-! ## Triple patterns after substitution -/

theorem substPos_inr (x : Var) (v : Var ⊕ Term) (c : Term) :
    substPos x v (.inr c) = .inr c := rfl

theorem substPos_inl_self (x : Var) (v : Var ⊕ Term) : substPos x v (.inl x : Var ⊕ Term) = v := by
  simp [substPos]

theorem substPos_inl_ne {x z : Var} (v : Var ⊕ Term) (h : z ≠ x) :
    substPos x v (.inl z : Var ⊕ Term) = .inl z := by
  simp [substPos, h]

theorem substPos_eq_inl_var {x y z : Var} (p : Var ⊕ Term) :
    substPos x (.inl y : Var ⊕ Term) p = .inl z ↔ (p = .inl x ∧ z = y) ∨ (p = .inl z ∧ z ≠ x) := by
  rcases p with w | c
  · by_cases hw : w = x
    · subst hw
      rw [substPos_inl_self]
      constructor
      · intro h
        exact Or.inl ⟨rfl, (Sum.inl.inj h).symm⟩
      · rintro (⟨_, rfl⟩ | ⟨h, hz⟩)
        · rfl
        · exact absurd (Sum.inl.inj h) (Ne.symm hz)
    · rw [substPos_inl_ne _ hw]
      constructor
      · intro h
        exact Or.inr ⟨h, fun e => hw (Sum.inl.inj h ▸ e)⟩
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact absurd (Sum.inl.inj h) hw
        · exact h
  · simp [substPos]

theorem substPos_eq_inl_const {x z : Var} {c : Term} (p : Var ⊕ Term) :
    substPos x (.inr c : Var ⊕ Term) p = .inl z ↔ p = .inl z ∧ z ≠ x := by
  rcases p with w | d
  · by_cases hw : w = x
    · subst hw
      rw [substPos_inl_self]
      simp only [reduceCtorEq, Sum.inl.injEq, false_iff, not_and]
      exact fun h => h ▸ fun h' => h' rfl
    · rw [substPos_inl_ne _ hw]
      constructor
      · intro h
        exact ⟨h, fun e => hw (Sum.inl.inj h ▸ e)⟩
      · exact And.left
  · simp [substPos]

theorem vars_subst_var (x y : Var) (t : TriplePattern Var Term) (z : Var) :
    (t.subst x (.inl y)).vars z ↔ (t.vars x ∧ z = y) ∨ (t.vars z ∧ z ≠ x) := by
  simp only [TriplePattern.vars, TriplePattern.subst, substPos_eq_inl_var]
  constructor
  · rintro ((⟨h, e⟩ | ⟨h, e⟩) | (⟨h, e⟩ | ⟨h, e⟩) | (⟨h, e⟩ | ⟨h, e⟩))
    · exact Or.inl ⟨Or.inl h, e⟩
    · exact Or.inr ⟨Or.inl h, e⟩
    · exact Or.inl ⟨Or.inr (Or.inl h), e⟩
    · exact Or.inr ⟨Or.inr (Or.inl h), e⟩
    · exact Or.inl ⟨Or.inr (Or.inr h), e⟩
    · exact Or.inr ⟨Or.inr (Or.inr h), e⟩
  · rintro (⟨h | h | h, e⟩ | ⟨h | h | h, e⟩)
    · exact Or.inl (Or.inl ⟨h, e⟩)
    · exact Or.inr (Or.inl (Or.inl ⟨h, e⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨h, e⟩))
    · exact Or.inl (Or.inr ⟨h, e⟩)
    · exact Or.inr (Or.inl (Or.inr ⟨h, e⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨h, e⟩))

theorem vars_subst_const (x : Var) (c : Term) (t : TriplePattern Var Term) (z : Var) :
    (t.subst x (.inr c)).vars z ↔ t.vars z ∧ z ≠ x := by
  simp only [TriplePattern.vars, TriplePattern.subst, substPos_eq_inl_const]
  constructor
  · rintro (⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩)
    · exact ⟨Or.inl h, e⟩
    · exact ⟨Or.inr (Or.inl h), e⟩
    · exact ⟨Or.inr (Or.inr h), e⟩
  · rintro ⟨h | h | h, e⟩
    · exact Or.inl ⟨h, e⟩
    · exact Or.inr (Or.inl ⟨h, e⟩)
    · exact Or.inr (Or.inr ⟨h, e⟩)

omit [DecidableEq Var] in
/-- Evaluate a triple pattern from its three position values. -/
theorem tp_eval_iff_of_posVal {t t' : TriplePattern Var Term} {ν μ : Mapping Var Term}
    {D : Document Term} (hs : posVal μ t'.s = posVal ν t.s) (hp : posVal μ t'.p = posVal ν t.p)
    (ho : posVal μ t'.o = posVal ν t.o) (hdom : ∀ z, Bound μ z ↔ t'.vars z)
    (hν : t.eval D ν) : t'.eval D μ := by
  obtain ⟨-, a, b, c, h₁, h₂, h₃, hD⟩ := hν
  exact ⟨hdom, a, b, c, hs.trans h₁, hp.trans h₂, ho.trans h₃, hD⟩

/-! ## Renaming `?x` to `?y` -/

section RelVar

variable (x y : Var)

/-- `?x` and `?y` do not have different values in `ν`. -/
def ConsVar (ν : Mapping Var Term) : Prop := ∀ a b, ν x = some a → ν y = some b → a = b

/-- `μ` is `ν` with `?x` renamed to `?y`. -/
def RelVar (ν μ : Mapping Var Term) : Prop :=
  μ x = none ∧ (∀ z, z ≠ x → z ≠ y → μ z = ν z) ∧ μ y = (ν y).or (ν x) ∧ ConsVar x y ν

variable {x y}

omit [DecidableEq Var] in
theorem consVar_or {ν : Mapping Var Term} (hc : ConsVar x y ν) {a : Term} (h : ν x = some a) :
    (ν y).or (ν x) = some a := by
  cases hy : ν y with
  | none => rw [h]; rfl
  | some b => rw [hc a b h hy]; rfl

theorem or_some_cases {o₁ o₂ : Option Term} {a : Term} (h : o₁.or o₂ = some a) :
    o₁ = some a ∨ o₂ = some a := by
  cases o₁ with
  | none => exact Or.inr h
  | some b => exact Or.inl h

omit [DecidableEq Var] in
theorem merge_some_cases {ν₁ ν₂ : Mapping Var Term} {z : Var} {a : Term}
    (h : merge ν₁ ν₂ z = some a) : ν₁ z = some a ∨ ν₂ z = some a :=
  or_some_cases h

omit [DecidableEq Var] in
/-- With `ν₁ ∼ ν₂` and `ConsVar (ν₁ ∪ ν₂)`, all values of `?x` and `?y` in `ν₁`, `ν₂` agree. -/
theorem vals_agree {ν₁ ν₂ : Mapping Var Term} (hc : Compatible ν₁ ν₂)
    (hg : ConsVar x y (merge ν₁ ν₂)) {a b : Term} {w w' : Var}
    (hw : w = x ∨ w = y) (hw' : w' = x ∨ w' = y)
    (ha : ν₁ w = some a ∨ ν₂ w = some a) (hb : ν₁ w' = some b ∨ ν₂ w' = some b) : a = b := by
  have ma : merge ν₁ ν₂ w = some a := ha.elim merge_some_left (merge_some_of_right hc)
  have mb : merge ν₁ ν₂ w' = some b := hb.elim merge_some_left (merge_some_of_right hc)
  rcases hw with rfl | rfl <;> rcases hw' with rfl | rfl
  · exact Option.some.inj (ma.symm.trans mb)
  · exact hg a b ma mb
  · exact (hg b a mb ma).symm
  · exact Option.some.inj (ma.symm.trans mb)

omit [DecidableEq Var] in
theorem relVar_y_some {ν μ : Mapping Var Term} (r : RelVar x y ν μ) {a : Term}
    (h : μ y = some a) : ν y = some a ∨ ν x = some a := by
  rw [r.2.2.1] at h
  exact or_some_cases h

theorem relVar_compat_iff (hxy : x ≠ y) {ν₁ ν₂ μ₁ μ₂ : Mapping Var Term}
    (r₁ : RelVar x y ν₁ μ₁) (r₂ : RelVar x y ν₂ μ₂) :
    Compatible μ₁ μ₂ ↔ Compatible ν₁ ν₂ ∧ ConsVar x y (merge ν₁ ν₂) := by
  constructor
  · intro hc
    have key : ∀ {a b : Term} {w w' : Var}, (w = x ∨ w = y) → (w' = x ∨ w' = y) →
        (ν₁ w = some a ∨ ν₂ w = some a) → (ν₁ w' = some b ∨ ν₂ w' = some b) → a = b := by
      intro a b w w' hw hw' ha hb
      have img : ∀ {c : Term} {u : Var}, (u = x ∨ u = y) → (ν₁ u = some c ∨ ν₂ u = some c) →
          μ₁ y = some c ∨ μ₂ y = some c := by
        rintro c u (rfl | rfl) (h | h)
        · exact Or.inl (r₁.2.2.1.trans (consVar_or r₁.2.2.2 h))
        · exact Or.inr (r₂.2.2.1.trans (consVar_or r₂.2.2.2 h))
        · exact Or.inl (r₁.2.2.1.trans (by rw [h]; rfl))
        · exact Or.inr (r₂.2.2.1.trans (by rw [h]; rfl))
      rcases img hw ha with ha' | ha' <;> rcases img hw' hb with hb' | hb'
      · exact Option.some.inj (ha'.symm.trans hb')
      · exact hc y a b ha' hb'
      · exact (hc y b a hb' ha').symm
      · exact Option.some.inj (ha'.symm.trans hb')
    refine ⟨fun z a b ha hb => ?_, fun a b ha hb => ?_⟩
    · by_cases hzx : z = x
      · subst hzx
        exact key (Or.inl rfl) (Or.inl rfl) (Or.inl ha) (Or.inr hb)
      by_cases hzy : z = y
      · subst hzy
        exact key (Or.inr rfl) (Or.inr rfl) (Or.inl ha) (Or.inr hb)
      exact hc z a b (by rw [r₁.2.1 z hzx hzy]; exact ha) (by rw [r₂.2.1 z hzx hzy]; exact hb)
    · exact key (Or.inl rfl) (Or.inr rfl) (merge_some_cases ha) (merge_some_cases hb)
  · rintro ⟨hc, hg⟩ z a b ha hb
    by_cases hzx : z = x
    · subst hzx
      rw [r₁.1] at ha
      cases ha
    by_cases hzy : z = y
    · subst hzy
      have ha' := relVar_y_some r₁ ha
      have hb' := relVar_y_some r₂ hb
      rcases ha' with ha' | ha' <;> rcases hb' with hb' | hb'
      · exact vals_agree hc hg (Or.inr rfl) (Or.inr rfl) (Or.inl ha') (Or.inr hb')
      · exact vals_agree hc hg (Or.inr rfl) (Or.inl rfl) (Or.inl ha') (Or.inr hb')
      · exact vals_agree hc hg (Or.inl rfl) (Or.inr rfl) (Or.inl ha') (Or.inr hb')
      · exact vals_agree hc hg (Or.inl rfl) (Or.inl rfl) (Or.inl ha') (Or.inr hb')
    rw [r₁.2.1 z hzx hzy] at ha
    rw [r₂.2.1 z hzx hzy] at hb
    exact hc z a b ha hb

omit [DecidableEq Var] in
theorem relVar_merge {ν₁ ν₂ μ₁ μ₂ : Mapping Var Term} (r₁ : RelVar x y ν₁ μ₁)
    (r₂ : RelVar x y ν₂ μ₂) (hc : Compatible ν₁ ν₂) (hg : ConsVar x y (merge ν₁ ν₂)) :
    RelVar x y (merge ν₁ ν₂) (merge μ₁ μ₂) := by
  refine ⟨?_, fun z hzx hzy => ?_, ?_, hg⟩
  · show (μ₁ x).or (μ₂ x) = none
    rw [r₁.1, r₂.1]
    rfl
  · show (μ₁ z).or (μ₂ z) = (ν₁ z).or (ν₂ z)
    rw [r₁.2.1 z hzx hzy, r₂.2.1 z hzx hzy]
  · show (μ₁ y).or (μ₂ y) = ((ν₁ y).or (ν₂ y)).or ((ν₁ x).or (ν₂ x))
    rw [r₁.2.2.1, r₂.2.2.1]
    have agree := fun {a b : Term} {w w' : Var} => @vals_agree Var Term x y ν₁ ν₂ hc hg a b w w'
    cases h1 : ν₁ y <;> cases h2 : ν₁ x <;> cases h3 : ν₂ y <;> cases h4 : ν₂ x <;>
      simp only [Option.or, Option.some.injEq] <;>
      first
      | rfl
      | exact agree (Or.inr rfl) (Or.inr rfl) (Or.inl h1) (Or.inr h3)
      | exact agree (Or.inr rfl) (Or.inl rfl) (Or.inl h1) (Or.inl h2)
      | exact agree (Or.inl rfl) (Or.inr rfl) (Or.inl h2) (Or.inr h3)
      | exact agree (Or.inr rfl) (Or.inl rfl) (Or.inr h3) (Or.inl h2)
      | exact agree (Or.inl rfl) (Or.inr rfl) (Or.inl h2) (Or.inl h1)
      | exact agree (Or.inl rfl) (Or.inl rfl) (Or.inl h2) (Or.inr h4)
      | exact agree (Or.inr rfl) (Or.inl rfl) (Or.inr h3) (Or.inr h4)
      | exact agree (Or.inl rfl) (Or.inr rfl) (Or.inr h4) (Or.inr h3)
      | exact agree (Or.inr rfl) (Or.inl rfl) (Or.inl h1) (Or.inr h4)
      | exact agree (Or.inl rfl) (Or.inr rfl) (Or.inr h4) (Or.inl h1)
      | exact agree (Or.inr rfl) (Or.inr rfl) (Or.inr h3) (Or.inl h1)

theorem posVal_relVar {ν μ : Mapping Var Term} (r : RelVar x y ν μ) {p : Var ⊕ Term}
    (hb : ∀ w, p = .inl w → Bound ν w) :
    posVal μ (substPos x (.inl y) p) = posVal ν p := by
  rcases p with w | c
  · obtain ⟨a, ha⟩ := hb w rfl
    by_cases hwx : w = x
    · subst hwx
      rw [substPos_inl_self]
      exact r.2.2.1.trans ((consVar_or r.2.2.2 ha).trans ha.symm)
    · rw [substPos_inl_ne _ hwx]
      by_cases hwy : w = y
      · subst hwy
        show μ w = ν w
        rw [r.2.2.1, ha]
        rfl
      · exact r.2.1 w hwx hwy
  · rfl

open Classical in
theorem tp_relVar (hxy : x ≠ y) (t : TriplePattern Var Term) (D : Document Term)
    (μ : Mapping Var Term) :
    (t.subst x (.inl y)).eval D μ ↔ ∃ ν, t.eval D ν ∧ RelVar x y ν μ := by
  have hvars := vars_subst_var (Term := Term) x y t
  constructor
  · rintro ⟨hdom, a, b, c, hs, hp, ho, hD⟩
    let ν : Mapping Var Term := fun z =>
      if z = x then (if t.vars x then μ y else none)
      else if z = y then (if t.vars y then μ y else none) else μ z
    have hνx : ν x = if t.vars x then μ y else none := by simp [ν]
    have hνy : ν y = if t.vars y then μ y else none := by simp [ν, Ne.symm hxy]
    have hνz : ∀ z, z ≠ x → z ≠ y → ν z = μ z := fun z h1 h2 => by simp [ν, h1, h2]
    have hμy : Bound μ y ↔ t.vars x ∨ t.vars y := by
      rw [hdom, hvars]
      exact ⟨fun h => h.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1),
        fun h => h.elim (fun h => Or.inl ⟨h, rfl⟩) (fun h => Or.inr ⟨h, Ne.symm hxy⟩)⟩
    have hμx : μ x = none :=
      not_bound_iff.1 fun h => by
        rcases (hdom x).1 h |> (hvars x).1 with h | h
        · exact hxy h.2
        · exact h.2 rfl
    have hνdom : ∀ z, Bound ν z ↔ t.vars z := by
      intro z
      by_cases hzx : z = x
      · subst hzx
        rw [Bound, hνx]
        by_cases hv : t.vars z
        · simp only [hv, ↓reduceIte, iff_true]
          exact hμy.2 (Or.inl hv)
        · simp [hv]
      by_cases hzy : z = y
      · subst hzy
        rw [Bound, hνy]
        by_cases hv : t.vars z
        · simp only [hv, ↓reduceIte, iff_true]
          exact hμy.2 (Or.inr hv)
        · simp [hv]
      · rw [Bound, hνz z hzx hzy, ← Bound, hdom, hvars]
        exact ⟨fun h => h.elim (fun h => absurd h.2 hzy) And.left, fun h => Or.inr ⟨h, hzx⟩⟩
    have hcons : ConsVar x y ν := by
      intro a b ha hb
      rw [hνx] at ha
      rw [hνy] at hb
      by_cases hvx : t.vars x <;> by_cases hvy : t.vars y <;>
        simp only [hvx, hvy, ↓reduceIte, reduceCtorEq] at ha hb
      exact Option.some.inj (ha.symm.trans hb)
    have r : RelVar x y ν μ := by
      refine ⟨hμx, fun z h1 h2 => (hνz z h1 h2).symm, ?_, hcons⟩
      rw [hνx, hνy]
      by_cases hvx : t.vars x <;> by_cases hvy : t.vars y <;> simp only [hvx, hvy, ↓reduceIte] <;>
        first
        | rfl
        | (cases μ y <;> rfl)
        | exact not_bound_iff.1 fun h => (hμy.1 h).elim hvx hvy
    refine ⟨ν, ?_, r⟩
    have pos : ∀ p : Var ⊕ Term, (∀ w, p = .inl w → t.vars w) →
        posVal ν p = posVal μ (substPos x (.inl y) p) := fun p hp =>
      (posVal_relVar r fun w hw => (hνdom w).2 (hp w hw)).symm
    refine ⟨hνdom, a, b, c, ?_, ?_, ?_, hD⟩
    · rw [pos t.s fun w hw => Or.inl hw]; exact hs
    · rw [pos t.p fun w hw => Or.inr (Or.inl hw)]; exact hp
    · rw [pos t.o fun w hw => Or.inr (Or.inr hw)]; exact ho
  · rintro ⟨ν, hν, r⟩
    have hb : ∀ p : Var ⊕ Term, (∀ w, p = .inl w → t.vars w) → ∀ w, p = .inl w → Bound ν w :=
      fun p hp w hw => (hν.1 w).2 (hp w hw)
    refine tp_eval_iff_of_posVal (posVal_relVar r (hb t.s fun w hw => Or.inl hw))
      (posVal_relVar r (hb t.p fun w hw => Or.inr (Or.inl hw)))
      (posVal_relVar r (hb t.o fun w hw => Or.inr (Or.inr hw))) ?_ hν
    intro z
    rw [hvars]
    by_cases hzx : z = x
    · subst hzx
      rw [Bound, r.1]
      simp only [reduceCtorEq, exists_false, false_iff, not_or, not_and]
      exact ⟨fun _ => hxy, fun _ h => h rfl⟩
    by_cases hzy : z = y
    · subst hzy
      rw [Bound, r.2.2.1]
      have e : (∃ a, (ν z).or (ν x) = some a) ↔ Bound ν z ∨ Bound ν x := by
        constructor
        · rintro ⟨a, h⟩
          exact (or_some_cases h).elim (fun h => Or.inl ⟨a, h⟩) (fun h => Or.inr ⟨a, h⟩)
        · rintro (⟨a, h⟩ | ⟨a, h⟩)
          · exact ⟨a, by rw [h]; rfl⟩
          · exact ⟨a, consVar_or r.2.2.2 h⟩
      rw [e, hν.1, hν.1]
      exact ⟨fun h => h.elim (fun h => Or.inr ⟨h, hzx⟩) (fun h => Or.inl ⟨h, rfl⟩),
        fun h => h.elim (fun h => Or.inr h.1) (fun h => Or.inl h.1)⟩
    · rw [Bound, r.2.1 z hzx hzy, ← Bound, hν.1]
      exact ⟨fun h => Or.inr ⟨h, hzx⟩, fun h => h.elim (fun h => absurd h.2 hzy) And.left⟩

open Classical in
/-- `RelVar` satisfies the requirements of `SubstRel` when `?x ≠ ?y`. -/
noncomputable def relVar (hxy : x ≠ y) : SubstRel Var Term x (.inl y) where
  Rel := RelVar x y
  Good := ConsVar x y
  rel_good r := r.2.2.2
  unique r r' := by
    funext z
    by_cases hzx : z = x
    · subst hzx; rw [r.1, r'.1]
    by_cases hzy : z = y
    · subst hzy; rw [r.2.2.1, r'.2.2.1]
    · rw [r.2.1 z hzx hzy, r'.2.1 z hzx hzy]
  exists_rel {ν} hg := by
    refine ⟨fun z => if z = x then none else if z = y then (ν y).or (ν x) else ν z,
      by simp, fun z h1 h2 => by simp [h1, h2], by simp [Ne.symm hxy], hg⟩
  good_left hg a b ha hb := hg a b (merge_some_left ha) (merge_some_left hb)
  good_right hc hg a b ha hb := hg a b (merge_some_of_right hc ha) (merge_some_of_right hc hb)
  compat_iff r₁ r₂ := relVar_compat_iff hxy r₁ r₂
  rel_merge r₁ r₂ hc hg := relVar_merge r₁ r₂ hc hg
  tp := tp_relVar hxy

end RelVar

/-! ## Replacing `?x` by a constant `c` -/

section RelConst

variable (x : Var) (c : Term)

/-- `?x` is unbound in `ν` or bound to `c`. -/
def ConsConst (ν : Mapping Var Term) : Prop := ∀ a, ν x = some a → a = c

/-- `μ` is `ν` with the binding `?x ↦ c` removed. -/
def RelConst (ν μ : Mapping Var Term) : Prop :=
  μ = restrict (· ≠ x) ν ∧ ConsConst x c ν

variable {x c}

theorem relConst_compat_iff {ν₁ ν₂ μ₁ μ₂ : Mapping Var Term}
    (r₁ : RelConst x c ν₁ μ₁) (r₂ : RelConst x c ν₂ μ₂) :
    Compatible μ₁ μ₂ ↔ Compatible ν₁ ν₂ := by
  rw [r₁.1, r₂.1]
  refine ⟨fun hc z a b ha hb => ?_, Compatible.restrict _ _⟩
  by_cases hzx : z = x
  · subst hzx
    exact (r₁.2 a ha).trans (r₂.2 b hb).symm
  · exact hc z a b (by rw [restrict_apply_pos (S := (· ≠ x)) hzx]; exact ha)
      (by rw [restrict_apply_pos (S := (· ≠ x)) hzx]; exact hb)

open Classical in
theorem tp_relConst (t : TriplePattern Var Term) (D : Document Term) (μ : Mapping Var Term) :
    (t.subst x (.inr c)).eval D μ ↔ ∃ ν, t.eval D ν ∧ RelConst x c ν μ := by
  have hvars := vars_subst_const x c t
  have pos : ∀ {ν : Mapping Var Term}, RelConst x c ν μ → ∀ p : Var ⊕ Term,
      (∀ w, p = .inl w → Bound ν w) → posVal μ (substPos x (.inr c) p) = posVal ν p := by
    intro ν r p hb
    rcases p with w | d
    · by_cases hwx : w = x
      · subst hwx
        rw [substPos_inl_self]
        obtain ⟨a, ha⟩ := hb w rfl
        show some c = ν w
        rw [ha, r.2 a ha]
      · rw [substPos_inl_ne _ hwx, r.1]
        exact restrict_apply_pos (S := (· ≠ x)) hwx
    · rfl
  constructor
  · rintro ⟨hdom, a, b, d, hs, hp, ho, hD⟩
    let ν : Mapping Var Term := fun z => if z = x then (if t.vars x then some c else none) else μ z
    have hμx : μ x = none := not_bound_iff.1 fun h => ((hvars x).1 ((hdom x).1 h)).2 rfl
    have hνdom : ∀ z, Bound ν z ↔ t.vars z := by
      intro z
      by_cases hzx : z = x
      · subst hzx
        by_cases hv : t.vars z <;> simp [ν, Bound, hv]
      · have : ν z = μ z := by simp [ν, hzx]
        rw [Bound, this, ← Bound, hdom, hvars]
        exact ⟨And.left, fun h => ⟨h, hzx⟩⟩
    have r : RelConst x c ν μ := by
      refine ⟨?_, fun a ha => ?_⟩
      · funext z
        by_cases hzx : z = x
        · subst hzx
          rw [hμx, restrict_apply_neg (S := (· ≠ z)) (not_not_intro rfl)]
        · rw [restrict_apply_pos (S := (· ≠ x)) hzx]
          simp [ν, hzx]
      · have hvx : t.vars x := (hνdom x).1 ⟨a, ha⟩
        simp only [ν, hvx, ↓reduceIte] at ha
        exact (Option.some.inj ha).symm
    refine ⟨ν, ⟨hνdom, a, b, d, ?_, ?_, ?_, hD⟩, r⟩
    · rw [← pos r t.s fun w hw => (hνdom w).2 (Or.inl hw)]; exact hs
    · rw [← pos r t.p fun w hw => (hνdom w).2 (Or.inr (Or.inl hw))]; exact hp
    · rw [← pos r t.o fun w hw => (hνdom w).2 (Or.inr (Or.inr hw))]; exact ho
  · rintro ⟨ν, hν, r⟩
    have hb : ∀ p : Var ⊕ Term, (∀ w, p = .inl w → t.vars w) → ∀ w, p = .inl w → Bound ν w :=
      fun p hp w hw => (hν.1 w).2 (hp w hw)
    refine tp_eval_iff_of_posVal (pos r _ (hb t.s fun w hw => Or.inl hw))
      (pos r _ (hb t.p fun w hw => Or.inr (Or.inl hw)))
      (pos r _ (hb t.o fun w hw => Or.inr (Or.inr hw))) ?_ hν
    intro z
    rw [hvars, r.1, bound_restrict, hν.1]
    exact And.comm

/-- `RelConst` satisfies the requirements of `SubstRel`. -/
def relConst : SubstRel Var Term x (.inr c) where
  Rel := RelConst x c
  Good := ConsConst x c
  rel_good r := r.2
  unique r r' := r.1.trans r'.1.symm
  exists_rel {ν} hg := ⟨_, show RelConst x c ν _ from ⟨rfl, hg⟩⟩
  good_left hg a ha := hg a (merge_some_left ha)
  good_right hc hg a ha := hg a (merge_some_of_right hc ha)
  compat_iff r₁ r₂ := by
    rw [relConst_compat_iff r₁ r₂]
    exact ⟨fun hc => ⟨hc, fun a ha => (merge_some_cases ha).elim (r₁.2 a) (r₂.2 a)⟩, And.left⟩
  rel_merge r₁ r₂ _ hg := ⟨by rw [r₁.1, r₂.1, restrict_merge], hg⟩
  tp := tp_relConst

end RelConst

/-! ## The rules -/

theorem TriplePattern.subst_self (x : Var) (t : TriplePattern Var Term) :
    t.subst x (.inl x) = t := by
  have h : ∀ p : Var ⊕ Term, substPos x (.inl x) p = p := by
    rintro (w | d)
    · by_cases hw : w = x
      · subst hw; exact substPos_inl_self _ _
      · exact substPos_inl_ne _ hw
    · rfl
  cases t
  simp only [TriplePattern.subst, h]

theorem Alg.subst_self (x : Var) (A : Alg Var Term) : A.subst x (.inl x) = A := by
  induction A with
  | tp t => exact congrArg Alg.tp (TriplePattern.subst_self x t)
  | union A B ihA ihB | join A B ihA ihB | diff A B ihA ihB | leftJoin A B ihA ihB =>
    simp only [Alg.subst, ihA, ihB]
  | filter R A ih | proj S A ih => simp only [Alg.subst, ih]

/-- (FElimI) If `A` is built from triple patterns with `⋈` and `∪`, and
`?x, ?y ∈ cVars(A)`, then `π_{S∖{?x}}(σ_{?x=?y}(A)) ≡ π_{S∖{?x}}(A^{?y}_{?x})`. -/
theorem FElimI (A : Alg Var Term) (hA : A.IsJoinUnion) (S : Var → Prop) (x y : Var)
    (hx : A.cVars x) (hy : A.cVars y) :
    proj (fun z => S z ∧ z ≠ x) (filter (.eqVar x y) A) ≡
      proj (fun z => S z ∧ z ≠ x) (A.subst x (.inl y)) := by
  intro D
  by_cases hxy : x = y
  · subst hxy
    rw [Alg.subst_self]
    refine Alg.Equiv.proj _ (Figure2.FBndI A x hx |>.symm.trans ?_).symm D
    intro D
    funext μ
    simp only [Alg.eval, mSelect, Cond.sat, Bound]
    apply propext
    constructor
    · rintro ⟨h, a, ha⟩
      exact ⟨h, a, ha, ha⟩
    · rintro ⟨h, a, ha, _⟩
      exact ⟨h, a, ha⟩
  have key := eval_subst (relVar (Term := Term) hxy) D hA
  have hres : ∀ {ν μ : Mapping Var Term}, RelVar x y ν μ → Bound ν y →
      restrict (fun z => S z ∧ z ≠ x) ν = restrict (fun z => S z ∧ z ≠ x) μ := by
    intro ν μ r hb
    funext z
    by_cases hz : S z ∧ z ≠ x
    · rw [restrict_apply_pos (S := fun z => S z ∧ z ≠ x) hz,
        restrict_apply_pos (S := fun z => S z ∧ z ≠ x) hz]
      by_cases hzy : z = y
      · subst hzy
        obtain ⟨a, ha⟩ := hb
        rw [r.2.2.1, ha]
        rfl
      · exact (r.2.1 z hz.2 hzy).symm
    · rw [restrict_apply_neg (S := fun z => S z ∧ z ≠ x) hz,
        restrict_apply_neg (S := fun z => S z ∧ z ≠ x) hz]
  funext μ
  simp only [Alg.eval, mProject, mSelect, Cond.sat]
  apply propext
  constructor
  · rintro ⟨ν, ⟨hν, a, hax, hay⟩, rfl⟩
    have hg : ConsVar x y ν := fun p q hp hq => by
      rw [hax] at hp; rw [hay] at hq
      exact (Option.some.inj hp).symm.trans (Option.some.inj hq)
    obtain ⟨μ', r⟩ := (relVar (Term := Term) hxy).exists_rel hg
    exact ⟨μ', (key μ').2 ⟨ν, hν, r⟩, hres r ⟨a, hay⟩⟩
  · rintro ⟨μ', hμ', rfl⟩
    obtain ⟨ν, hν, r⟩ := (key μ').1 hμ'
    obtain ⟨a, ha⟩ := eval_cVars_bound D A ν hν x hx
    obtain ⟨b, hb⟩ := eval_cVars_bound D A ν hν y hy
    obtain rfl := r.2.2.2 a b ha hb
    exact ⟨ν, ⟨hν, a, ha, hb⟩, (hres r ⟨a, hb⟩).symm⟩

/-- (FElimII) If `A` is built from triple patterns with `⋈` and `∪`, and `?x ∈ cVars(A)`,
then `π_{S∖{?x}}(σ_{?x=c}(A)) ≡ π_{S∖{?x}}(A^{c}_{?x})`. -/
theorem FElimII (A : Alg Var Term) (hA : A.IsJoinUnion) (S : Var → Prop) (x : Var) (c : Term)
    (hx : A.cVars x) :
    proj (fun z => S z ∧ z ≠ x) (filter (.eqConst x c) A) ≡
      proj (fun z => S z ∧ z ≠ x) (A.subst x (.inr c)) := by
  intro D
  have key := eval_subst (relConst (x := x) (c := c)) D hA
  have hres : ∀ ν : Mapping Var Term,
      restrict (fun z => S z ∧ z ≠ x) ν =
        restrict (fun z => S z ∧ z ≠ x) (restrict (· ≠ x) ν) := fun ν =>
    (Figure2.restrict_restrict_of_sub (fun _ h => h.2) ν).symm
  funext μ
  simp only [Alg.eval, mProject, mSelect, Cond.sat]
  apply propext
  constructor
  · rintro ⟨ν, ⟨hν, hc⟩, rfl⟩
    have hg : ConsConst x c ν := fun a ha => Option.some.inj (ha.symm.trans hc)
    exact ⟨_, (key _).2 ⟨ν, hν, rfl, hg⟩, hres ν⟩
  · rintro ⟨μ', hμ', rfl⟩
    obtain ⟨ν, hν, r⟩ := (key μ').1 hμ'
    obtain ⟨a, ha⟩ := eval_cVars_bound D A ν hν x hx
    refine ⟨ν, ⟨hν, ?_⟩, ?_⟩
    · rw [ha, r.2 a ha]
    · rw [r.1]
      exact (hres ν).symm

end Lemma4
end SparqlAlgebra
