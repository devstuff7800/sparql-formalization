import SparqlAlgebraFormalization.Optimizer.Semantics
import SparqlAlgebraFormalization.Figure2

/-!
# Which variables of an operand an operator looks at

The optimizer is justified by one family of facts: to compute `π_N(F(Ω₁, Ω₂))`, an operator
`F` only needs `π_T(Ω₁)` for a suitable `T ⊇ N`, i.e.

  `π_N(F(Ω₁, Ω₂)) = π_N(F(π_T(Ω₁), Ω₂))`.

These are one-sided versions of the projection-pushing rules (PJPush), (PMPush), (PLPush)
and (PFPush) of [SML10] Fig. 2, stated for mapping sets and for the extra operators of
`Opt.Pat`. They are proved with the lemmas on `restrict`, `merge` and compatibility from
`Properties.lean` and `Figure2.lean`.

The second group of facts are the elimination rules used by the optimizer:

* `mLeftJoinP_drop`: `π_N(Ω₁ ⟕_P Ω₂) = π_N(Ω₁)` if every variable of `N` that `Ω₂` can bind
  is certainly bound by `Ω₁`. This is "dropping a useless `OPTIONAL`".
* `mProject_elim`: `π_N(π_S(Ω)) = π_N(Ω)` if every variable of `N` that `Ω` can bind is
  in `S`. This is "flattening a subquery".
* `mExtend_elim`: `π_N(Extend(Ω, v, f)) = π_N(Ω)` if `v ∉ N` ("dropping an unused `BIND`").

The last section states the first two as rules of the algebra `Alg` of [SML10]
(`OptElim`, `PElim`), in the style of `Figure2.lean`.
-/

namespace SparqlAlgebra

namespace Opt

open Figure2 (mProject_congr mProject_union restrict_restrict_of_sub)

variable {Var Term : Type}

/-! ## Projections -/

theorem mProject_mProject (N S : Var → Prop) (Ω : MappingSet Var Term) :
    mProject N (mProject S Ω) = mProject (fun x => N x ∧ S x) Ω := by
  funext μ
  apply propext
  constructor
  · rintro ⟨_, ⟨ν, hν, rfl⟩, rfl⟩
    exact ⟨ν, hν, restrict_restrict N S ν⟩
  · rintro ⟨ν, hν, rfl⟩
    exact ⟨_, ⟨ν, hν, rfl⟩, (restrict_restrict N S ν).symm⟩

theorem mProject_sub {N T : Var → Prop} (hNT : ∀ x, N x → T x) (Ω : MappingSet Var Term) :
    mProject N Ω = mProject N (mProject T Ω) := by
  rw [mProject_mProject]
  exact mProject_congr fun ν _ => restrict_congr fun x _ => ⟨fun h => ⟨h, hNT x h⟩, And.left⟩

/-- Agreement on `T` implies agreement on any `N ⊆ T`. -/
theorem agree_mono {N T : Var → Prop} (hNT : ∀ x, N x → T x) {Ω Ω' : MappingSet Var Term}
    (h : mProject T Ω = mProject T Ω') : mProject N Ω = mProject N Ω' := by
  rw [mProject_sub hNT Ω, h, ← mProject_sub hNT Ω']

theorem mProject_pred_congr {N N' : Var → Prop} (h : ∀ x, N x ↔ N' x) (Ω : MappingSet Var Term) :
    mProject N Ω = mProject N' Ω := by
  have : N = N' := funext fun x => propext (h x)
  rw [this]

/-- If the result mappings of `Ω` only bind variables of `T`, then `π_T(Ω) = Ω`. -/
theorem mProject_eq_self {Ω : MappingSet Var Term} {P T : Var → Prop} (h : DomIn Ω P)
    (hPT : ∀ x, P x → T x) : mProject T Ω = Ω := by
  funext μ
  apply propext
  constructor
  · rintro ⟨ν, hν, rfl⟩
    rw [restrict_eq_self fun x hx => hPT x (h ν hν x hx)]
    exact hν
  · intro hμ
    exact ⟨μ, hμ, (restrict_eq_self fun x hx => hPT x (h μ hμ x hx)).symm⟩

/-! ## Restricting one side of a compatible pair -/

/-- A condition that only depends on the variables in `R`. -/
def Local (P : Mapping Var Term → Prop) (R : Var → Prop) : Prop :=
  ∀ μ ν, (∀ x, R x → μ x = ν x) → (P μ ↔ P ν)

theorem compat_restrict_left_iff {T : Var → Prop} {a b : Mapping Var Term}
    (h : ∀ x, Bound b x → T x) : Compatible (restrict T a) b ↔ Compatible a b := by
  constructor
  · intro hc x u w ha hb
    exact hc x u w (by rw [restrict_apply_pos (h x ⟨w, hb⟩)]; exact ha) hb
  · intro hc x u w ha hb
    exact hc x u w (restrict_some ha).2 hb

theorem compat_restrict_right_iff {T : Var → Prop} {a b : Mapping Var Term}
    (h : ∀ x, Bound a x → T x) : Compatible a (restrict T b) ↔ Compatible a b := by
  constructor
  · intro hc x u w ha hb
    exact hc x u w ha (by rw [restrict_apply_pos (h x ⟨u, ha⟩)]; exact hb)
  · intro hc x u w ha hb
    exact hc x u w ha (restrict_some hb).2

theorem merge_restrict_left_apply {T : Var → Prop} {a b : Mapping Var Term} {x : Var}
    (hx : T x) : merge (restrict T a) b x = merge a b x := by
  show (restrict T a x).or (b x) = (a x).or (b x)
  rw [restrict_apply_pos hx]

theorem merge_restrict_right_apply {T : Var → Prop} {a b : Mapping Var Term} {x : Var}
    (hx : T x) : merge a (restrict T b) x = merge a b x := by
  show (a x).or (restrict T b x) = (a x).or (b x)
  rw [restrict_apply_pos hx]

theorem restrict_merge_restrict_left {N T : Var → Prop} (hNT : ∀ x, N x → T x)
    (a b : Mapping Var Term) : restrict N (merge (restrict T a) b) = restrict N (merge a b) := by
  rw [restrict_merge, restrict_merge, restrict_restrict_of_sub hNT]

theorem restrict_merge_restrict_right {N T : Var → Prop} (hNT : ∀ x, N x → T x)
    (a b : Mapping Var Term) : restrict N (merge a (restrict T b)) = restrict N (merge a b) := by
  rw [restrict_merge, restrict_merge, restrict_restrict_of_sub hNT]

/-! ## Join -/

theorem mJoin_comm (Ω₁ Ω₂ : MappingSet Var Term) : mJoin Ω₁ Ω₂ = mJoin Ω₂ Ω₁ := by
  funext μ
  apply propext
  constructor
  · rintro ⟨a, b, ha, hb, hc, rfl⟩
    exact ⟨b, a, hb, ha, hc.symm, merge_comm_of_compat hc⟩
  · rintro ⟨a, b, ha, hb, hc, rfl⟩
    exact ⟨b, a, hb, ha, hc.symm, merge_comm_of_compat hc⟩

theorem mJoin_push_left {Ω₁ Ω₂ : MappingSet Var Term} {P₂ N T : Var → Prop}
    (h₂ : DomIn Ω₂ P₂) (hNT : ∀ x, N x → T x) (hPT : ∀ x, P₂ x → T x) :
    mProject N (mJoin Ω₁ Ω₂) = mProject N (mJoin (mProject T Ω₁) Ω₂) := by
  funext μ
  apply propext
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, hc, rfl⟩, rfl⟩
    exact ⟨_, ⟨restrict T a, b, ⟨a, ha, rfl⟩, hb,
      (compat_restrict_left_iff fun x hx => hPT x (h₂ b hb x hx)).2 hc, rfl⟩,
      (restrict_merge_restrict_left hNT a b).symm⟩
  · rintro ⟨_, ⟨_, b, ⟨a, ha, rfl⟩, hb, hc, rfl⟩, rfl⟩
    exact ⟨_, ⟨a, b, ha, hb, (compat_restrict_left_iff fun x hx => hPT x (h₂ b hb x hx)).1 hc,
      rfl⟩, restrict_merge_restrict_left hNT a b⟩

theorem mJoin_push_right {Ω₁ Ω₂ : MappingSet Var Term} {P₁ N T : Var → Prop}
    (h₁ : DomIn Ω₁ P₁) (hNT : ∀ x, N x → T x) (hPT : ∀ x, P₁ x → T x) :
    mProject N (mJoin Ω₁ Ω₂) = mProject N (mJoin Ω₁ (mProject T Ω₂)) := by
  rw [mJoin_comm, mJoin_push_left h₁ hNT hPT, mJoin_comm]

/-! ## Left join -/

theorem mLeftJoinP_push_left {P : Mapping Var Term → Prop} {Ω₁ Ω₂ : MappingSet Var Term}
    {R P₂ N T : Var → Prop} (hP : Local P R) (h₂ : DomIn Ω₂ P₂) (hNT : ∀ x, N x → T x)
    (hPT : ∀ x, P₂ x → T x) (hRT : ∀ x, R x → T x) :
    mProject N (mLeftJoinP P Ω₁ Ω₂) = mProject N (mLeftJoinP P (mProject T Ω₁) Ω₂) := by
  have hc : ∀ a b, Ω₂ b → (Compatible (restrict T a) b ↔ Compatible a b) := fun a b hb =>
    compat_restrict_left_iff fun x hx => hPT x (h₂ b hb x hx)
  have hp : ∀ a b, P (merge (restrict T a) b) ↔ P (merge a b) := fun a b =>
    hP _ _ fun x hx => merge_restrict_left_apply (hRT x hx)
  funext μ
  apply propext
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, hab, hpab, rfl⟩ | ⟨ha, hn⟩, rfl⟩
    · exact ⟨_, Or.inl ⟨restrict T a, b, ⟨a, ha, rfl⟩, hb, (hc a b hb).2 hab, (hp a b).2 hpab,
        rfl⟩, (restrict_merge_restrict_left hNT a b).symm⟩
    · exact ⟨restrict T _, Or.inr ⟨⟨_, ha, rfl⟩, fun b hb hab hpab =>
        hn b hb ((hc _ b hb).1 hab) ((hp _ b).1 hpab)⟩, (restrict_restrict_of_sub hNT _).symm⟩
  · rintro ⟨_, ⟨_, b, ⟨a, ha, rfl⟩, hb, hab, hpab, rfl⟩ | ⟨⟨a, ha, rfl⟩, hn⟩, rfl⟩
    · exact ⟨_, Or.inl ⟨a, b, ha, hb, (hc a b hb).1 hab, (hp a b).1 hpab, rfl⟩,
        restrict_merge_restrict_left hNT a b⟩
    · exact ⟨a, Or.inr ⟨ha, fun b hb hab hpab =>
        hn b hb ((hc a b hb).2 hab) ((hp a b).2 hpab)⟩, restrict_restrict_of_sub hNT a⟩

theorem mLeftJoinP_push_right {P : Mapping Var Term → Prop} {Ω₁ Ω₂ : MappingSet Var Term}
    {R P₁ N T : Var → Prop} (hP : Local P R) (h₁ : DomIn Ω₁ P₁) (hNT : ∀ x, N x → T x)
    (hPT : ∀ x, P₁ x → T x) (hRT : ∀ x, R x → T x) :
    mProject N (mLeftJoinP P Ω₁ Ω₂) = mProject N (mLeftJoinP P Ω₁ (mProject T Ω₂)) := by
  have hc : ∀ a b, Ω₁ a → (Compatible a (restrict T b) ↔ Compatible a b) := fun a b ha =>
    compat_restrict_right_iff fun x hx => hPT x (h₁ a ha x hx)
  have hp : ∀ a b, P (merge a (restrict T b)) ↔ P (merge a b) := fun a b =>
    hP _ _ fun x hx => merge_restrict_right_apply (hRT x hx)
  funext μ
  apply propext
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, hab, hpab, rfl⟩ | ⟨ha, hn⟩, rfl⟩
    · exact ⟨_, Or.inl ⟨a, restrict T b, ha, ⟨b, hb, rfl⟩, (hc a b ha).2 hab, (hp a b).2 hpab,
        rfl⟩, (restrict_merge_restrict_right hNT a b).symm⟩
    · exact ⟨_, Or.inr ⟨ha, by
        rintro _ ⟨b, hb, rfl⟩ hab hpab
        exact hn b hb ((hc _ b ha).1 hab) ((hp _ b).1 hpab)⟩, rfl⟩
  · rintro ⟨_, ⟨a, _, ha, ⟨b, hb, rfl⟩, hab, hpab, rfl⟩ | ⟨ha, hn⟩, rfl⟩
    · exact ⟨_, Or.inl ⟨a, b, ha, hb, (hc a b ha).1 hab, (hp a b).1 hpab, rfl⟩,
        restrict_merge_restrict_right hNT a b⟩
    · exact ⟨_, Or.inr ⟨ha, fun b hb hab hpab =>
        hn _ ⟨b, hb, rfl⟩ ((hc _ b ha).2 hab) ((hp _ b).2 hpab)⟩, rfl⟩

/-- **Dropping a useless `OPTIONAL`.** If every variable of `N` that `Ω₂` may bind is bound
by every mapping of `Ω₁`, the optional part does not change the projection on `N`. -/
theorem mLeftJoinP_drop {P : Mapping Var Term → Prop} {Ω₁ Ω₂ : MappingSet Var Term}
    {P₂ C₁ N : Var → Prop} (h₂ : DomIn Ω₂ P₂) (h₁ : CertIn Ω₁ C₁)
    (hd : ∀ x, N x → P₂ x → C₁ x) :
    mProject N (mLeftJoinP P Ω₁ Ω₂) = mProject N Ω₁ := by
  have key : ∀ a b, Ω₁ a → Ω₂ b → restrict N (merge a b) = restrict N a := by
    intro a b ha hb
    funext x
    by_cases hN : N x
    · rw [restrict_apply_pos hN, restrict_apply_pos hN]
      by_cases hx : Bound a x
      · exact merge_eq_left_of_bound hx
      · have hb' : ¬ Bound b x := fun hbx => hx (h₁ a ha x (hd x hN (h₂ b hb x hbx)))
        exact merge_none_right (not_bound_iff.1 hb')
    · rw [restrict_apply_neg hN, restrict_apply_neg hN]
  funext μ
  apply propext
  constructor
  · rintro ⟨_, ⟨a, b, ha, hb, -, -, rfl⟩ | ⟨ha, -⟩, rfl⟩
    · exact ⟨a, ha, key a b ha hb⟩
    · exact ⟨_, ha, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    by_cases h : ∃ b, Ω₂ b ∧ Compatible a b ∧ P (merge a b)
    · obtain ⟨b, hb, hab, hp⟩ := h
      exact ⟨_, Or.inl ⟨a, b, ha, hb, hab, hp, rfl⟩, (key a b ha hb).symm⟩
    · exact ⟨a, Or.inr ⟨ha, fun b hb hab hp => h ⟨b, hb, hab, hp⟩⟩, rfl⟩

/-! ## Minus -/

theorem mMinus_push_left {Ω₁ Ω₂ : MappingSet Var Term} {P₂ N T : Var → Prop}
    (h₂ : DomIn Ω₂ P₂) (hNT : ∀ x, N x → T x) (hPT : ∀ x, P₂ x → T x) :
    mProject N (mMinus Ω₁ Ω₂) = mProject N (mMinus (mProject T Ω₁) Ω₂) := by
  have hc : ∀ a b, Ω₂ b → (Compatible (restrict T a) b ↔ Compatible a b) := fun a b hb =>
    compat_restrict_left_iff fun x hx => hPT x (h₂ b hb x hx)
  have hs : ∀ (a b : Mapping Var Term), Ω₂ b → ((∃ x, Bound (restrict T a) x ∧ Bound b x) ↔
      ∃ x, Bound a x ∧ Bound b x) := by
    intro a b hb
    constructor
    · rintro ⟨x, hx, hbx⟩
      exact ⟨x, (bound_restrict.1 hx).2, hbx⟩
    · rintro ⟨x, hx, hbx⟩
      exact ⟨x, bound_restrict.2 ⟨hPT x (h₂ b hb x hbx), hx⟩, hbx⟩
  funext μ
  apply propext
  constructor
  · rintro ⟨a, ⟨ha, hn⟩, rfl⟩
    exact ⟨restrict T a, ⟨⟨a, ha, rfl⟩, fun b hb hab =>
      (hs a b hb).2 (hn b hb ((hc a b hb).1 hab))⟩, (restrict_restrict_of_sub hNT a).symm⟩
  · rintro ⟨_, ⟨⟨a, ha, rfl⟩, hn⟩, rfl⟩
    exact ⟨a, ⟨ha, fun b hb hab => (hs a b hb).1 (hn b hb ((hc a b hb).2 hab))⟩,
      restrict_restrict_of_sub hNT a⟩

theorem mMinus_push_right {Ω₁ Ω₂ : MappingSet Var Term} {P₁ T : Var → Prop}
    (h₁ : DomIn Ω₁ P₁) (hPT : ∀ x, P₁ x → T x) :
    mMinus Ω₁ Ω₂ = mMinus Ω₁ (mProject T Ω₂) := by
  have hc : ∀ a b, Ω₁ a → (Compatible a (restrict T b) ↔ Compatible a b) := fun a b ha =>
    compat_restrict_right_iff fun x hx => hPT x (h₁ a ha x hx)
  have hs : ∀ (a b : Mapping Var Term), Ω₁ a → ((∃ x, Bound a x ∧ Bound (restrict T b) x) ↔
      ∃ x, Bound a x ∧ Bound b x) := by
    intro a b ha
    constructor
    · rintro ⟨x, hx, hbx⟩
      exact ⟨x, hx, (bound_restrict.1 hbx).2⟩
    · rintro ⟨x, hx, hbx⟩
      exact ⟨x, hx, bound_restrict.2 ⟨hPT x (h₁ a ha x hx), hbx⟩⟩
  funext a
  apply propext
  constructor
  · rintro ⟨ha, hn⟩
    refine ⟨ha, ?_⟩
    rintro _ ⟨b, hb, rfl⟩ hab
    exact (hs a b ha).2 (hn b hb ((hc a b ha).1 hab))
  · rintro ⟨ha, hn⟩
    exact ⟨ha, fun b hb hab => (hs a b ha).1 (hn _ ⟨b, hb, rfl⟩ ((hc a b ha).2 hab))⟩

/-! ## Filter and extend -/

theorem mFilter_push {P : Mapping Var Term → Prop} {Ω : MappingSet Var Term} {R N T : Var → Prop}
    (hP : Local P R) (hNT : ∀ x, N x → T x) (hRT : ∀ x, R x → T x) :
    mProject N (mFilter P Ω) = mProject N (mFilter P (mProject T Ω)) := by
  have hp : ∀ a, P (restrict T a) ↔ P a := fun a =>
    hP _ _ fun x hx => restrict_apply_pos (hRT x hx)
  funext μ
  apply propext
  constructor
  · rintro ⟨a, ⟨ha, hpa⟩, rfl⟩
    exact ⟨restrict T a, ⟨⟨a, ha, rfl⟩, (hp a).2 hpa⟩, (restrict_restrict_of_sub hNT a).symm⟩
  · rintro ⟨_, ⟨⟨a, ha, rfl⟩, hpa⟩, rfl⟩
    exact ⟨a, ⟨ha, (hp a).1 hpa⟩, restrict_restrict_of_sub hNT a⟩

theorem restrict_extendMap_restrict [DecidableEq Var] {N T : Var → Prop} (hNT : ∀ x, N x → T x)
    {v : Var} (hv : T v) (o : Option Term) (a : Mapping Var Term) :
    restrict N (extendMap v o (restrict T a)) = restrict N (extendMap v o a) := by
  funext x
  by_cases hN : N x
  · rw [restrict_apply_pos hN, restrict_apply_pos hN]
    by_cases hx : x = v
    · simp only [extendMap, hx, ite_true]
      rw [restrict_apply_pos hv]
    · simp only [extendMap, hx, ite_false]
      rw [restrict_apply_pos (hNT x hN)]
  · rw [restrict_apply_neg hN, restrict_apply_neg hN]

theorem mExtend_push [DecidableEq Var] {f : Mapping Var Term → Option Term}
    {Ω : MappingSet Var Term} {v : Var} {R N T : Var → Prop}
    (hf : ∀ μ ν, (∀ x, R x → μ x = ν x) → f μ = f ν) (hNT : ∀ x, N x → T x)
    (hRT : ∀ x, R x → T x) (hv : T v) :
    mProject N (mExtend v f Ω) = mProject N (mExtend v f (mProject T Ω)) := by
  have he : ∀ a, f (restrict T a) = f a := fun a =>
    hf _ _ fun x hx => restrict_apply_pos (hRT x hx)
  funext μ
  apply propext
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    refine ⟨_, ⟨restrict T a, ⟨a, ha, rfl⟩, rfl⟩, ?_⟩
    rw [he, restrict_extendMap_restrict hNT hv]
  · rintro ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
    refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
    rw [he, restrict_extendMap_restrict hNT hv]

/-- **Dropping an unused `BIND`.** -/
theorem mExtend_elim [DecidableEq Var] {f : Mapping Var Term → Option Term}
    {Ω : MappingSet Var Term} {v : Var} {N : Var → Prop} (hv : ¬ N v) :
    mProject N (mExtend v f Ω) = mProject N Ω := by
  have key : ∀ (a : Mapping Var Term) o, restrict N (extendMap v o a) = restrict N a := by
    intro a o
    funext x
    by_cases hN : N x
    · have hx : x ≠ v := fun h => hv (h ▸ hN)
      rw [restrict_apply_pos hN, restrict_apply_pos hN]
      simp [extendMap, hx]
    · rw [restrict_apply_neg hN, restrict_apply_neg hN]
  funext μ
  apply propext
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    exact ⟨a, ha, key a _⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨_, ⟨a, ha, rfl⟩, (key a _).symm⟩

/-! ## Projection -/

/-- **Flattening a subquery.** `π_S` can be removed under `π_N` if every variable of `N` that
`Ω` may bind is in `S`. -/
theorem mProject_elim {Ω : MappingSet Var Term} {P S N : Var → Prop} (h : DomIn Ω P)
    (hd : ∀ x, N x → P x → S x) : mProject N (mProject S Ω) = mProject N Ω := by
  rw [mProject_mProject]
  exact mProject_congr fun ν hν => restrict_congr fun x hx =>
    ⟨And.left, fun hN => ⟨hN, hd x hN (h ν hν x hx)⟩⟩

end Opt

/-! ## The elimination rules as rules of the algebra `Alg` -/

namespace Figure2

open Alg Opt

variable {Var Term : Type}

/-- (OptElim) `π_S(A₁ ⟕ A₂) ≡ π_S(A₁)` if `S ∩ pVars(A₂) ⊆ cVars(A₁)`. -/
theorem OptElim (A₁ A₂ : Alg Var Term) (S : Var → Prop)
    (h : ∀ x, S x → A₂.pVars x → A₁.cVars x) :
    proj S (leftJoin A₁ A₂) ≡ proj S A₁ := fun D => by
  simp only [Alg.eval]
  rw [← mLeftJoinP_true]
  exact mLeftJoinP_drop (eval_pVars D A₂) (eval_cVars_bound D A₁) h

/-- (PElim) `π_N(π_S(A)) ≡ π_N(A)` if `N ∩ pVars(A) ⊆ S`. With `N := S` and the
inner projection taken as the identity, it gives (PBaseI). -/
theorem PElim (A : Alg Var Term) (N S : Var → Prop) (h : ∀ x, N x → A.pVars x → S x) :
    proj N (proj S A) ≡ proj N A := fun D =>
  mProject_elim (eval_pVars D A) h

end Figure2

end SparqlAlgebra
