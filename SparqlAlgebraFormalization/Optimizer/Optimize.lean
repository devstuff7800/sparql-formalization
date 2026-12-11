import SparqlAlgebraFormalization.Optimizer.ProjLemmas

/-!
# The optimizer (reference implementation)

`opt bag N p` rewrites the pattern `p`, knowing that only the variables of `N` of its result
mappings are used. It returns a pattern `p'` with

  `π_N(⟦p'⟧) = π_N(⟦p⟧)`                                     (`opt_correct`)

for every document and every interpretation of the expressions and black boxes of `p`.
`N` grows as the optimizer descends into `p`: for example, the left operand of a join has
to keep the variables that the right operand can bind, because the join compares them.

The rewrites are the two optimizations of `query-util.ts`
(<https://github.com/LUMII-Syslab/multicardinal-table/blob/master/src/query-util.ts>), in a
sound and more general form:

* **dropping useless `OPTIONAL`s** (`dropUselessOptionals`). `A OPTIONAL { B }` becomes `A`
  when every variable of `N` that `B` can bind is certainly bound by `A`
  (`mLeftJoinP_drop`). Optionals are tried from the outermost one inwards. A kept
  optional adds its variables to `N`, so an optional that a kept optional depends on is
  kept as well. This plays the role of the reachability graph of `query-util.ts`.
* **flattening subqueries** (`flattenUselessSubqueries`). A projection `π_S(A)` (a
  subquery `{ SELECT S { A } }`) is removed when every variable of `N` that `A` can bind is
  in `S` (`mProject_elim`). This covers both cases of `query-util.ts`: a subquery that
  projects every variable of its pattern, and a single subquery whose parent only uses
  variables it projects. Because `N` contains the variables used by the siblings, it also
  covers the case left as a TODO there: a subquery none of whose hidden variables is
  used by a sibling. A nested `DISTINCT` is removed.
* **dropping unused `BIND`s**: `Extend(A, v, e)` becomes `A` when `v ∉ N`
  (`mExtend_elim`).

## Set and bag semantics

All results here are about set semantics, i.e. about `SELECT DISTINCT` queries. Dropping an
`OPTIONAL` and removing a `DISTINCT` change the multiplicities of results, so they are not
correct for queries that are evaluated with SPARQL's bag semantics. The flag `bag`
switches them off: with `bag = true`, `opt` only removes projections and `BIND`s (each
result mapping is mapped to a single result mapping, so multiplicities are preserved), and
the pattern under a `DISTINCT` is optimized with `bag = false` but so that its result
set is unchanged (`optFull`). The theorems below hold for both values of `bag`; that
`bag = true` also preserves multiplicities is not formalized.

The Rust crate `sparql-opt-core` implements exactly these functions; its Aeneas translation
is proved equal to them in `verification/`.
-/

namespace SparqlAlgebra

namespace Opt

open Figure2 (mProject_union)

variable {Var Term : Type} [DecidableEq Var]

/-! ## Executable helpers -/

/-- `∀ x ∈ L, x ∈ N → x ∈ C`. -/
def covered (L N C : List Var) : Bool :=
  L.all fun x => !(decide (x ∈ N)) || decide (x ∈ C)

/-- `L ⊆ T`. -/
def subset (L T : List Var) : Bool :=
  L.all fun x => decide (x ∈ T)

theorem covered_iff {L N C : List Var} :
    covered L N C = true ↔ ∀ x ∈ L, x ∈ N → x ∈ C := by
  simp only [covered, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq]
  exact forall_congr' fun x => imp_congr_right fun _ =>
    ⟨fun h hn => h.resolve_left (not_not_intro hn),
      fun h => (Decidable.em (x ∈ N)).elim (fun hn => Or.inr (h hn)) Or.inl⟩

theorem subset_iff {L T : List Var} : subset L T = true ↔ ∀ x ∈ L, x ∈ T := by
  simp [subset]

/-- `π_T(p)`, unless `p` can only bind variables of `T` anyway. -/
def restrictTo (T : List Var) (p : Pat Var Term) : Pat Var Term :=
  if subset p.pv T then p else .proj T p

/-! ## The optimizer -/

/-- The optimizer. `N` is the list of variables of the result that are used; `bag`
switches off the rewrites that are only correct under set semantics. -/
def opt (bag : Bool) (N : List Var) : Pat Var Term → Pat Var Term
  | .tp t => .tp t
  | .join A B =>
    let A' := opt bag (N ++ B.pv) A
    .join A' (opt bag (N ++ A'.pv) B)
  | .union A B => .union (opt bag N A) (opt bag N B)
  | .leftJoin A B e =>
    if !bag && covered B.pv N A.cv then
      opt bag N A
    else
      let A' := opt bag (N ++ B.pv ++ readsOf e) A
      .leftJoin A' (opt bag (N ++ A'.pv ++ readsOf e) B) e
  | .minus A B =>
    let A' := opt bag (N ++ B.pv) A
    .minus A' (opt bag A'.pv B)
  | .filter e A => .filter e (opt bag (N ++ e.reads) A)
  | .extend v e A =>
    if v ∈ N then .extend v e (opt bag (v :: (N ++ e.reads)) A) else opt bag N A
  | .proj S A =>
    let A' := opt bag (inter N S) A
    if covered A'.pv N S then A' else .proj S A'
  | .distinct A =>
    if bag then .distinct (restrictTo A.pv (opt false A.pv A)) else opt bag N A
  | .leaf i pv cv => .leaf i pv cv

/-- Optimize a pattern whose whole result is used. -/
def optFull (bag : Bool) (p : Pat Var Term) : Pat Var Term :=
  restrictTo p.pv (opt bag p.pv p)

/-- Optimize `SELECT S WHERE { p }`, i.e. `π_S(p)`. -/
def optSelect (bag : Bool) (S : List Var) (p : Pat Var Term) : Pat Var Term :=
  .proj S (opt bag S p)

/-! ## Correctness -/

section Correctness

variable (I : Interp Var Term) (D : Document Term)

omit [DecidableEq Var] in
theorem local_condOf {e : Option (Expr Var)} (h : ∀ e' ∈ e, I.ExprOK e') :
    Local (condOf I e) (· ∈ readsOf e) := by
  cases e with
  | none => exact fun _ _ _ => Iff.rfl
  | some e => exact fun μ ν hμν => (h e rfl μ ν hμν).1

theorem restrictTo_WF {T : List Var} {p : Pat Var Term} (h : p.WF I) : (restrictTo T p).WF I := by
  unfold restrictTo
  split <;> exact h

theorem restrictTo_eval {T : List Var} {p : Pat Var Term} (h : p.WF I) :
    (restrictTo T p).eval I D = mProject (· ∈ T) (p.eval I D) := by
  unfold restrictTo
  split
  · next hs => exact (mProject_eq_self (p.eval_pv I D h) (subset_iff.1 hs)).symm
  · rfl

/-- **Correctness of the optimizer.** If `I` respects `p`, then it respects `opt bag N p`, and
`π_N(⟦opt bag N p⟧) = π_N(⟦p⟧)`. -/
theorem opt_correct : ∀ (p : Pat Var Term) (bag : Bool) (N : List Var), p.WF I →
    (opt bag N p).WF I ∧
      mProject (· ∈ N) ((opt bag N p).eval I D) = mProject (· ∈ N) (p.eval I D) := by
  intro p
  induction p with
  | tp t => exact fun _ _ w => ⟨w, rfl⟩
  | leaf i pv cv => exact fun _ _ w => ⟨w, rfl⟩
  | join A B ihA ihB =>
    intro bag N ⟨wA, wB⟩
    obtain ⟨wA', hA⟩ := ihA bag (N ++ B.pv) wA
    obtain ⟨wB', hB⟩ := ihB bag (N ++ (opt bag (N ++ B.pv) A).pv) wB
    refine ⟨⟨wA', wB'⟩, ?_⟩
    simp only [opt, Pat.eval]
    rw [mJoin_push_right (Pat.eval_pv I D _ wA') (fun x hx => List.mem_append_left _ hx)
        (fun x hx => List.mem_append_right _ hx), hB,
      ← mJoin_push_right (Pat.eval_pv I D _ wA') (fun x hx => List.mem_append_left _ hx)
        (fun x hx => List.mem_append_right _ hx),
      mJoin_push_left (Pat.eval_pv I D _ wB) (fun x hx => List.mem_append_left _ hx)
        (fun x hx => List.mem_append_right _ hx), hA,
      ← mJoin_push_left (Pat.eval_pv I D _ wB) (fun x hx => List.mem_append_left _ hx)
        (fun x hx => List.mem_append_right _ hx)]
  | union A B ihA ihB =>
    intro bag N ⟨wA, wB⟩
    obtain ⟨wA', hA⟩ := ihA bag N wA
    obtain ⟨wB', hB⟩ := ihB bag N wB
    refine ⟨⟨wA', wB'⟩, ?_⟩
    simp only [opt, Pat.eval]
    rw [mProject_union, mProject_union, hA, hB]
  | leftJoin A B e ihA ihB =>
    intro bag N ⟨wA, wB, we⟩
    have hP := local_condOf I we
    simp only [opt]
    split
    · next hc =>
      obtain ⟨wA', hA⟩ := ihA bag N wA
      refine ⟨wA', ?_⟩
      have hc' := covered_iff.1 (Bool.and_eq_true_iff.1 hc).2
      rw [hA]
      exact (mLeftJoinP_drop (Pat.eval_pv I D _ wB) (Pat.eval_cv I D _ wA)
        fun x hN hB => hc' x hB hN).symm
    · obtain ⟨wA', hA⟩ := ihA bag (N ++ B.pv ++ readsOf e) wA
      obtain ⟨wB', hB⟩ := ihB bag (N ++ (opt bag (N ++ B.pv ++ readsOf e) A).pv ++ readsOf e) wB
      refine ⟨⟨wA', wB', we⟩, ?_⟩
      simp only [Pat.eval]
      have h1 : ∀ x, x ∈ N → x ∈ N ++ B.pv ++ readsOf e := fun x hx =>
        List.mem_append_left _ (List.mem_append_left _ hx)
      have h2 : ∀ x, x ∈ B.pv → x ∈ N ++ B.pv ++ readsOf e := fun x hx =>
        List.mem_append_left _ (List.mem_append_right _ hx)
      have h3 : ∀ x, x ∈ readsOf e → x ∈ N ++ B.pv ++ readsOf e := fun x hx =>
        List.mem_append_right _ hx
      have h1' : ∀ x, x ∈ N → x ∈ N ++ (opt bag (N ++ B.pv ++ readsOf e) A).pv ++ readsOf e :=
        fun x hx => List.mem_append_left _ (List.mem_append_left _ hx)
      have h2' : ∀ x, x ∈ (opt bag (N ++ B.pv ++ readsOf e) A).pv →
          x ∈ N ++ (opt bag (N ++ B.pv ++ readsOf e) A).pv ++ readsOf e :=
        fun x hx => List.mem_append_left _ (List.mem_append_right _ hx)
      have h3' : ∀ x, x ∈ readsOf e →
          x ∈ N ++ (opt bag (N ++ B.pv ++ readsOf e) A).pv ++ readsOf e :=
        fun x hx => List.mem_append_right _ hx
      rw [mLeftJoinP_push_right hP (Pat.eval_pv I D _ wA') h1' h2' h3', hB,
        ← mLeftJoinP_push_right hP (Pat.eval_pv I D _ wA') h1' h2' h3',
        mLeftJoinP_push_left hP (Pat.eval_pv I D _ wB) h1 h2 h3, hA,
        ← mLeftJoinP_push_left hP (Pat.eval_pv I D _ wB) h1 h2 h3]
  | minus A B ihA ihB =>
    intro bag N ⟨wA, wB⟩
    obtain ⟨wA', hA⟩ := ihA bag (N ++ B.pv) wA
    obtain ⟨wB', hB⟩ := ihB bag (opt bag (N ++ B.pv) A).pv wB
    refine ⟨⟨wA', wB'⟩, ?_⟩
    simp only [opt, Pat.eval]
    rw [mMinus_push_right (Pat.eval_pv I D _ wA') (fun _ hx => hx), hB,
      ← mMinus_push_right (Pat.eval_pv I D _ wA') (fun _ hx => hx),
      mMinus_push_left (Pat.eval_pv I D _ wB) (fun x hx => List.mem_append_left _ hx)
        (fun x hx => List.mem_append_right _ hx), hA,
      ← mMinus_push_left (Pat.eval_pv I D _ wB) (fun x hx => List.mem_append_left _ hx)
        (fun x hx => List.mem_append_right _ hx)]
  | filter e A ihA =>
    intro bag N ⟨we, wA⟩
    obtain ⟨wA', hA⟩ := ihA bag (N ++ e.reads) wA
    refine ⟨⟨we, wA'⟩, ?_⟩
    have hP : Local (I.test e.id) (· ∈ e.reads) := fun μ ν h => (we μ ν h).1
    simp only [opt, Pat.eval]
    rw [mFilter_push hP (fun x hx => List.mem_append_left _ hx)
        (fun x hx => List.mem_append_right _ hx), hA,
      ← mFilter_push hP (fun x hx => List.mem_append_left _ hx)
        (fun x hx => List.mem_append_right _ hx)]
  | extend v e A ihA =>
    intro bag N ⟨we, wA⟩
    have hf : ∀ μ ν, (∀ x, x ∈ e.reads → μ x = ν x) → I.value e.id μ = I.value e.id ν :=
      fun μ ν h => (we μ ν h).2
    simp only [opt]
    split
    · next hv =>
      obtain ⟨wA', hA⟩ := ihA bag (v :: (N ++ e.reads)) wA
      refine ⟨⟨we, wA'⟩, ?_⟩
      have h1 : ∀ x, x ∈ N → x ∈ v :: (N ++ e.reads) := fun x hx =>
        List.mem_cons_of_mem _ (List.mem_append_left _ hx)
      have h2 : ∀ x, x ∈ e.reads → x ∈ v :: (N ++ e.reads) := fun x hx =>
        List.mem_cons_of_mem _ (List.mem_append_right _ hx)
      simp only [Pat.eval]
      rw [mExtend_push hf h1 h2 List.mem_cons_self, hA,
        ← mExtend_push hf h1 h2 List.mem_cons_self]
    · next hv =>
      obtain ⟨wA', hA⟩ := ihA bag N wA
      refine ⟨wA', ?_⟩
      simp only [Pat.eval]
      rw [hA, mExtend_elim hv]
  | proj S A ihA =>
    intro bag N wA
    obtain ⟨wA', hA⟩ := ihA bag (inter N S) wA
    have hNS : ∀ x, x ∈ inter N S ↔ x ∈ N ∧ x ∈ S := fun _ => mem_inter
    -- `π_N(π_S(Ω)) = π_{N ∩ S}(Ω)`, for the optimized and the original operand.
    have key : mProject (· ∈ N) (mProject (· ∈ S) ((opt bag (inter N S) A).eval I D)) =
        mProject (· ∈ N) (mProject (· ∈ S) (A.eval I D)) := by
      rw [mProject_mProject, mProject_mProject, ← mProject_pred_congr hNS,
        ← mProject_pred_congr hNS, hA]
    simp only [opt]
    split
    · next hc =>
      refine ⟨wA', ?_⟩
      simp only [Pat.eval]
      rw [← key, mProject_elim (Pat.eval_pv I D _ wA') fun x hN hx => covered_iff.1 hc x hx hN]
    · exact ⟨wA', key⟩
  | distinct A ihA =>
    intro bag N wA
    simp only [opt]
    split
    · obtain ⟨wA', hA⟩ := ihA false A.pv wA
      refine ⟨restrictTo_WF I wA', ?_⟩
      simp only [Pat.eval]
      rw [restrictTo_eval I D wA', hA, mProject_eq_self (Pat.eval_pv I D A wA) fun _ hx => hx]
    · exact ihA bag N wA

theorem optFull_correct (bag : Bool) {p : Pat Var Term} (h : p.WF I) :
    (optFull bag p).WF I ∧ (optFull bag p).eval I D = p.eval I D := by
  obtain ⟨w, hp⟩ := opt_correct I D p bag p.pv h
  refine ⟨restrictTo_WF I w, ?_⟩
  rw [optFull, restrictTo_eval I D w, hp, mProject_eq_self (Pat.eval_pv I D _ h) fun _ hx => hx]

theorem optSelect_correct (bag : Bool) (S : List Var) {p : Pat Var Term} (h : p.WF I) :
    (optSelect bag S p).WF I ∧ (optSelect bag S p).eval I D = (Pat.proj S p).eval I D :=
  opt_correct I D p bag S h

end Correctness

end Opt

end SparqlAlgebra
