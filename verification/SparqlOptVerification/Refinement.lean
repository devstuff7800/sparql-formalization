import SparqlOptCore.Funs
import SparqlAlgebraFormalization.Optimizer.Optimize

open Aeneas Aeneas.Std Result

namespace sparql_opt_core

/-! ## Abstraction functions -/

def VarList.toList : VarList → List U32
  | .Nil => []
  | .Cons x tl => x :: tl.toList

def VarList.ofList : List U32 → VarList
  | [] => .Nil
  | x :: tl => .Cons x (VarList.ofList tl)

@[simp] theorem VarList.toList_ofList (l : List U32) : (VarList.ofList l).toList = l := by
  induction l <;> simp [VarList.ofList, VarList.toList, *]

@[simp] theorem VarList.ofList_toList (l : VarList) : VarList.ofList l.toList = l := by
  induction l <;> simp [VarList.ofList, VarList.toList, *]

open SparqlAlgebra in
def PTerm.toRef : PTerm → U32 ⊕ U32
  | .Var x => .inl x
  | .Const c => .inr c

open SparqlAlgebra in
def Triple.toRef (t : Triple) : TriplePattern U32 U32 := ⟨t.s.toRef, t.p.toRef, t.o.toRef⟩

def Expr.toRef (e : Expr) : SparqlAlgebra.Opt.Expr U32 := ⟨e.id.val, e.reads.toList⟩

def Pat.toRef : Pat → SparqlAlgebra.Opt.Pat U32 U32
  | .Triple t => .tp t.toRef
  | .Join a b => .join a.toRef b.toRef
  | .Union a b => .union a.toRef b.toRef
  | .LeftJoin a b e => .leftJoin a.toRef b.toRef (e.map Expr.toRef)
  | .Minus a b => .minus a.toRef b.toRef
  | .Filter e a => .filter e.toRef a.toRef
  | .Extend v e a => .extend v e.toRef a.toRef
  | .Project s a => .proj s.toList a.toRef
  | .Distinct a => .distinct a.toRef
  | .Leaf i p c => .leaf i.val p.toList c.toList

/-! ## The helpers compute their reference counterparts -/

theorem contains_eq (l : VarList) (x : U32) : contains l x = ok (decide (x ∈ l.toList)) := by
  induction l with
  | Nil => rw [contains]; simp [VarList.toList]
  | Cons y tl ih =>
    rw [contains]
    by_cases h : y = x
    · subst h; simp [VarList.toList]
    · simp [VarList.toList, h, ih, Ne.symm h]

theorem copy_eq (l : VarList) : copy l = ok l := by
  induction l with
  | Nil => rw [copy]
  | Cons y tl ih => rw [copy]; simp [ih]

theorem append_eq (a b : VarList) : append a b = ok (.ofList (a.toList ++ b.toList)) := by
  induction a with
  | Nil => rw [append]; simp [copy_eq, VarList.toList]
  | Cons y tl ih => rw [append]; simp [ih, VarList.toList, VarList.ofList]

theorem inter_eq (a s : VarList) :
    inter a s = ok (.ofList (SparqlAlgebra.Opt.inter a.toList s.toList)) := by
  induction a with
  | Nil => rw [inter]; simp [VarList.toList, SparqlAlgebra.Opt.inter, VarList.ofList]
  | Cons y tl ih =>
    rw [inter]
    simp only [ih, contains_eq, VarList.toList, SparqlAlgebra.Opt.inter, List.filter_cons]
    split <;> simp_all [VarList.ofList]

theorem covered_eq (l n c : VarList) :
    covered l n c = ok (SparqlAlgebra.Opt.covered l.toList n.toList c.toList) := by
  induction l with
  | Nil => rw [covered]; simp [VarList.toList, SparqlAlgebra.Opt.covered]
  | Cons y tl ih =>
    rw [covered]
    simp only [ih, contains_eq, VarList.toList, SparqlAlgebra.Opt.covered, List.all_cons]
    by_cases h1 : y ∈ n.toList <;> by_cases h2 : y ∈ c.toList <;> simp [h1, h2]

theorem subset_eq (l t : VarList) :
    subset l t = ok (SparqlAlgebra.Opt.subset l.toList t.toList) := by
  induction l with
  | Nil => rw [subset]; simp [VarList.toList, SparqlAlgebra.Opt.subset]
  | Cons y tl ih =>
    rw [subset]
    simp only [ih, contains_eq, VarList.toList, SparqlAlgebra.Opt.subset, List.all_cons]
    by_cases h1 : y ∈ t.toList <;> simp [h1]

theorem pos_vars_eq (t : PTerm) (rest : VarList) :
    pos_vars t rest = ok (.ofList (SparqlAlgebra.Opt.posVars t.toRef ++ rest.toList)) := by
  cases t <;> simp [pos_vars, PTerm.toRef, SparqlAlgebra.Opt.posVars, VarList.ofList]

theorem triple_vars_eq (t : Triple) : triple_vars t = ok (.ofList t.toRef.varList) := by
  simp [triple_vars, pos_vars_eq, VarList.toList, Triple.toRef,
    SparqlAlgebra.TriplePattern.varList]

theorem reads_of_eq (e : Option Expr) :
    reads_of e = ok (.ofList (SparqlAlgebra.Opt.readsOf (e.map Expr.toRef))) := by
  cases e <;> simp [reads_of, copy_eq, SparqlAlgebra.Opt.readsOf, Expr.toRef, VarList.ofList]

theorem pv_eq (p : Pat) : pv p = ok (.ofList p.toRef.pv) := by
  induction p with
  | Triple t => rw [pv]; simp [triple_vars_eq, Pat.toRef, SparqlAlgebra.Opt.Pat.pv]
  | Leaf i a c => rw [pv]; simp [copy_eq, Pat.toRef, SparqlAlgebra.Opt.Pat.pv]
  | _ => rw [pv]; simp [*, append_eq, inter_eq, Pat.toRef, SparqlAlgebra.Opt.Pat.pv, VarList.ofList]

theorem cv_eq (p : Pat) : cv p = ok (.ofList p.toRef.cv) := by
  induction p with
  | Triple t => rw [cv]; simp [triple_vars_eq, Pat.toRef, SparqlAlgebra.Opt.Pat.cv]
  | Leaf i a c => rw [cv]; simp [copy_eq, Pat.toRef, SparqlAlgebra.Opt.Pat.cv]
  | _ => rw [cv]; simp [*, append_eq, inter_eq, Pat.toRef, SparqlAlgebra.Opt.Pat.cv]

theorem restrict_to_eq (t : VarList) (p : Pat) :
    ∃ q, restrict_to t p = ok q ∧ q.toRef = SparqlAlgebra.Opt.restrictTo t.toList p.toRef := by
  simp only [restrict_to, pv_eq, subset_eq, SparqlAlgebra.Opt.restrictTo]
  split <;> simp_all [Pat.toRef]

/-! ## The optimizer computes the reference optimizer -/

/-- Run the Rust side, using the specifications of the helpers and the given equations for
the recursive calls, then compare with the reference side using the given refinements. -/
local macro "run" "[" rs:Lean.Parser.Tactic.simpLemma,* "]" "[" refs:Lean.Parser.Tactic.simpLemma,* "]" :
    tactic => `(tactic| (
  try simp only [VarList.toList_ofList, VarList.toList] at *
  simp only [pv_eq, cv_eq, append_eq, inter_eq, covered_eq, contains_eq, reads_of_eq, bind_tc_ok, bind_ok, bind_tc_eq,
    VarList.toList_ofList, VarList.toList, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte,
    $rs,*]
  exact ⟨_, rfl, by simp [Pat.toRef, SparqlAlgebra.Opt.opt, $refs,*]⟩))

theorem opt_eq (p : Pat) (bag : Bool) (n : VarList) :
    ∃ q, opt bag n p = ok q ∧ q.toRef = SparqlAlgebra.Opt.opt bag n.toList p.toRef := by
  induction p generalizing bag n with
  | Triple t => rw [opt]; simp [Pat.toRef, SparqlAlgebra.Opt.opt]
  | Leaf i a c => rw [opt]; simp [Pat.toRef, SparqlAlgebra.Opt.opt]
  | Join a b iha ihb =>
    rw [opt]
    obtain ⟨a', ha, ra⟩ := iha bag (.ofList (n.toList ++ b.toRef.pv))
    obtain ⟨b', hb, rb⟩ := ihb bag (.ofList (n.toList ++ a'.toRef.pv))
    run [ha, hb] [ra, rb]
  | Union a b iha ihb =>
    rw [opt]
    obtain ⟨a', ha, ra⟩ := iha bag n
    obtain ⟨b', hb, rb⟩ := ihb bag n
    run [ha, hb] [ra, rb]
  | LeftJoin a b e iha ihb =>
    rw [opt]
    obtain ⟨a₀, ha₀, ra₀⟩ := iha bag n
    obtain ⟨a', ha, ra⟩ := iha bag
      (.ofList (n.toList ++ b.toRef.pv ++ SparqlAlgebra.Opt.readsOf (e.map Expr.toRef)))
    obtain ⟨b', hb, rb⟩ := ihb bag
      (.ofList (n.toList ++ a'.toRef.pv ++ SparqlAlgebra.Opt.readsOf (e.map Expr.toRef)))
    cases bag
    · by_cases hc : SparqlAlgebra.Opt.covered b.toRef.pv n.toList a.toRef.cv
      · run [hc, ha₀] [hc, ra₀]
      · run [hc, ha, hb] [hc, ra, rb]
    · run [ha, hb] [ra, rb]
  | Minus a b iha ihb =>
    rw [opt]
    obtain ⟨a', ha, ra⟩ := iha bag (.ofList (n.toList ++ b.toRef.pv))
    obtain ⟨b', hb, rb⟩ := ihb bag (.ofList a'.toRef.pv)
    run [ha, hb] [ra, rb]
  | Filter e a iha =>
    rw [opt]
    obtain ⟨a', ha, ra⟩ := iha bag (.ofList (n.toList ++ e.reads.toList))
    run [ha] [ra, Expr.toRef]
  | Extend v e a iha =>
    rw [opt]
    obtain ⟨a₀, ha₀, ra₀⟩ := iha bag n
    obtain ⟨a', ha, ra⟩ := iha bag (.Cons v (.ofList (n.toList ++ e.reads.toList)))
    by_cases hv : v ∈ n.toList
    · run [hv, ha] [hv, ra, Expr.toRef]
    · run [hv, ha₀] [hv, ra₀]
  | Project s a iha =>
    rw [opt]
    obtain ⟨a', ha, ra⟩ := iha bag (.ofList (SparqlAlgebra.Opt.inter n.toList s.toList))
    by_cases hc : SparqlAlgebra.Opt.covered
      (SparqlAlgebra.Opt.opt bag (SparqlAlgebra.Opt.inter n.toList s.toList) a.toRef).pv
      n.toList s.toList
    · run [ha, ra, hc] [hc, ra]
    · run [ha, ra, hc] [hc, ra]
  | Distinct a iha =>
    rw [opt]
    obtain ⟨a₀, ha₀, ra₀⟩ := iha bag n
    obtain ⟨a', ha, ra⟩ := iha false (.ofList a.toRef.pv)
    obtain ⟨r, hr, rr⟩ := restrict_to_eq (.ofList a.toRef.pv) a'
    cases bag
    · run [ha₀] [ra₀]
    · run [ha, hr] [ra, rr]

theorem opt_full_eq (bag : Bool) (p : Pat) :
    ∃ q, opt_full bag p = ok q ∧ q.toRef = SparqlAlgebra.Opt.optFull bag p.toRef := by
  obtain ⟨p', hp, rp⟩ := opt_eq p bag (.ofList p.toRef.pv)
  obtain ⟨r, hr, rr⟩ := restrict_to_eq (.ofList p.toRef.pv) p'
  refine ⟨r, ?_, ?_⟩
  · simp [opt_full, pv_eq, hp, hr]
  · simp_all [SparqlAlgebra.Opt.optFull]

end sparql_opt_core
