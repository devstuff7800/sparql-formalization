import SparqlOptVerification.Refinement

/-! # End-to-end correctness of the Rust optimizer

The functions `sparql_opt_core.opt` and `sparql_opt_core.opt_full` below are the Lean
translations of the Rust functions of the same names in `rust/core/src/lib.rs`, produced by
Charon and Aeneas (`SparqlOptCore/Funs.lean`). `Refinement.lean` shows that they never fail
and compute the reference optimizer `SparqlAlgebra.Opt.opt`; combined with
`SparqlAlgebra.Opt.opt_correct` this gives their correctness for every interpretation of the
opaque expressions and leaves that satisfies the side conditions of `Pat.WF`. -/

open Aeneas Aeneas.Std Result SparqlAlgebra

namespace sparql_opt_core

variable (I : Opt.Interp U32 U32) (D : Document U32)

/-- `opt bag n p` succeeds and, on the variables `n`, has the same solutions as `p`. -/
theorem opt_correct (bag : Bool) (n : VarList) (p : Pat) (h : p.toRef.WF I) :
    ∃ q, opt bag n p = ok q ∧ q.toRef.WF I ∧
      mProject (· ∈ n.toList) (q.toRef.eval I D) = mProject (· ∈ n.toList) (p.toRef.eval I D) := by
  obtain ⟨q, hq, rq⟩ := opt_eq p bag n
  exact ⟨q, hq, rq ▸ Opt.opt_correct I D p.toRef bag n.toList h⟩

/-- `opt_full bag p` succeeds and has the same solutions as `p`. -/
theorem opt_full_correct (bag : Bool) (p : Pat) (h : p.toRef.WF I) :
    ∃ q, opt_full bag p = ok q ∧ q.toRef.WF I ∧ q.toRef.eval I D = p.toRef.eval I D := by
  obtain ⟨q, hq, rq⟩ := opt_full_eq bag p
  exact ⟨q, hq, rq ▸ Opt.optFull_correct I D bag h⟩

end sparql_opt_core
