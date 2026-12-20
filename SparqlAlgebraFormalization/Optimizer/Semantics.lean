import SparqlAlgebraFormalization.Properties

/-!
# A pattern language for the query optimizer

The optimizer works on `Opt.Pat`, a small intermediate representation of SPARQL graph
patterns. It extends the algebra `Alg` of `Algebra.lean` with the operators that occur in
the queries the optimizer has to handle (spargebra's `GraphPattern`), and it treats every
other part of a query as a black box whose possible and certain variables are known.

| `Pat`               | SPARQL 1.1 algebra (§18.5)          | semantics                                  |
|---------------------|-------------------------------------|--------------------------------------------|
| `tp t`              | triple pattern                      | `TriplePattern.eval` ([SML10] Def. 4)      |
| `join A B`          | `Join`                              | `mJoin` ([SML10] Def. 3)                   |
| `union A B`         | `Union`                             | `mUnion`                                   |
| `leftJoin A B none` | `LeftJoin(A, B, true)`              | `mLeftJoin` (`mLeftJoinP_true`)            |
| `leftJoin A B (some e)` | `LeftJoin(A, B, e)` (1.2 `Diff`) | `mLeftJoinP`                              |
| `minus A B`         | `Minus`                             | `mMinus`                                   |
| `filter e A`        | `Filter`                            | `mFilter`                                  |
| `extend v e A`      | `Extend` (`BIND`)                   | `mExtend`                                  |
| `proj S A`          | `Project`                           | `mProject`                                 |
| `distinct A`        | `Distinct`                          | identity (set semantics)                   |
| `leaf i pv cv`      | anything else (`VALUES`, paths, `GRAPH`, `GROUP BY`, `LIMIT`, ...) | `I.leaf i` |

## Expressions and black boxes

Filter and `BIND` expressions are not modelled. An expression `e : Expr Var` is a name
`e.id` together with the list `e.reads` of the variables that occur in it. Its meaning
is given by an interpretation `I : Interp Var Term`, which is arbitrary except that
(`Interp.ExprOK`) the value of `e` on `μ` only depends on `μ` restricted to `e.reads`.
SPARQL expressions have this property as long as they are deterministic (no `RAND()`,
`UUID()`, `STRUUID()` or `BNODE()`); for `EXISTS { P }`, `e.reads` has to contain the
variables of `P`.

A leaf `leaf i pv cv` stands for an arbitrary mapping set `I.leaf i` of which it is only
known (`Interp.LeafOK`) that every variable bound by one of its mappings is in `pv` and
that every variable of `cv` is bound by all of its mappings.

All theorems about the optimizer quantify over every interpretation that satisfies these
two conditions (`Pat.WF`), so they hold whatever the expressions and black boxes are.

## Variable sets

Unlike `Alg`, which uses predicates `Var → Prop`, variable sets here are lists, so that the
optimizer is executable and can be refined into Rust code.
-/

namespace SparqlAlgebra

namespace Opt

variable {Var Term : Type}

/-! ## Mapping-set operators that `Alg` does not have -/

/-- `σ_P(Ω)` for an arbitrary condition `P` (SPARQL 1.1 `Filter`). `mSelect R` is
`mFilter R.sat`. -/
def mFilter (P : Mapping Var Term → Prop) (Ω : MappingSet Var Term) : MappingSet Var Term :=
  fun μ => Ω μ ∧ P μ

/-- SPARQL `LeftJoin(Ω₁, Ω₂, P)` (§18.5):
`{μ₁ ∪ μ₂ | μ₁ ∈ Ω₁, μ₂ ∈ Ω₂, μ₁ ∼ μ₂, P(μ₁ ∪ μ₂)} ∪
 {μ₁ ∈ Ω₁ | for all μ₂ ∈ Ω₂: μ₁ ≁ μ₂ or not P(μ₁ ∪ μ₂)}`.

`P` is "the condition is true", so a condition that raises an error counts as not true and
keeps `μ₁` in the second part. This is the definition of `Diff` in the SPARQL 1.2 draft, and
what engines such as spareval implement. The SPARQL 1.1 text of `Diff` asks for an effective
boolean value of *false*, under which such a `μ₁` would be in neither part
(`docs/spec-check.md`, item 2). Dropping `A OPTIONAL { B FILTER(e) }` is only correct under
the reading used here. -/
def mLeftJoinP (P : Mapping Var Term → Prop) (Ω₁ Ω₂ : MappingSet Var Term) :
    MappingSet Var Term :=
  fun μ => (∃ a b, Ω₁ a ∧ Ω₂ b ∧ Compatible a b ∧ P (merge a b) ∧ μ = merge a b) ∨
    (Ω₁ μ ∧ ∀ b, Ω₂ b → Compatible μ b → ¬ P (merge μ b))

/-- SPARQL 1.1 `Minus(Ω₁, Ω₂)` (§18.5): the mappings of `Ω₁` that are, for every `μ₂ ∈ Ω₂`,
incompatible with `μ₂` or share no variable with it. -/
def mMinus (Ω₁ Ω₂ : MappingSet Var Term) : MappingSet Var Term :=
  fun μ => Ω₁ μ ∧ ∀ ν, Ω₂ ν → Compatible μ ν → ∃ x, Bound μ x ∧ Bound ν x

/-- `μ` extended by `v ↦ o`. If `v` is already bound, or `o` is `none` (the expression
raised an error), `μ` is unchanged (SPARQL 1.1 `Extend`, §18.5). -/
def extendMap [DecidableEq Var] (v : Var) (o : Option Term) (μ : Mapping Var Term) :
    Mapping Var Term :=
  fun x => if x = v then (μ v).or o else μ x

/-- SPARQL 1.1 `Extend(Ω, v, f)` (§18.5). -/
def mExtend [DecidableEq Var] (v : Var) (f : Mapping Var Term → Option Term)
    (Ω : MappingSet Var Term) : MappingSet Var Term :=
  fun μ => ∃ ν, Ω ν ∧ μ = extendMap v (f ν) ν

/-- With the condition `true`, `mLeftJoinP` is `mLeftJoin = (Ω₁ ⋈ Ω₂) ∪ (Ω₁ \ Ω₂)`. -/
theorem mLeftJoinP_true (Ω₁ Ω₂ : MappingSet Var Term) :
    mLeftJoinP (fun _ => True) Ω₁ Ω₂ = mLeftJoin Ω₁ Ω₂ := by
  funext μ
  apply propext
  constructor
  · rintro (⟨a, b, ha, hb, hc, -, rfl⟩ | ⟨h, hn⟩)
    · exact Or.inl ⟨a, b, ha, hb, hc, rfl⟩
    · exact Or.inr ⟨h, fun ν hν hc => hn ν hν hc trivial⟩
  · rintro (⟨a, b, ha, hb, hc, rfl⟩ | ⟨h, hn⟩)
    · exact Or.inl ⟨a, b, ha, hb, hc, trivial, rfl⟩
    · exact Or.inr ⟨h, fun ν hν hc _ => hn ν hν hc⟩

/-! ## Syntax -/

/-- An opaque expression: a name and the variables it reads. -/
structure Expr (Var : Type) where
  id : Nat
  reads : List Var

/-- Patterns. See the table at the top of the file. -/
inductive Pat (Var Term : Type) where
  | tp (t : TriplePattern Var Term)
  | join (A B : Pat Var Term)
  | union (A B : Pat Var Term)
  | leftJoin (A B : Pat Var Term) (e : Option (Expr Var))
  | minus (A B : Pat Var Term)
  | filter (e : Expr Var) (A : Pat Var Term)
  | extend (v : Var) (e : Expr Var) (A : Pat Var Term)
  | proj (S : List Var) (A : Pat Var Term)
  | distinct (A : Pat Var Term)
  | leaf (id : Nat) (pv cv : List Var)

/-! ## Semantics -/

/-- The meaning of expressions and black boxes. `test i μ` is "the effective boolean value
of expression `i` on `μ` is true"; `value i μ` is its value (`none` for an error). -/
structure Interp (Var Term : Type) where
  test : Nat → Mapping Var Term → Prop
  value : Nat → Mapping Var Term → Option Term
  leaf : Nat → MappingSet Var Term

/-- `μ` and `ν` agree on the variables of `L`. -/
def AgreeOn (L : List Var) (μ ν : Mapping Var Term) : Prop := ∀ x ∈ L, μ x = ν x

/-- Expression `e` only depends on the variables `e.reads`. -/
def Interp.ExprOK (I : Interp Var Term) (e : Expr Var) : Prop :=
  ∀ μ ν, AgreeOn e.reads μ ν → (I.test e.id μ ↔ I.test e.id ν) ∧ I.value e.id μ = I.value e.id ν

/-- The black box `i` binds only variables of `pv` and always binds the variables of `cv`. -/
def Interp.LeafOK (I : Interp Var Term) (i : Nat) (pv cv : List Var) : Prop :=
  ∀ μ, I.leaf i μ → (∀ x, Bound μ x → x ∈ pv) ∧ (∀ x ∈ cv, Bound μ x)

/-- The condition of an optional `LeftJoin` expression (`true` when there is none). -/
def condOf (I : Interp Var Term) : Option (Expr Var) → Mapping Var Term → Prop
  | none => fun _ => True
  | some e => I.test e.id

/-- The variables read by an optional expression. -/
def readsOf : Option (Expr Var) → List Var
  | none => []
  | some e => e.reads

/-- `I` respects every expression and black box of `p`. -/
def Pat.WF (I : Interp Var Term) : Pat Var Term → Prop
  | .tp _ => True
  | .join A B | .union A B | .minus A B => A.WF I ∧ B.WF I
  | .leftJoin A B e => A.WF I ∧ B.WF I ∧ ∀ e' ∈ e, I.ExprOK e'
  | .filter e A | .extend _ e A => I.ExprOK e ∧ A.WF I
  | .proj _ A | .distinct A => A.WF I
  | .leaf i pv cv => I.LeafOK i pv cv

/-- The set semantics of patterns. -/
noncomputable def Pat.eval [DecidableEq Var] (I : Interp Var Term) (D : Document Term) :
    Pat Var Term → MappingSet Var Term
  | .tp t => t.eval D
  | .join A B => mJoin (A.eval I D) (B.eval I D)
  | .union A B => mUnion (A.eval I D) (B.eval I D)
  | .leftJoin A B e => mLeftJoinP (condOf I e) (A.eval I D) (B.eval I D)
  | .minus A B => mMinus (A.eval I D) (B.eval I D)
  | .filter e A => mFilter (I.test e.id) (A.eval I D)
  | .extend v e A => mExtend v (I.value e.id) (A.eval I D)
  | .proj S A => mProject (· ∈ S) (A.eval I D)
  | .distinct A => A.eval I D
  | .leaf i _ _ => I.leaf i

/-! ## Possible and certain variables -/

/-- The variables of a triple-pattern position. -/
def posVars : Var ⊕ Term → List Var
  | .inl x => [x]
  | .inr _ => []

/-- `vars(t)` as a list. -/
def _root_.SparqlAlgebra.TriplePattern.varList (t : TriplePattern Var Term) : List Var :=
  posVars t.s ++ posVars t.p ++ posVars t.o

/-- `x ∈ L.filter (· ∈ S)`, written so that it computes. -/
def inter [DecidableEq Var] (L S : List Var) : List Var := L.filter (fun x => decide (x ∈ S))

/-- `pVars`: a list containing every variable that a result mapping can bind
(`Pat.eval_pv`). Cf. [SML10] Def. 17. -/
def Pat.pv [DecidableEq Var] : Pat Var Term → List Var
  | .tp t => t.varList
  | .join A B | .union A B | .leftJoin A B _ => A.pv ++ B.pv
  | .minus A _ => A.pv
  | .filter _ A => A.pv
  | .extend v _ A => v :: A.pv
  | .proj S A => inter A.pv S
  | .distinct A => A.pv
  | .leaf _ pv _ => pv

/-- `cVars`: a list of variables bound by every result mapping (`Pat.eval_cv`).
Cf. [SML10] Def. 6. -/
def Pat.cv [DecidableEq Var] : Pat Var Term → List Var
  | .tp t => t.varList
  | .join A B => A.cv ++ B.cv
  | .union A B => inter A.cv B.cv
  | .leftJoin A _ _ | .minus A _ => A.cv
  | .filter _ A | .extend _ _ A => A.cv
  | .proj S A => inter A.cv S
  | .distinct A => A.cv
  | .leaf _ _ cv => cv

theorem mem_posVars {p : Var ⊕ Term} {x : Var} : x ∈ posVars p ↔ p = .inl x := by
  cases p with
  | inl y => simp [posVars, eq_comm]
  | inr c => simp [posVars]

theorem _root_.SparqlAlgebra.TriplePattern.mem_varList {t : TriplePattern Var Term} {x : Var} :
    x ∈ t.varList ↔ t.vars x := by
  simp [TriplePattern.varList, TriplePattern.vars, mem_posVars]

theorem mem_inter [DecidableEq Var] {L S : List Var} {x : Var} :
    x ∈ inter L S ↔ x ∈ L ∧ x ∈ S := by
  simp [inter]

/-! ## Domains of result mappings (cf. [SML10] Props. 1 and 2) -/

/-- Every variable bound in a result mapping of `Ω` satisfies `P`. -/
def DomIn (Ω : MappingSet Var Term) (P : Var → Prop) : Prop :=
  ∀ μ, Ω μ → ∀ x, Bound μ x → P x

/-- Every variable satisfying `C` is bound in every result mapping of `Ω`. -/
def CertIn (Ω : MappingSet Var Term) (C : Var → Prop) : Prop :=
  ∀ μ, Ω μ → ∀ x, C x → Bound μ x

theorem bound_extendMap [DecidableEq Var] {v : Var} {o : Option Term} {μ : Mapping Var Term}
    {x : Var} : Bound (extendMap v o μ) x → x = v ∨ Bound μ x := by
  intro ⟨a, h⟩
  by_cases hx : x = v
  · exact Or.inl hx
  · simp only [extendMap, hx, ite_false] at h
    exact Or.inr ⟨a, h⟩

theorem bound_extendMap_of_bound [DecidableEq Var] {v : Var} {o : Option Term}
    {μ : Mapping Var Term} {x : Var} (h : Bound μ x) : Bound (extendMap v o μ) x := by
  obtain ⟨a, ha⟩ := h
  by_cases hx : x = v
  · subst hx
    exact ⟨a, by simp [extendMap, ha]⟩
  · exact ⟨a, by simp [extendMap, hx, ha]⟩

/-- Every variable bound by a result mapping of `p` is in `p.pv` (cf. [SML10] Prop. 2). -/
theorem Pat.eval_pv [DecidableEq Var] (I : Interp Var Term) (D : Document Term) :
    ∀ p : Pat Var Term, p.WF I → DomIn (p.eval I D) (· ∈ p.pv) := by
  intro p
  induction p with
  | tp t => exact fun _ μ h x hx => TriplePattern.mem_varList.2 ((h.1 x).1 hx)
  | join A B ihA ihB =>
    rintro ⟨wA, wB⟩ μ ⟨a, b, ha, hb, _, rfl⟩ x hx
    rcases (bound_merge_iff a b x).1 hx with h | h
    · exact List.mem_append_left _ (ihA wA a ha x h)
    · exact List.mem_append_right _ (ihB wB b hb x h)
  | union A B ihA ihB =>
    rintro ⟨wA, wB⟩ μ (h | h) x hx
    · exact List.mem_append_left _ (ihA wA μ h x hx)
    · exact List.mem_append_right _ (ihB wB μ h x hx)
  | leftJoin A B e ihA ihB =>
    rintro ⟨wA, wB, _⟩ μ (⟨a, b, ha, hb, _, _, rfl⟩ | ⟨h, _⟩) x hx
    · rcases (bound_merge_iff a b x).1 hx with h | h
      · exact List.mem_append_left _ (ihA wA a ha x h)
      · exact List.mem_append_right _ (ihB wB b hb x h)
    · exact List.mem_append_left _ (ihA wA μ h x hx)
  | minus A B ihA _ => exact fun w μ h x hx => ihA w.1 μ h.1 x hx
  | filter e A ihA => exact fun w μ h x hx => ihA w.2 μ h.1 x hx
  | extend v e A ihA =>
    rintro ⟨_, w⟩ μ ⟨ν, hν, rfl⟩ x hx
    rcases bound_extendMap hx with h | h
    · exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ihA w ν hν x h)
  | proj S A ihA =>
    rintro w μ ⟨ν, hν, rfl⟩ x hx
    have hb := bound_restrict.1 hx
    exact mem_inter.2 ⟨ihA w ν hν x hb.2, hb.1⟩
  | distinct A ihA => exact ihA
  | leaf i pv cv => exact fun w μ h x hx => (w μ h).1 x hx

/-- Every variable of `p.cv` is bound by every result mapping of `p` (cf. [SML10] Prop. 1). -/
theorem Pat.eval_cv [DecidableEq Var] (I : Interp Var Term) (D : Document Term) :
    ∀ p : Pat Var Term, p.WF I → CertIn (p.eval I D) (· ∈ p.cv) := by
  intro p
  induction p with
  | tp t => exact fun _ μ h x hx => (h.1 x).2 (TriplePattern.mem_varList.1 hx)
  | join A B ihA ihB =>
    rintro ⟨wA, wB⟩ μ ⟨a, b, ha, hb, _, rfl⟩ x hx
    rcases List.mem_append.1 hx with h | h
    · exact (bound_merge_iff a b x).2 (Or.inl (ihA wA a ha x h))
    · exact (bound_merge_iff a b x).2 (Or.inr (ihB wB b hb x h))
  | union A B ihA ihB =>
    rintro ⟨wA, wB⟩ μ (h | h) x hx
    · exact ihA wA μ h x (mem_inter.1 hx).1
    · exact ihB wB μ h x (mem_inter.1 hx).2
  | leftJoin A B e ihA _ =>
    rintro ⟨wA, _, _⟩ μ (⟨a, b, ha, _, _, _, rfl⟩ | ⟨h, _⟩) x hx
    · exact (bound_merge_iff a b x).2 (Or.inl (ihA wA a ha x hx))
    · exact ihA wA μ h x hx
  | minus A B ihA _ => exact fun w μ h x hx => ihA w.1 μ h.1 x hx
  | filter e A ihA => exact fun w μ h x hx => ihA w.2 μ h.1 x hx
  | extend v e A ihA =>
    rintro ⟨_, w⟩ μ ⟨ν, hν, rfl⟩ x hx
    exact bound_extendMap_of_bound (ihA w ν hν x hx)
  | proj S A ihA =>
    rintro w μ ⟨ν, hν, rfl⟩ x hx
    have hx' := mem_inter.1 hx
    exact bound_restrict.2 ⟨hx'.2, ihA w ν hν x hx'.1⟩
  | distinct A ihA => exact ihA
  | leaf i pv cv => exact fun w μ h x hx => (w μ h).2 x hx

end Opt

end SparqlAlgebra
