/-!
# SPARQL algebra: syntax and semantics

Definitions from Schmidt, Meier, Lausen, *Foundations of SPARQL Query Optimization*
(arXiv:0812.3788), Section 2 (Definitions 1–5) and the algebra used in Figure 1.

* mappings `μ : V ⇀ BIL` (`Mapping`) and compatibility `μ₁ ∼ μ₂` (`Compatible`);
* mapping sets with join `⋈`, union `∪`, difference `\`, left outer join `⟕`
  (the paper's `OPT`), selection `σ` and projection `π`;
* filter conditions `Cond`: `bnd(?x)`, `?x = c`, `?x = ?y`, `¬`, `∧`, `∨`;
* algebra expressions `Alg` (the paper's 𝔸) and their fragment `Alg.IsMinus` (𝔸⁻);
* `vars` and `safeVars` (Definition 5);
* the semantics `Alg.eval D` of an expression on a document `D` (Definition 4).

Variables and RDF terms are arbitrary types, and a document is a set of triples.
No external library is used.
-/

namespace SparqlAlgebra

/-! ## Mappings and mapping sets -/

/-- A mapping `μ` is a partial function from variables to RDF terms.
`μ x = none` means `x ∉ dom μ`. -/
abbrev Mapping (Var Term : Type) := Var → Option Term

/-- A mapping set `Ω`, represented by its characteristic predicate. -/
abbrev MappingSet (Var Term : Type) := Mapping Var Term → Prop

/-- `x ∈ dom μ`. -/
def Bound {Var Term : Type} (μ : Mapping Var Term) (x : Var) : Prop :=
  ∃ a, μ x = some a

/-- `μ₁ ∼ μ₂`: the two mappings agree on `dom μ₁ ∩ dom μ₂`. -/
def Compatible {Var Term : Type} (μ₁ μ₂ : Mapping Var Term) : Prop :=
  ∀ x a b, μ₁ x = some a → μ₂ x = some b → a = b

/-- The merge `μ₁ ∪ μ₂` of two mappings; it is the union of the graphs when `μ₁ ∼ μ₂`. -/
def merge {Var Term : Type} (μ₁ μ₂ : Mapping Var Term) : Mapping Var Term :=
  fun x => (μ₁ x).or (μ₂ x)

/-- `Ω₁ ⋈ Ω₂ = {μ₁ ∪ μ₂ | μ₁ ∈ Ω₁, μ₂ ∈ Ω₂, μ₁ ∼ μ₂}`. -/
def mJoin {Var Term : Type} (Ω₁ Ω₂ : MappingSet Var Term) : MappingSet Var Term :=
  fun μ => ∃ μ₁ μ₂, Ω₁ μ₁ ∧ Ω₂ μ₂ ∧ Compatible μ₁ μ₂ ∧ μ = merge μ₁ μ₂

/-- `Ω₁ ∪ Ω₂`. -/
def mUnion {Var Term : Type} (Ω₁ Ω₂ : MappingSet Var Term) : MappingSet Var Term :=
  fun μ => Ω₁ μ ∨ Ω₂ μ

/-- `Ω₁ \ Ω₂ = {μ ∈ Ω₁ | ∀ μ' ∈ Ω₂, μ ≁ μ'}`. -/
def mDiff {Var Term : Type} (Ω₁ Ω₂ : MappingSet Var Term) : MappingSet Var Term :=
  fun μ => Ω₁ μ ∧ ∀ ν, Ω₂ ν → ¬ Compatible μ ν

/-- `Ω₁ ⟕ Ω₂ = (Ω₁ ⋈ Ω₂) ∪ (Ω₁ \ Ω₂)` (the paper's `OPT`). -/
def mLeftJoin {Var Term : Type} (Ω₁ Ω₂ : MappingSet Var Term) : MappingSet Var Term :=
  mUnion (mJoin Ω₁ Ω₂) (mDiff Ω₁ Ω₂)

/-- The empty mapping set. -/
def mEmpty {Var Term : Type} : MappingSet Var Term := fun _ => False

/-! ## Filter conditions -/

/-- Filter conditions: `bnd(?x)`, `?x = c`, `?x = ?y`, and `¬`, `∧`, `∨`. -/
inductive Cond (Var Term : Type) where
  | bnd (x : Var)
  | eqConst (x : Var) (c : Term)
  | eqVar (x y : Var)
  | neg (R : Cond Var Term)
  | conj (R S : Cond Var Term)
  | disj (R S : Cond Var Term)

/-- `μ ⊨ R`. The equality checks fail when a variable is unbound. -/
def Cond.sat {Var Term : Type} : Cond Var Term → Mapping Var Term → Prop
  | .bnd x, μ => Bound μ x
  | .eqConst x c, μ => μ x = some c
  | .eqVar x y, μ => ∃ a, μ x = some a ∧ μ y = some a
  | .neg R, μ => ¬ R.sat μ
  | .conj R S, μ => R.sat μ ∧ S.sat μ
  | .disj R S, μ => R.sat μ ∨ S.sat μ

/-- `vars(R)`: the variables occurring in `R`. -/
def Cond.vars {Var Term : Type} : Cond Var Term → Var → Prop
  | .bnd x => fun y => y = x
  | .eqConst x _ => fun y => y = x
  | .eqVar x z => fun y => y = x ∨ y = z
  | .neg R => R.vars
  | .conj R S => fun y => R.vars y ∨ S.vars y
  | .disj R S => fun y => R.vars y ∨ S.vars y

/-- `σ_R(Ω) = {μ ∈ Ω | μ ⊨ R}`. -/
def mSelect {Var Term : Type} (R : Cond Var Term) (Ω : MappingSet Var Term) :
    MappingSet Var Term :=
  fun μ => Ω μ ∧ R.sat μ

/-! ## Triple patterns and documents -/

/-- A triple pattern `(s, p, o)` whose positions are variables or RDF terms. -/
structure TriplePattern (Var Term : Type) where
  s : Var ⊕ Term
  p : Var ⊕ Term
  o : Var ⊕ Term

/-- A document `D` is a set of RDF triples. -/
abbrev Document (Term : Type) := Term → Term → Term → Prop

/-- `vars(t)`. -/
def TriplePattern.vars {Var Term : Type} (t : TriplePattern Var Term) : Var → Prop :=
  fun x => t.s = .inl x ∨ t.p = .inl x ∨ t.o = .inl x

/-- The value of a position of a triple pattern under `μ`. -/
def posVal {Var Term : Type} (μ : Mapping Var Term) : Var ⊕ Term → Option Term
  | .inl x => μ x
  | .inr c => some c

/-- `⟦t⟧_D = {μ | dom μ = vars t and μ(t) ∈ D}`. -/
def TriplePattern.eval {Var Term : Type} (t : TriplePattern Var Term) (D : Document Term) :
    MappingSet Var Term :=
  fun μ => (∀ x, Bound μ x ↔ t.vars x) ∧
    ∃ a b c, posVal μ t.s = some a ∧ posVal μ t.p = some b ∧ posVal μ t.o = some c ∧ D a b c

/-! ## Algebra expressions -/

/-- SPARQL algebra expressions 𝔸: triple patterns with `∪`, `⋈`, `\`, `⟕`, `σ` and `π`. -/
inductive Alg (Var Term : Type) where
  | tp (t : TriplePattern Var Term)
  | union (A B : Alg Var Term)
  | join (A B : Alg Var Term)
  | diff (A B : Alg Var Term)
  | leftJoin (A B : Alg Var Term)
  | filter (R : Cond Var Term) (A : Alg Var Term)
  | proj (S : Var → Prop) (A : Alg Var Term)

/-- The fragment 𝔸⁻: expressions without `∪` and `π`, i.e. built from `⋈`, `\`, `⟕`, `σ`. -/
inductive Alg.IsMinus {Var Term : Type} : Alg Var Term → Prop
  | tp (t : TriplePattern Var Term) : Alg.IsMinus (.tp t)
  | join (A B : Alg Var Term) : Alg.IsMinus A → Alg.IsMinus B → Alg.IsMinus (.join A B)
  | diff (A B : Alg Var Term) : Alg.IsMinus A → Alg.IsMinus B → Alg.IsMinus (.diff A B)
  | leftJoin (A B : Alg Var Term) : Alg.IsMinus A → Alg.IsMinus B →
      Alg.IsMinus (.leftJoin A B)
  | filter (R : Cond Var Term) (A : Alg Var Term) : Alg.IsMinus A →
      Alg.IsMinus (.filter R A)

/-- `vars(A)`: the variables occurring in `A`. -/
def Alg.vars {Var Term : Type} : Alg Var Term → Var → Prop
  | .tp t => t.vars
  | .union A B => fun x => A.vars x ∨ B.vars x
  | .join A B => fun x => A.vars x ∨ B.vars x
  | .diff A B => fun x => A.vars x ∨ B.vars x
  | .leftJoin A B => fun x => A.vars x ∨ B.vars x
  | .filter _ A => A.vars
  | .proj S A => fun x => S x ∧ A.vars x

/-- `safeVars(A)`: the variables inevitably bound in every mapping produced by `A`
(Definition 5 of the paper). -/
def Alg.safeVars {Var Term : Type} : Alg Var Term → Var → Prop
  | .tp t => t.vars
  | .union A B => fun x => A.safeVars x ∧ B.safeVars x
  | .join A B => fun x => A.safeVars x ∨ B.safeVars x
  | .diff A _ => A.safeVars
  | .leftJoin A _ => A.safeVars
  | .filter _ A => A.safeVars
  | .proj S A => fun x => A.safeVars x ∧ S x

open Classical in
/-- `π_S` on mappings: `restrict S ν` keeps only the variables in `S`. -/
noncomputable def restrict {Var Term : Type} (S : Var → Prop) (ν : Mapping Var Term) : Mapping Var Term :=
  fun x => if S x then ν x else none

/-- The semantics `⟦A⟧_D` (Definition 4 of the paper). -/
noncomputable def Alg.eval {Var Term : Type} (D : Document Term) : Alg Var Term → MappingSet Var Term
  | .tp t => t.eval D
  | .union A B => mUnion (A.eval D) (B.eval D)
  | .join A B => mJoin (A.eval D) (B.eval D)
  | .diff A B => mDiff (A.eval D) (B.eval D)
  | .leftJoin A B => mLeftJoin (A.eval D) (B.eval D)
  | .filter R A => mSelect R (A.eval D)
  | .proj S A => fun μ => ∃ ν, A.eval D ν ∧ μ = restrict S ν

end SparqlAlgebra
