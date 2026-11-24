/-!
# SPARQL set algebra: syntax and semantics

This file contains **definitions only**; all theorems live in `Properties.lean`,
`Figure2.lean`, `Lemma4.lean` and `Figure1.lean`.

## Sources

* **[SML10]** M. Schmidt, M. Meier, G. Lausen, *Foundations of SPARQL Query Optimization*,
  ICDT 2010, <https://www.openproceedings.org/2010/conf/icdt/Schmidt0L10.pdf>.
  This is the primary reference. Where it differs from the earlier version below,
  [SML10] is followed.
* **[SML08]** The same authors, arXiv:0812.3788 (the earlier version that `Figure1.lean`
  follows). Its `safeVars` (Def. 5) is the same function as [SML10]'s `cVars` (Def. 6).
* **[SPARQL11]** *SPARQL 1.1 Query Language*, W3C Recommendation, 21 March 2013,
  <https://www.w3.org/TR/sparql11-query/>.

## How this compares with SPARQL 1.1

The formalization follows [SML10]'s *set* semantics (Defs. 3 and 4). How it relates to
[SPARQL11]:

* **Mappings and compatibility** are the same as the solution mappings of §18.1.8 and the
  "Compatible Mappings" definition of §18.3.
* **`⋈`, `∪`, `σ`** correspond to `Join`, `Union` and `Filter` in §18.5. **`⟕`** is
  `LeftJoin(Ω₁, Ω₂, true)`. An `OPTIONAL { P FILTER F }` is
  `LeftJoin(Ω₁, Ω₂, F)` (§18.2.2.6), which is a different operator from `σ_F(Ω₁ ⟕ Ω₂)`.
* **`\`** is `Diff(Ω₁, Ω₂, true)` (§18.5). It is **not** SPARQL 1.1 `Minus`: `Minus`
  also keeps `μ` when `dom μ ∩ dom μ' = ∅`.
* **`π`** is `Project` (§18.5, §18.2.5.2).
* **Filter conditions** use [SML10]'s two-valued semantics (Def. 10): `?x = c` is false
  when `?x` is unbound, so `¬(?x = c)` is then true. SPARQL 1.1 (§17.2) has a third value,
  *error*: an unbound variable makes `?x = c` an error, `!error = error`, and `FILTER`
  drops the solution. The two semantics agree on conditions in which `¬` is only applied
  to `bnd` or to subconditions whose variables are bound.
* **Bag semantics.** SPARQL 1.1 solutions form a multiset (§18.3, §15.3). Here the results
  are sets, which matches `SELECT DISTINCT`. By [SML10] Thm. 7, every rule of Fig. 2 except
  (UIdem) and (FDecompII), plus (FElimI) and (FElimII), also holds under bag semantics.
  That result is not formalized here.
* **Generality.** Variables `Var` and terms `Term` are arbitrary types, any position of a
  triple pattern may hold any term, and projection sets `S` are arbitrary predicates
  rather than finite sets. Each of these generalizes the corresponding notion in the papers.
-/

namespace SparqlAlgebra

/-! ## Mappings ([SML10] §2; [SPARQL11] §18.1.8, §18.3) -/

/-- A mapping `μ : V ⇀ BLU` is a partial function from variables to RDF terms.
`μ x = none` means `x ∉ dom μ`. -/
abbrev Mapping (Var Term : Type) := Var → Option Term

/-- A mapping set `Ω`, represented by its characteristic predicate. -/
abbrev MappingSet (Var Term : Type) := Mapping Var Term → Prop

/-- `x ∈ dom μ`. -/
def Bound {Var Term : Type} (μ : Mapping Var Term) (x : Var) : Prop :=
  ∃ a, μ x = some a

/-- `μ₁ ∼ μ₂`: `μ₁(?x) = μ₂(?x)` for all `?x ∈ dom μ₁ ∩ dom μ₂`. -/
def Compatible {Var Term : Type} (μ₁ μ₂ : Mapping Var Term) : Prop :=
  ∀ x a b, μ₁ x = some a → μ₂ x = some b → a = b

/-- The union `μ₁ ∪ μ₂` of two mappings, called `merge` in [SPARQL11]. It is the union of
the graphs of `μ₁` and `μ₂` when `μ₁ ∼ μ₂`. -/
def merge {Var Term : Type} (μ₁ μ₂ : Mapping Var Term) : Mapping Var Term :=
  fun x => (μ₁ x).or (μ₂ x)

open Classical in
/-- `μ|_S`: `μ` restricted to the variables in `S`. -/
noncomputable def restrict {Var Term : Type} (S : Var → Prop) (μ : Mapping Var Term) :
    Mapping Var Term :=
  fun x => if S x then μ x else none

/-! ## SPARQL set algebra ([SML10] Def. 3; [SPARQL11] §18.5) -/

/-- `Ωₗ ⋈ Ωᵣ := {μₗ ∪ μᵣ | μₗ ∈ Ωₗ, μᵣ ∈ Ωᵣ : μₗ ∼ μᵣ}` (SPARQL 1.1 `Join`). -/
def mJoin {Var Term : Type} (Ω₁ Ω₂ : MappingSet Var Term) : MappingSet Var Term :=
  fun μ => ∃ μ₁ μ₂, Ω₁ μ₁ ∧ Ω₂ μ₂ ∧ Compatible μ₁ μ₂ ∧ μ = merge μ₁ μ₂

/-- `Ωₗ ∪ Ωᵣ := {μ | μ ∈ Ωₗ or μ ∈ Ωᵣ}` (SPARQL 1.1 `Union`). -/
def mUnion {Var Term : Type} (Ω₁ Ω₂ : MappingSet Var Term) : MappingSet Var Term :=
  fun μ => Ω₁ μ ∨ Ω₂ μ

/-- `Ωₗ \ Ωᵣ := {μₗ ∈ Ωₗ | for all μᵣ ∈ Ωᵣ : μₗ ≁ μᵣ}`
(SPARQL 1.1 `Diff(Ωₗ, Ωᵣ, true)`, not SPARQL 1.1 `Minus`). -/
def mDiff {Var Term : Type} (Ω₁ Ω₂ : MappingSet Var Term) : MappingSet Var Term :=
  fun μ => Ω₁ μ ∧ ∀ ν, Ω₂ ν → ¬ Compatible μ ν

/-- `Ωₗ ⟕ Ωᵣ := (Ωₗ ⋈ Ωᵣ) ∪ (Ωₗ \ Ωᵣ)` (SPARQL 1.1 `LeftJoin(Ωₗ, Ωᵣ, true)`). -/
def mLeftJoin {Var Term : Type} (Ω₁ Ω₂ : MappingSet Var Term) : MappingSet Var Term :=
  mUnion (mJoin Ω₁ Ω₂) (mDiff Ω₁ Ω₂)

/-- `π_S(Ω) := {μ|_S | μ ∈ Ω}` (SPARQL 1.1 `Project`). [SML10] writes this as
`{μ₁ | ∃μ₂ : μ₁ ∪ μ₂ ∈ Ω ∧ dom(μ₁) ⊆ S ∧ dom(μ₂) ∩ S = ∅}`; the theorem
`mProject_iff_paper` in `Properties.lean` proves the two forms are equal. -/
def mProject {Var Term : Type} (S : Var → Prop) (Ω : MappingSet Var Term) :
    MappingSet Var Term :=
  fun μ => ∃ ν, Ω ν ∧ μ = restrict S ν

/-- The empty mapping set `∅`. -/
def mEmpty {Var Term : Type} : MappingSet Var Term := fun _ => False

/-! ## Filter conditions ([SML10] Def. 10; cf. [SPARQL11] §17) -/

/-- Filter conditions: `bnd(?x)`, `c = d`, `?x = c`, `?x = ?y`, `¬R`, `R₁ ∧ R₂`, `R₁ ∨ R₂`.
`bnd` is SPARQL 1.1 `BOUND` (§17.4.1.1). -/
inductive Cond (Var Term : Type) where
  | bnd (x : Var)
  | eqTerms (c d : Term)
  | eqConst (x : Var) (c : Term)
  | eqVar (x y : Var)
  | neg (R : Cond Var Term)
  | conj (R S : Cond Var Term)
  | disj (R S : Cond Var Term)

/-- `μ ⊨ R` ([SML10] Def. 10). The equalities are false when a variable is unbound. -/
def Cond.sat {Var Term : Type} : Cond Var Term → Mapping Var Term → Prop
  | .bnd x, μ => Bound μ x
  | .eqTerms c d, _ => c = d
  | .eqConst x c, μ => μ x = some c
  | .eqVar x y, μ => ∃ a, μ x = some a ∧ μ y = some a
  | .neg R, μ => ¬ R.sat μ
  | .conj R S, μ => R.sat μ ∧ S.sat μ
  | .disj R S, μ => R.sat μ ∨ S.sat μ

/-- `vars(R)`: the variables occurring in `R`. -/
def Cond.vars {Var Term : Type} : Cond Var Term → Var → Prop
  | .bnd x => fun y => y = x
  | .eqTerms _ _ => fun _ => False
  | .eqConst x _ => fun y => y = x
  | .eqVar x z => fun y => y = x ∨ y = z
  | .neg R => R.vars
  | .conj R S => fun y => R.vars y ∨ S.vars y
  | .disj R S => fun y => R.vars y ∨ S.vars y

/-- `σ_R(Ω) := {μ ∈ Ω | μ ⊨ R}` (SPARQL 1.1 `Filter`). -/
def mSelect {Var Term : Type} (R : Cond Var Term) (Ω : MappingSet Var Term) :
    MappingSet Var Term :=
  fun μ => Ω μ ∧ R.sat μ

/-! ## Triple patterns and documents ([SML10] §2; [SPARQL11] §18.1.5) -/

/-- A triple pattern `(s, p, o)`. Each position holds a variable (`.inl`) or a term (`.inr`). -/
structure TriplePattern (Var Term : Type) where
  s : Var ⊕ Term
  p : Var ⊕ Term
  o : Var ⊕ Term

/-- An RDF document `D` is a set of triples. -/
abbrev Document (Term : Type) := Term → Term → Term → Prop

/-- `vars(t)`. -/
def TriplePattern.vars {Var Term : Type} (t : TriplePattern Var Term) : Var → Prop :=
  fun x => t.s = .inl x ∨ t.p = .inl x ∨ t.o = .inl x

/-- The value of a triple-pattern position under `μ`. -/
def posVal {Var Term : Type} (μ : Mapping Var Term) : Var ⊕ Term → Option Term
  | .inl x => μ x
  | .inr c => some c

/-- `⟦t⟧_D := {μ | dom(μ) = vars(t) and μ(t) ∈ D}` ([SML10] Def. 4). -/
def TriplePattern.eval {Var Term : Type} (t : TriplePattern Var Term) (D : Document Term) :
    MappingSet Var Term :=
  fun μ => (∀ x, Bound μ x ↔ t.vars x) ∧
    ∃ a b c, posVal μ t.s = some a ∧ posVal μ t.p = some b ∧ posVal μ t.o = some c ∧ D a b c

/-! ## Algebra expressions ([SML10] §4.1, fragment 𝒜) -/

/-- SPARQL set algebra expressions, the paper's fragment 𝒜: triple patterns combined with
`∪`, `⋈`, `\`, `⟕`, `σ` and `π`. -/
inductive Alg (Var Term : Type) where
  | tp (t : TriplePattern Var Term)
  | union (A B : Alg Var Term)
  | join (A B : Alg Var Term)
  | diff (A B : Alg Var Term)
  | leftJoin (A B : Alg Var Term)
  | filter (R : Cond Var Term) (A : Alg Var Term)
  | proj (S : Var → Prop) (A : Alg Var Term)

/-- The semantics `⟦A⟧_D` of an expression on document `D` ([SML10] Def. 4). -/
noncomputable def Alg.eval {Var Term : Type} (D : Document Term) :
    Alg Var Term → MappingSet Var Term
  | .tp t => t.eval D
  | .union A B => mUnion (A.eval D) (B.eval D)
  | .join A B => mJoin (A.eval D) (B.eval D)
  | .diff A B => mDiff (A.eval D) (B.eval D)
  | .leftJoin A B => mLeftJoin (A.eval D) (B.eval D)
  | .filter R A => mSelect R (A.eval D)
  | .proj S A => mProject S (A.eval D)

/-! ## Variable functions -/

/-- `vars(A)`: all variables that occur in `A`, syntactically. -/
def Alg.vars {Var Term : Type} : Alg Var Term → Var → Prop
  | .tp t => t.vars
  | .union A B => fun x => A.vars x ∨ B.vars x
  | .join A B => fun x => A.vars x ∨ B.vars x
  | .diff A B => fun x => A.vars x ∨ B.vars x
  | .leftJoin A B => fun x => A.vars x ∨ B.vars x
  | .filter _ A => A.vars
  | .proj S A => fun x => S x ∧ A.vars x

/-- `cVars(A)`, the *certain* variables: bound in every result mapping of `A`
([SML10] Def. 6, Prop. 1). The case for `⟕` follows from `A₁ ⟕ A₂ = (A₁ ⋈ A₂) ∪ (A₁ \ A₂)`:
`(cVars A₁ ∪ cVars A₂) ∩ cVars A₁ = cVars A₁`. This is the `safeVars` of [SML08] Def. 5. -/
def Alg.cVars {Var Term : Type} : Alg Var Term → Var → Prop
  | .tp t => t.vars
  | .union A B => fun x => A.cVars x ∧ B.cVars x
  | .join A B => fun x => A.cVars x ∨ B.cVars x
  | .diff A _ => A.cVars
  | .leftJoin A _ => A.cVars
  | .filter _ A => A.cVars
  | .proj S A => fun x => A.cVars x ∧ S x

/-- `pVars(A)`, the *possible* variables: every variable that can be bound in a result
mapping of `A` is in this set ([SML10] Def. 17, Prop. 2). The case for `⟕` follows from its
definition: `(pVars A₁ ∪ pVars A₂) ∪ pVars A₁`. -/
def Alg.pVars {Var Term : Type} : Alg Var Term → Var → Prop
  | .tp t => t.vars
  | .union A B => fun x => A.pVars x ∨ B.pVars x
  | .join A B => fun x => A.pVars x ∨ B.pVars x
  | .diff A _ => A.pVars
  | .leftJoin A B => fun x => A.pVars x ∨ B.pVars x
  | .filter _ A => A.pVars
  | .proj S A => fun x => A.pVars x ∧ S x

/-! ## The incompatibility property and fragment 𝒜̃ ([SML10] Defs. 7–8) -/

/-- A mapping set has the incompatibility property if any two distinct mappings in it are
incompatible. Equivalently, any two compatible mappings in it are equal. -/
def IncompatibilityProperty {Var Term : Type} (Ω : MappingSet Var Term) : Prop :=
  ∀ μ ν, Ω μ → Ω ν → Compatible μ ν → μ = ν

/-- [SML10] Def. 7: `A` has the incompatibility property on every document. -/
def Alg.HasIncompatibilityProperty {Var Term : Type} (A : Alg Var Term) : Prop :=
  ∀ D, IncompatibilityProperty (A.eval D)

/-- Fragment 𝒜̃ ⊂ 𝒜 ([SML10] Def. 8). Every 𝒜̃ expression has the incompatibility
property (Lemma 2, `Alg.IsTilde.incompatibility` in `Properties.lean`). -/
inductive Alg.IsTilde {Var Term : Type} : Alg Var Term → Prop
  | tp (t : TriplePattern Var Term) : Alg.IsTilde (.tp t)
  | join {A B : Alg Var Term} : A.IsTilde → B.IsTilde → Alg.IsTilde (.join A B)
  | diff {A B : Alg Var Term} : A.IsTilde → B.IsTilde → Alg.IsTilde (.diff A B)
  | leftJoin {A B : Alg Var Term} : A.IsTilde → B.IsTilde → Alg.IsTilde (.leftJoin A B)
  | filter (R : Cond Var Term) {A : Alg Var Term} : A.IsTilde → Alg.IsTilde (.filter R A)
  /-- `π_S(Ã)` with `S ⊇ pVars(Ã)` or `S ⊆ cVars(Ã)`. -/
  | proj {S : Var → Prop} {A : Alg Var Term} : A.IsTilde →
      ((∀ x, A.pVars x → S x) ∨ (∀ x, S x → A.cVars x)) → Alg.IsTilde (.proj S A)
  /-- `Ã₁ ∪ Ã₂` with `pVars(Ã₁) = cVars(Ã₁) = pVars(Ã₂) = cVars(Ã₂)`. -/
  | union {A B : Alg Var Term} : A.IsTilde → B.IsTilde →
      (∀ x, A.pVars x ↔ A.cVars x) → (∀ x, A.cVars x ↔ B.pVars x) →
      (∀ x, B.pVars x ↔ B.cVars x) → Alg.IsTilde (.union A B)

/-- The fragment 𝒜⁻ of [SML08], built from triple patterns with `⋈`, `\`, `⟕`, `σ`.
It is contained in 𝒜̃ (`Alg.IsMinus.isTilde`) and is kept only so that `Figure1.lean`
can be stated as in [SML08]. -/
inductive Alg.IsMinus {Var Term : Type} : Alg Var Term → Prop
  | tp (t : TriplePattern Var Term) : Alg.IsMinus (.tp t)
  | join (A B : Alg Var Term) : Alg.IsMinus A → Alg.IsMinus B → Alg.IsMinus (.join A B)
  | diff (A B : Alg Var Term) : Alg.IsMinus A → Alg.IsMinus B → Alg.IsMinus (.diff A B)
  | leftJoin (A B : Alg Var Term) : Alg.IsMinus A → Alg.IsMinus B →
      Alg.IsMinus (.leftJoin A B)
  | filter (R : Cond Var Term) (A : Alg Var Term) : Alg.IsMinus A →
      Alg.IsMinus (.filter R A)

/-! ## Equivalence ([SML10] §4.1: "`A ≡ B` if `A` is equivalent to `B` on every document") -/

/-- `A ≡ B`: `A` and `B` have the same result on every document. -/
def Alg.Equiv {Var Term : Type} (A B : Alg Var Term) : Prop :=
  ∀ D, A.eval D = B.eval D

@[inherit_doc] scoped infix:50 " ≡ " => Alg.Equiv

/-- `A ≡ ∅`: `A` has an empty result on every document. -/
def Alg.EquivEmpty {Var Term : Type} (A : Alg Var Term) : Prop :=
  ∀ D, A.eval D = mEmpty

@[inherit_doc] scoped postfix:50 " ≡∅" => Alg.EquivEmpty

/-! ## Substitution of a variable in triple patterns ([SML10] Lemma 4) -/

/-- Replace variable `x` by `v` (a variable or a term) in one position. -/
def substPos {Var Term : Type} [DecidableEq Var] (x : Var) (v : Var ⊕ Term) :
    Var ⊕ Term → Var ⊕ Term
  | .inl z => if z = x then v else .inl z
  | .inr c => .inr c

/-- Replace variable `x` by `v` in a triple pattern. -/
def TriplePattern.subst {Var Term : Type} [DecidableEq Var] (x : Var) (v : Var ⊕ Term)
    (t : TriplePattern Var Term) : TriplePattern Var Term :=
  ⟨substPos x v t.s, substPos x v t.p, substPos x v t.o⟩

/-- Expressions built only from triple patterns, `⋈` and `∪`, the class Lemma 4 applies to. -/
inductive Alg.IsJoinUnion {Var Term : Type} : Alg Var Term → Prop
  | tp (t : TriplePattern Var Term) : Alg.IsJoinUnion (.tp t)
  | join {A B : Alg Var Term} : A.IsJoinUnion → B.IsJoinUnion → Alg.IsJoinUnion (.join A B)
  | union {A B : Alg Var Term} : A.IsJoinUnion → B.IsJoinUnion → Alg.IsJoinUnion (.union A B)

/-- `A^v_{?x}`: replace `?x` by `v` in every triple pattern of `A`. Lemma 4 uses this only
on `IsJoinUnion` expressions. Filter conditions and projection sets are left unchanged. -/
def Alg.subst {Var Term : Type} [DecidableEq Var] (x : Var) (v : Var ⊕ Term) :
    Alg Var Term → Alg Var Term
  | .tp t => .tp (t.subst x v)
  | .union A B => .union (A.subst x v) (B.subst x v)
  | .join A B => .join (A.subst x v) (B.subst x v)
  | .diff A B => .diff (A.subst x v) (B.subst x v)
  | .leftJoin A B => .leftJoin (A.subst x v) (B.subst x v)
  | .filter R A => .filter R (A.subst x v)
  | .proj S A => .proj S (A.subst x v)

end SparqlAlgebra
