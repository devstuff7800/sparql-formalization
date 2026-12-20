# Fact-check of the formalization and its assumptions against SPARQL 1.1

This file checks the optimizer's model (`SparqlAlgebraFormalization/Optimizer/Semantics.lean`)
and the assumptions made by the glue (`rust/optimizer/src/lib.rs`) against the text of
*SPARQL 1.1 Query Language* (W3C Recommendation, 21 March 2013).

**Source of the quotes.** `www.w3.org` cannot be reached from the environment this was
written in. The text was taken from the W3C repository `w3c/sparql-query`, commit `0b15245`
(2023-01-22, "Add sparql-query conversion to reSpec"), which holds the SPARQL 1.1
Recommendation converted to ReSpec before any SPARQL 1.2 change. The section *numbers* are
not in that source, so sections are named by title (with the Recommendation's number where
it is unambiguous). Re-check the quotes against <https://www.w3.org/TR/sparql11-query/>
before citing them elsewhere. Where the SPARQL 1.2 draft is mentioned, the source is the
same repository's `main` branch (December 2026).

Summary:

| # | Item | Verdict |
|---|------|---------|
| 1 | `Filter`, `Join`, `Union`, `Minus`, `Extend`, `Project` | match (set semantics) |
| 2 | `LeftJoin` when the condition raises an error | **differs from the 1.1 text**; matches the SPARQL 1.2 draft and `spareval` |
| 3 | `Distinct` as the identity | correct only under set semantics, as documented |
| 4 | Multiplicities (bag semantics) | not modelled; the 1.1 algebra is on multisets |
| 5 | Possible/certain variables (`pv`, `cv`) vs. in-scope variables | consistent |
| 6 | Black-box variable lists (`VALUES`, paths, `GRAPH`, `GROUP`) | correct as computed by the glue |
| 7 | ORDER BY as an always-true filter | sound for multisets; order is a separate issue ([decision 01](decisions/01-order-and-slice.md)) |
| 8 | Non-deterministic functions | `RAND`, `UUID`, `STRUUID`, `BNODE` correctly excluded; `NOW` correctly allowed |
| 9 | Blank nodes as hidden variables, label scoping | correct; constrains how the output is printed |
| 10 | `EXISTS` | to be excluded ([decision 02](decisions/02-expressions-no-exists.md)) |
| 11 | `CONSTRUCT` / `ASK` mode selection | correct |
| 12 | Two-valued filters of `Alg` (README "Differences") | irrelevant to the optimizer, which treats conditions as opaque |

## 1. Operators that match

From §18.5 "SPARQL Algebra":

> Filter(expr, Ω, D(G)) = { μ | μ in Ω and expr(μ) is an expression that has an effective
> boolean value of true }

`mFilter` keeps μ iff `I.test e μ`, documented as "the effective boolean value … is true". A
condition that raises an error removes the solution, as in §17.2 "Filter Evaluation"
("Any expression other than logical-or (||) or logical-and (&&) that encounters an error
will produce that error"). Matches.

> Minus(Ω1, Ω2) = { μ | μ in Ω1 . ∀ μ' in Ω2, either μ and μ' are not compatible or dom(μ)
> and dom(μ') are disjoint }

`mMinus` keeps μ iff for every compatible ν some variable is bound in both. Matches.

> Extend(μ, var, expr) = μ ∪ { (var,value) | var not in dom(μ) and value = expr(μ) }
> Extend(μ, var, expr) = μ if var not in dom(μ) and expr(μ) is an error
> Extend is undefined when var in dom(μ).

`extendMap` leaves μ unchanged on an error. When `var` is already bound it also leaves μ
unchanged, where the spec says "undefined". The parser rejects such queries (§18.2.1:
"BIND (expr AS v) requires that the variable v is not in-scope from the preceeding elements
in the group graph pattern"). The optimizer never puts a `BIND` under a pattern that binds
its variable: when it removes a projection it keeps every variable that the context needs
(`Extend` adds its variable to the needed variables). So the extra case is never reached.
Matches.

`Join`, `Union` and `Project` match on the set of solutions; their multiplicities are item 4.

## 2. `LeftJoin` when the condition raises an error (differs from 1.1)

The SPARQL 1.1 text:

> Diff(Ω1, Ω2, expr) = { μ | μ in Ω1 such that ∀ μ′ in Ω2, either μ and μ′ are not
> compatible or μ and μ' are compatible and expr(merge(μ, μ')) has an effective boolean
> value of false }
>
> LeftJoin(Ω1, Ω2, expr) = Filter(expr, Join(Ω1, Ω2)) ∪ Diff(Ω1, Ω2, expr)

An error is not "an effective boolean value of false". Read literally, a μ1 whose only
compatible partners make `expr` raise an error is in neither part, so it disappears from
the result of the `OPTIONAL`.

`mLeftJoinP` keeps such a μ1: its second part is `∀ b, Ω₂ b → Compatible μ b → ¬ P (merge μ b)`,
and `P` is "is true", so an error counts as "not true".

The SPARQL 1.2 draft changes `Diff` in the same way (commit `c8deb22`, 2025-09-25,
"improves definitions of all algebra operators that involve expressions"):

> μ and μ' are compatible and expr(merge(μ, μ'), D, G) is an error, or
> μ and μ' are compatible and expr(merge(μ, μ'), D, G) is an RDF term t for which EBV(t) is
> not "true"^^xsd:boolean.

**Why it matters.** Dropping `A OPTIONAL { B FILTER(e) }` to `A` is only correct with the
1.2 reading. With the literal 1.1 reading, the original query can lose μ1 and the optimized
one keeps it.

**What `spareval` does.** It follows the 1.2 reading. On the dataset
`:a :p :b . :a :q "x" .`:

```sparql
SELECT DISTINCT ?s WHERE { ?s :p ?o OPTIONAL { ?s :q ?v FILTER(?v + 1 > 0) } }
```

returns `?s = :a` both before and after optimization (`"x" + 1` is a type error). The
literal 1.1 reading gives no solution for the original query.

**Recommendation.** Keep the model (it is what engines implement and what 1.2 says), but
document it as the SPARQL 1.2 / errata reading. The docstring of `mLeftJoinP` and the table
in `Semantics.lean` currently call it "SPARQL 1.1 `LeftJoin`", which is not accurate for this
case. If strict 1.1 conformance is ever required, the drop rule would have to be restricted
to `OPTIONAL`s without a condition.

## 3. `Distinct`

> card[Distinct(Ψ)](μ) = 1

The identity on sets of solutions. The model is set-based, so this is correct there. In the
bag mode, the core does not remove a `DISTINCT` (`Pat.Distinct` in bag mode is kept and its
inside switched to set mode), which agrees with this definition.

## 4. Multiplicities

Every operator in §18.5 is defined on multisets, with an explicit cardinality, e.g.

> card[Join(Ω1, Ω2)](μ) = … sum over (μ1, μ2), card[Ω1](μ1)*card[Ω2](μ2)
>
> card[Project(Ψ, PV)](μ) = card[Ψ](μ)

The second line, read with the definition of `Project` (`[ Proj(Ψ[μ], PV) | μ in Ψ ]`, one
output per input), says that projection does not merge duplicates. Removing a projection or
an unused `BIND` therefore keeps multiplicities, as the README argues, but this is not
formalized. It is Phase 1 of the plan.

## 5. Possible variables and in-scope variables

§18.2.1 "Variable Scope":

> We define a variable to be in-scope if there is a way for a variable to be in the domain
> of a solution mapping at that point in the execution of the SPARQL algebra for the query.
>
> Note that a subquery with a projection can hide variables; use of a variable in FILTER,
> or in MINUS does not cause a variable to be in-scope outside of those forms.

`Pat.pv` follows this: `minus A B ↦ pv A`, `filter e A ↦ pv A`, `proj S A ↦ pv A ∩ S`,
`extend v e A ↦ v :: pv A`. One difference: the table also says

> SELECT .. v .. { P } — v is in-scope

that is, a projected variable is in scope even if `P` never binds it. `pv` is smaller
(`pv A ∩ S`). That is fine: `pv` is used as an over-approximation of the variables that are
actually bound (`Pat.eval_pv`), and a variable that `P` never binds is never bound.

The glue uses spargebra's `on_in_scope_variable` for black boxes. That is exactly the
definition above, and it over-approximates the bound variables, which is what
`Interp.LeafOK` requires of `pv`.

## 6. Variable lists of black boxes

* **`VALUES`.** Certain variables are those with a value in every row. A row with `UNDEF`
  leaves the variable unbound, so this is right. With no rows at all every variable is
  vacuously certain, which is right because there is no solution.
* **Property paths.** The glue says a path always binds its subject and object variables.
  The ALP-based definitions in §18.4 bind both, including for zero-length matches, e.g.
  `eval(Path(vx:var, ZeroOrMorePath(path), vy:var)) = { { (vx, t), (vy, n) } | t in nodes(G),
  (vy, n) in eval(Path(t, ZeroOrMorePath(path), vy)) }`, and the negated property set
  `eval(Path(x, NPS(S), y)) = { μ | ∃ triple(μ'(μ,x), p, μ'(μ,y)) in G, … }` binds every
  variable among `x` and `y`. Correct.
* **`GRAPH ?g { P }`.** §18.6 evaluates it as a union over the named graphs of
  `Join( eval(D(D[i]), P) , Ω(?var->i) )`, so `?g` is bound in every solution. Correct.
* **`GROUP BY`.** The glue declares no certain variable. Correct and necessary: a group key
  may be unbound, and an aggregate that raises an error leaves its variable unbound. The
  §11 "Aggregate Example (with errors)" says the bindings are removed "as the evaluation of
  Avg({1, _:b2, 3, 4}), and (_:b2 + 4) / 2 is an error, removing the bindings from the
  solution."

## 7. ORDER BY

`OrderBy` is defined on sequences, and a subquery's result is turned back into a multiset:

> The result is ToMultiset(Translate(SubSelect))
>
> ToMultiset turns a sequence into a multiset with the same elements and cardinality as
> the sequence. The order of the sequence has no effect on the resulting multiset

So an `ORDER BY` in a subquery has no effect on the multiset of solutions, and treating it
as an always-true filter is sound for multisets. It only matters together with `LIMIT` /
`OFFSET`, which are black boxes, and for the order of the final result. Order is not always
defined (§15.1 "ORDER BY": "SPARQL does not define a total ordering of all possible RDF
terms", and "The relative order of two solutions is undefined if no order expression
evaluated for the two solutions produces distinct RDF terms."). See
[decision 01](decisions/01-order-and-slice.md).

## 8. Non-deterministic functions

* `RAND()`: "Different numbers can be produced every time this function is invoked."
* `UUID()`: "Each call of UUID() returns a different UUID."
* `STRUUID()`: the string form of the same.
* `BNODE()`: "constructs a blank node that is distinct from all blank nodes in the dataset
  being queried and distinct from all blank nodes created by calls to this constructor for
  other query solutions."
* `NOW()`: "All calls to this function in any one query execution must return the same
  value."

The glue excludes exactly the first four. `NOW()` is constant within one execution, so its
value depends on no variable, and `Interp.ExprOK` holds for it. Correct.

## 9. Blank nodes in patterns

§4.1.4:

> The same blank node label cannot be used in two different basic graph patterns in the
> same query.

and §19.6:

> Blank node labels are scoped to the SPARQL Request String in which they occur.

Blank nodes of a basic graph pattern behave as variables that are not part of the
solution, which is how the glue models them (a projection on the pattern's variables).
The label rule constrains the **output**: when the optimizer merges basic graph patterns,
different blank nodes must get different labels, and two basic graph patterns must not
share a label. The current glue renames on a clash (`blank_labels`). The plan replaces this
with one label per internal id, which satisfies the rule by construction.

## 10. `EXISTS`

> substitute(pattern, μ) = the pattern formed by replacing every occurrence of a variable v
> in pattern by μ(v) for each v in dom(μ)
>
> The value exists(P), given D(G) is true if and only if eval(D(G), substitute(P, μ)) is a
> non-empty sequence.

Substituting a term for a variable that occurs, e.g., in a sub-`SELECT`'s projection, a
`BIND` target or a `VALUES` header does not produce a valid pattern, and engines resolve
this differently. The SPARQL 1.2 work is still revising it (branch `afs/scope-exists` in
`w3c/sparql-query`). The glue currently gives `EXISTS { P }` the variables of `P` as reads.
Per the decision in [02](decisions/02-expressions-no-exists.md), queries with
`EXISTS`/`NOT EXISTS` will not be optimized at all.

## 11. `CONSTRUCT` and `ASK`

* `CONSTRUCT` returns an RDF graph, a set of triples. Blank nodes in the template are
  instantiated afresh for each solution, so their number depends on the multiplicity of
  solutions. The glue uses set mode only when the template has no blank nodes. Correct.
* `ASK` returns whether there is a solution, so set mode with no needed variable is correct.
* `ORDER BY` has no effect on `CONSTRUCT`: "Using ORDER BY on a solution sequence for a
  CONSTRUCT or DESCRIBE query has no direct effect because only SELECT returns a sequence of
  results."

## 12. Two-valued filters of `Alg`

The README notes that `Alg`'s filters are two-valued ([SML10] Def. 10), unlike §17.2. The
optimizer does not use `Alg`'s filter conditions: its conditions are opaque predicates
(`Interp.test`), and `mFilter` drops errors, as SPARQL does. Correct.
