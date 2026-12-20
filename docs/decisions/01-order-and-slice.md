# Decision 01: order, `LIMIT`/`OFFSET` and other order-dependent operators

## The problem

The SPARQL algebra works on multisets of solutions, except for the solution modifiers,
which work on sequences (§18.5 "SPARQL Algebra"):

> ToList(Ω) = a sequence of mappings μ in Ω in any order, with card[Ω](μ) occurrences of μ
>
> Slice(Ψ, start, length)[i] = Ψ[start+i] for i = 0 to (length-1)
>
> card[Reduced(Ψ)](μ) is between 1 and card[Ψ](μ)

Order is not always defined, even with `ORDER BY` (§15.1 "ORDER BY"):

> SPARQL does not define a total ordering of all possible RDF terms.
>
> The relative order of two solutions is undefined if no order expression evaluated for
> the two solutions produces distinct RDF terms.

and §15.4 "OFFSET":

> Using LIMIT and OFFSET to select different subsets of the query solutions will not be
> useful unless the order is made predictable by using ORDER BY.

So the **original** query already has several correct answers when it uses one of:
- `LIMIT`/`OFFSET` without a total order;
- `REDUCED`;
- the aggregates `SAMPLE` ("returns an arbitrary value") or `GROUP_CONCAT` (the order of the
  definition `GroupConcat(S, sep) = CONCAT(S0, sep, GroupConcat(S1..n-1, sep))` indexes
  the elements of a multiset, whose order is not specified).

The same applies to the order of a `SELECT` result whose `ORDER BY` has ties or is absent.

Your concern is right: the optimized query can return a **different** one of those correct
answers than the engine returned for the original query. A `LIMIT 5` without
`ORDER BY` may return five other rows, because the optimized pattern leads the engine to a
different evaluation plan. No proof can rule that out, because the spec allows both answers.
The engine's own optimizer has the same freedom: the same query can give different rows
after an index or a data change.

## What the optimizer actually does with these operators

It never rewrites them. `Slice`, `Reduced` and `Group` are black boxes. Their inner pattern
is optimized with `opt_full` in bag mode, which (once Phase 1 is proved) gives exactly the
same **multiset** of solutions. `ORDER BY` stays where it is, with the same keys. So every
order-dependent operator receives an input that is equal, as a multiset, to its input in
the original query.

## Options

### A. Order-dependent operators are functions of a multiset into a *set of possible results* (recommended)

In the Lean semantics of the mirror, the value of `Slice`, `Reduced`, `OrderBy` and
aggregates over a group is a set of possible outputs (or, for aggregates, an opaque
relation). It depends only on the input multiset (and the keys, start and length):

* `Slice(start, length)` over `ToList(Ω)`: the sub-multisets obtained by taking the
  elements `start … start+length-1` of some ordering of Ω.
* `OrderBy(keys)`: the orderings of Ω that agree with the order the keys induce, which is a
  preorder, partial for incomparable terms. Opaque comparator per key id.
* `Reduced`: every Ω' with `1 ≤ card[Ω'](μ) ≤ card[Ω](μ)` for μ in Ω.
* Aggregates: opaque relations on multisets (`SAMPLE`, `GROUP_CONCAT`).

The whole query then evaluates to a set of possible results. The theorem is **equality of
these sets**: the optimized query can give exactly the answers that the original query can
give. Equality, not just inclusion, holds because the optimizer only replaces the input of
these operators by a multiset-equal one.

* The proof obligation for the optimizer is a congruence lemma: equal multisets give equal
  sets of possible results. It is easy, because the operators are defined through the
  multiset only.
* The comparator stays opaque. Nothing about the actual SPARQL ordering of RDF terms has to
  be formalized.
* What it cannot say: that the engine returns the *same* answer before and after. That is
  not a property of the query, and nothing can guarantee it.

### B. Sequence semantics everywhere

Evaluate every pattern to a list and track order through every operator. This is much more
work: every lemma about `Join`, `LeftJoin` and so on would be about permutations. It gains
nothing, because §18.5 says `ToList` may produce "any order", so the order inside a pattern
is not observable.

### C. Do not optimize inside order-dependent operators

Leave the inner pattern of `Slice`, `Reduced` and `Group` untouched, as a `Leaf` with no
recursive optimization. The original text inside them is then preserved, so an engine that
is deterministic for a fixed query text returns the same rows there as before.

This is a weaker guarantee than it looks. It still does not make the answer unique, and
the optimizer can change patterns *around* the `LIMIT` subquery, which can change the
engine's plan for it too. It also loses optimizations inside subqueries with `LIMIT`, which
are common.

## Recommendation

* Use A in the Lean semantics.
* Offer C as an **option** (`Options::preserve_order_dependent`, off by default) for users
  who rely on an engine's behaviour for unordered `LIMIT`.
* State the guarantee in the README: "for every dataset, the optimized query has the same
  set of correct answers as the original; when the original query has several correct
  answers (unordered `LIMIT`/`OFFSET`, ties in `ORDER BY`, `REDUCED`, `SAMPLE`,
  `GROUP_CONCAT`), the engine may return a different one of them."

## Edge cases to keep in mind

* **The top-level `ORDER BY` of a `SELECT`** is part of the result. Under A, the result is a
  set of possible sequences, and equality of these sets covers it.
* **`ORDER BY` in a subquery without `LIMIT`** has no effect (`ToMultiSet`, see the
  spec check, item 7). The optimizer may currently keep or move it. Under A it is an
  identity on multisets, so either is correct.
* **`GROUP BY` keys and aggregate variables** are only *possible* variables of the group
  (an unbound key, or an aggregate error), never certain ones. The glue already declares
  none.
