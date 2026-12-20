# Decision 02: how expressions are mirrored, and `EXISTS`

## `EXISTS` / `NOT EXISTS`: not handled

**Decision (from review):** a query that contains `EXISTS` or `NOT EXISTS` anywhere is
returned unchanged, like a query with `RAND()`.

Why: SPARQL 1.1 defines `EXISTS` by substitution (§18.6):

> substitute(pattern, μ) = the pattern formed by replacing every occurrence of a variable v
> in pattern by μ(v) for each v in dom(μ)
>
> The value exists(P), given D(G) is true if and only if eval(D(G), substitute(P, μ)) is a
> non-empty sequence.

Replacing a variable by a term inside a sub-`SELECT` projection, a `BIND` target, a
`VALUES` header or a `MINUS` does not give a well-formed pattern, and engines resolve these
cases differently. SPARQL 1.2 is still revising the definition (branch `afs/scope-exists`
of `w3c/sparql-query`). Any claim about what an `EXISTS` reads, or about optimizing inside
it, would be a claim about one engine's interpretation.

Where `EXISTS` can occur, all of which must be checked:
- `FILTER`, including `HAVING` (a filter over a group);
- the condition of an `OPTIONAL`;
- `BIND` and `SELECT (expr AS ?v)`, which are both `Extend`;
- `ORDER BY` keys;
- aggregate arguments;
- `GROUP BY (expr AS ?v)`, which spargebra's parser turns into an `Extend` under the
  `Group`.

**Implementation.** The core does the check, in a verified function on the mirror, like the
non-determinism check. The mirror `Expression` has **no `Exists` variant**: `to_mirror`
returns `None` when it meets one. That has a structural benefit: without `EXISTS`, an
expression no longer contains a graph pattern, so the mirror has no mutual recursion
between `GraphPattern` and `Expression`. Proofs are simpler, and the Aeneas spike has one
risk less.

**Change to the current glue.** Today `expression_vars` gives `EXISTS { P }` the variables
of `P` as reads, and `walk_pattern` optimizes around it. Phase 0 should switch this to the
bail-out, so the behaviour matches the plan before the mirror exists.

**Cost.** `FILTER NOT EXISTS` is common. These queries will not be optimized at all. If
this turns out to matter, a later, separate decision could treat an `EXISTS` as an opaque
condition that reads every variable of its pattern, without optimizing inside it. That is
true under the substitution reading, but it is still an assumption about engines. It is
out of scope for now.

## How much of `Expression` to mirror

The core needs two facts about an expression:
- the variables it reads, for the needed variables and for the `Pat.WF` locality
  condition;
- whether it calls a non-deterministic function.

### Option A: full mirror of spargebra's `Expression`

One variant per spargebra variant (`Or`, `And`, `Equal`, …, `FunctionCall(Function, …)` with
all of `Function`). Faithful, but large (about 25 variants and 60 functions), and every
variant needs a case in every proof.

### Option B: compact mirror (recommended)

```rust
enum Expression {
    Var(u32),                    // ?v
    Bound(u32),                  // BOUND(?v)
    Const(u32),                  // IRI or literal
    Op(OpId, ExprList),          // every other operator and function
}
enum OpId { Det(u32), Rand, Uuid, StrUuid, BNode }
```

The glue maps each spargebra operator and function to an `OpId::Det(id)` through a table,
and the round-trip check covers that table.

This is enough for a faithful semantics, because of §17.2 "Filter Evaluation":

> Apart from BOUND, COALESCE, NOT EXISTS and EXISTS, all functions and operators operate on
> RDF Terms and will produce a type error if any arguments are unbound.

and the truth tables for `||` and `&&` given there. So every operator other than `BOUND`
and `EXISTS` is a function of the *results* of its arguments (a term or an error). That
includes `COALESCE`, `IF`, `||`, `&&` and `IN`, which inspect errors but nothing else.
`BOUND` has its own variant, and `EXISTS` is gone. In Lean, an expression evaluates
compositionally:

    eval (Op f args) μ = I.op f (args.map (eval · μ))    -- I.op f : List (Option Term) → Option Term

Locality ("the value depends only on the variables the expression reads") then becomes a
**theorem**, by induction, instead of the `Interp.ExprOK` assumption. `NOW()` is an
`Op` with no argument. Its value is fixed for one execution ("All calls to this function in
any one query execution must return the same value"), which fits an interpretation `I`
fixed per execution. The non-deterministic functions are excluded by a precondition on `I`
that the core checks.

### Option C: keep expressions opaque (as today)

The glue computes `reads`, and locality stays an assumption. This is the least work, but
the variable computation stays unverified, which is what the plan is trying to remove.

### Recommendation

Option B, without `EXISTS`. It also keeps the mirror small enough that the conversion
stays easy to check by eye.
