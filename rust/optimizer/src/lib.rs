//! SPARQL query optimizer with a formally verified core.
//!
//! This crate reimplements the optimizations of `query-util.ts` of
//! [multicardinal-table](https://github.com/LUMII-Syslab/multicardinal-table) on the SPARQL
//! algebra of [`spargebra`]:
//!
//! * dropping `OPTIONAL`s whose result is never used,
//! * flattening subqueries (removing projections that hide nothing that is used),
//! * removing `DISTINCT`s nested in a `DISTINCT` query, and unused `BIND`s.
//!
//! The rewriting itself is done by [`sparql_opt_core::opt`], whose correctness is proved in
//! Lean (see the repository's `README.md`). This crate converts between `spargebra`'s
//! [`GraphPattern`] and the core's [`Pat`], and decides with which needed variables and in
//! which mode (set or bag semantics) the core is called.
//!
//! # Set and bag semantics
//!
//! The Lean proofs are about set semantics. Dropping an `OPTIONAL` can change how often a
//! result appears, so it is only done where duplicates do not matter: under a `DISTINCT`,
//! in an `ASK` query, in a `CONSTRUCT` query without blank nodes in its template, or
//! everywhere if [`Options::set_semantics`] is set. Elsewhere the core runs in "bag" mode,
//! in which it only flattens subqueries and drops unused `BIND`s, rewrites that keep
//! multiplicities.

use spargebra::algebra::{Expression, Function, GraphPattern, OrderExpression};
use spargebra::term::{BlankNode, NamedNodePattern, TermPattern, TriplePattern, Variable};
use spargebra::Query;
use sparql_opt_core::{self as core, Expr, PTerm, Pat, Triple, VarList};
use std::cell::RefCell;
use std::collections::{HashMap, HashSet};
use std::rc::Rc;

/// Options of the optimizer.
#[derive(Debug, Clone, Copy, Default)]
pub struct Options {
    /// Treat every query as if duplicate results did not matter (as if it was
    /// `SELECT DISTINCT`). This enables dropping `OPTIONAL`s in all queries. It changes the
    /// number of times a result is returned, so only set it if the caller does not care.
    pub set_semantics: bool,
}

/// Parses `query`, optimizes it and serializes it back.
///
/// The output uses full IRIs (no prefixes). Queries containing `RAND()`, `UUID()`,
/// `STRUUID()`, `BNODE()`, `EXISTS` or `NOT EXISTS` are returned unchanged.
pub fn optimize_str(query: &str, options: Options) -> Result<String, String> {
    let parsed = spargebra::SparqlParser::new()
        .parse_query(query)
        .map_err(|e| e.to_string())?;
    Ok(optimize(parsed, options).to_string())
}

/// Why [`optimize_with_report`] returned a query unchanged.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Fallback {
    /// The query uses `RAND()`, `UUID()`, `STRUUID()`, `BNODE()`, `EXISTS` or `NOT EXISTS`.
    UnsupportedExpression,
    /// `DESCRIBE` queries are not optimized.
    Describe,
    /// spargebra does not print the optimized query faithfully: parsing its printed form
    /// gives a different query. This is a bug of the optimizer's printing workarounds
    /// (`canon_select` and the functions it calls), caught at run time.
    Unprintable,
}

/// The result of [`optimize_with_report`].
#[derive(Debug, Clone)]
pub struct Report {
    /// The optimized query, or the original one if `fallback` is set.
    pub query: Query,
    /// Why the query was returned unchanged, if it was.
    pub fallback: Option<Fallback>,
}

/// Optimizes a parsed query.
pub fn optimize(query: Query, options: Options) -> Query {
    optimize_with_report(query, options).query
}

/// Optimizes a parsed query, and says why it was returned unchanged if it was.
pub fn optimize_with_report(query: Query, options: Options) -> Report {
    let fallback = if has_unsupported_expression(&query) {
        Some(Fallback::UnsupportedExpression)
    } else if matches!(query, Query::Describe { .. }) {
        Some(Fallback::Describe)
    } else {
        None
    };
    if fallback.is_some() {
        return Report { query, fallback };
    }
    let optimized = optimize_unchecked(query.clone(), options);
    if !prints_faithfully(&optimized) {
        return Report {
            query,
            fallback: Some(Fallback::Unprintable),
        };
    }
    Report {
        query: optimized,
        fallback: None,
    }
}

/// Whether parsing the printed form of `query` gives back a query with the same meaning
/// and, for `SELECT`, the same result columns.
///
/// The comparison is structural, after two rewrites that keep the meaning of a pattern,
/// applied to both sides. They undo what spargebra's printer does to patterns that it
/// prints in another, equivalent form:
///
/// * A pattern under a solution modifier (`DISTINCT`, …) without a projection, and the
///   pattern of a `CONSTRUCT` or `ASK` query, are printed as a subquery
///   `{ SELECT … * WHERE { … } }`, so parsing adds a projection on all in-scope variables
///   ([`strip_select_star`]).
/// * `GROUP BY`: each group is printed as a subquery that names its aggregates, so parsing
///   adds a projection and renaming `BIND`s around it, with fresh aggregate variables
///   ([`collapse_printed_group`]).
/// * Joins: the parser groups the elements of a group graph pattern in its own way (e.g. a
///   property path joins the triples next to it first), so joins are compared up to
///   associativity, the empty basic graph pattern as unit, and merging adjacent basic graph
///   patterns ([`flatten_joins`]).
///
/// For `SELECT`, the rewrites are not applied to the projection that defines the result
/// columns, and the columns are compared separately.
fn prints_faithfully(query: &Query) -> bool {
    let Ok(reparsed) = spargebra::SparqlParser::new().parse_query(&query.to_string()) else {
        return false;
    };
    if *query == reparsed {
        return true;
    }
    match (query, &reparsed) {
        (
            Query::Select {
                dataset: d1,
                pattern: p1,
                base_iri: b1,
            },
            Query::Select {
                dataset: d2,
                pattern: p2,
                base_iri: b2,
            },
        ) => {
            d1 == d2
                && b1 == b2
                && select_columns(p1) == select_columns(p2)
                && normalize_select_root(p1.clone()) == normalize_select_root(p2.clone())
        }
        (
            Query::Construct {
                template: t1,
                dataset: d1,
                pattern: p1,
                base_iri: b1,
            },
            Query::Construct {
                template: t2,
                dataset: d2,
                pattern: p2,
                base_iri: b2,
            },
        ) => {
            t1 == t2
                && d1 == d2
                && b1 == b2
                && normalize_printed(p1.clone()) == normalize_printed(p2.clone())
        }
        (
            Query::Ask {
                dataset: d1,
                pattern: p1,
                base_iri: b1,
            },
            Query::Ask {
                dataset: d2,
                pattern: p2,
                base_iri: b2,
            },
        ) => d1 == d2 && b1 == b2 && normalize_printed(p1.clone()) == normalize_printed(p2.clone()),
        _ => false,
    }
}

/// The result columns of a `SELECT` pattern: the variables of its outermost projection,
/// under its solution modifiers.
fn select_columns(p: &GraphPattern) -> Option<&[Variable]> {
    match p {
        GraphPattern::Slice { inner, .. }
        | GraphPattern::Distinct { inner }
        | GraphPattern::Reduced { inner }
        | GraphPattern::OrderBy { inner, .. } => select_columns(inner),
        GraphPattern::Project { variables, .. } => Some(variables),
        _ => None,
    }
}

/// [`normalize_printed`] below the solution modifiers and the outermost projection of a
/// `SELECT` pattern, which are kept as they are.
fn normalize_select_root(p: GraphPattern) -> GraphPattern {
    match p {
        GraphPattern::Slice {
            inner,
            start,
            length,
        } => GraphPattern::Slice {
            inner: Box::new(normalize_select_root(*inner)),
            start,
            length,
        },
        GraphPattern::Distinct { inner } => GraphPattern::Distinct {
            inner: Box::new(normalize_select_root(*inner)),
        },
        GraphPattern::Reduced { inner } => GraphPattern::Reduced {
            inner: Box::new(normalize_select_root(*inner)),
        },
        GraphPattern::OrderBy { inner, expression } => GraphPattern::OrderBy {
            inner: Box::new(normalize_select_root(*inner)),
            expression,
        },
        GraphPattern::Project { inner, variables } => GraphPattern::Project {
            inner: Box::new(normalize_printed(*inner)),
            variables,
        },
        other => normalize_printed(other),
    }
}

/// Rewrites `Project(V, P)` into `P` when `V` is the set of in-scope variables of `P`.
///
/// `π_V(P) = P` in that case, because the in-scope variables include every variable that a
/// solution of `P` can bind (SPARQL 1.1 §18.2.1).
fn strip_select_star(p: GraphPattern) -> GraphPattern {
    match p {
        GraphPattern::Project { inner, variables } => {
            let in_scope: HashSet<Variable> = in_scope_vars(&inner).into_iter().collect();
            let projected: HashSet<Variable> = variables.iter().cloned().collect();
            if in_scope == projected {
                *inner
            } else {
                GraphPattern::Project { inner, variables }
            }
        }
        other => other,
    }
}

/// Applies [`flatten_joins`], [`collapse_printed_group`] and [`strip_select_star`]
/// everywhere in `p`, bottom-up. Expressions are left
/// as they are: they contain no pattern, because queries with `EXISTS` are not optimized.
fn normalize_printed(p: GraphPattern) -> GraphPattern {
    let n = |p: Box<GraphPattern>| Box::new(normalize_printed(*p));
    let p = match p {
        GraphPattern::Join { left, right } => GraphPattern::Join {
            left: n(left),
            right: n(right),
        },
        GraphPattern::LeftJoin {
            left,
            right,
            expression,
        } => GraphPattern::LeftJoin {
            left: n(left),
            right: n(right),
            expression,
        },
        GraphPattern::Union { left, right } => GraphPattern::Union {
            left: n(left),
            right: n(right),
        },
        GraphPattern::Minus { left, right } => GraphPattern::Minus {
            left: n(left),
            right: n(right),
        },
        GraphPattern::Filter { expr, inner } => GraphPattern::Filter {
            expr,
            inner: n(inner),
        },
        GraphPattern::Graph { name, inner } => GraphPattern::Graph {
            name,
            inner: n(inner),
        },
        GraphPattern::Service {
            name,
            inner,
            silent,
        } => GraphPattern::Service {
            name,
            inner: n(inner),
            silent,
        },
        GraphPattern::Extend {
            inner,
            variable,
            expression,
        } => GraphPattern::Extend {
            inner: n(inner),
            variable,
            expression,
        },
        GraphPattern::OrderBy { inner, expression } => GraphPattern::OrderBy {
            inner: n(inner),
            expression,
        },
        GraphPattern::Project { inner, variables } => GraphPattern::Project {
            inner: n(inner),
            variables,
        },
        GraphPattern::Distinct { inner } => GraphPattern::Distinct { inner: n(inner) },
        GraphPattern::Reduced { inner } => GraphPattern::Reduced { inner: n(inner) },
        GraphPattern::Slice {
            inner,
            start,
            length,
        } => GraphPattern::Slice {
            inner: n(inner),
            start,
            length,
        },
        GraphPattern::Group {
            inner,
            variables,
            aggregates,
        } => GraphPattern::Group {
            inner: n(inner),
            variables,
            aggregates,
        },
        // BGPs, paths and VALUES have no subpattern. Patterns of SPARQL extensions
        // (LATERAL) are left as they are.
        other => other,
    };
    strip_select_star(collapse_printed_group(flatten_joins(p)))
}

/// Rewrites a tree of joins into a left-nested join of its operands, without empty basic
/// graph patterns, and with adjacent basic graph patterns merged when they share no blank
/// node.
///
/// This keeps the meaning: join is associative and the empty basic graph pattern, whose
/// only solution is the empty mapping, is its unit (SPARQL 1.1 §18.5 `Join`). Two basic graph
/// patterns without a common blank node match together exactly when each matches, with the
/// product of their numbers of blank node instance mappings as multiplicity (§18.3), which
/// is the multiplicity of their join.
fn flatten_joins(p: GraphPattern) -> GraphPattern {
    fn operands(p: GraphPattern, out: &mut Vec<GraphPattern>) {
        match p {
            GraphPattern::Join { left, right } => {
                operands(*left, out);
                operands(*right, out);
            }
            GraphPattern::Bgp { patterns } if patterns.is_empty() => {}
            other => out.push(other),
        }
    }
    fn blank_nodes(patterns: &[TriplePattern]) -> HashSet<&BlankNode> {
        let mut out = HashSet::new();
        for t in patterns {
            for term in [&t.subject, &t.object] {
                if let TermPattern::BlankNode(b) = term {
                    out.insert(b);
                }
            }
        }
        out
    }
    if !matches!(p, GraphPattern::Join { .. }) {
        return p;
    }
    let mut ops = Vec::new();
    operands(p, &mut ops);
    let mut merged: Vec<GraphPattern> = Vec::new();
    for op in ops {
        if let (Some(GraphPattern::Bgp { patterns: a }), GraphPattern::Bgp { patterns: b }) =
            (merged.last_mut(), &op)
        {
            if blank_nodes(a).is_disjoint(&blank_nodes(b)) {
                a.extend(b.iter().cloned());
                continue;
            }
        }
        merged.push(op);
    }
    let mut iter = merged.into_iter();
    let Some(first) = iter.next() else {
        return GraphPattern::Bgp {
            patterns: Vec::new(),
        };
    };
    iter.fold(first, |left, right| GraphPattern::Join {
        left: Box::new(left),
        right: Box::new(right),
    })
}

/// Rewrites `Project(V, Extend(w₁, ?u₁, … Extend(wₙ, ?uₙ, Group(P, K, [(u₁, a₁), …])) …))`
/// into `Group(P, K, [(w₁, a₁), …])`, when the `Extend`s rename each aggregate variable
/// `uᵢ` once, to distinct variables `wᵢ` that are not keys or aggregate variables, and
/// `V = K ∪ {w₁, …}`.
///
/// This is how spargebra parses its own printed form of a group. The rewrite keeps the
/// meaning: a solution of the group binds at most the keys and the aggregate variables;
/// `Extend(w, ?u)` binds `w` to the value of `u`, and leaves it unbound when `u` is unbound
/// (SPARQL 1.1 §18.5 `Extend`: an error leaves the solution unchanged); the projection
/// then removes the `uᵢ`.
fn collapse_printed_group(p: GraphPattern) -> GraphPattern {
    let GraphPattern::Project { inner, variables } = p else {
        return p;
    };
    let mut renames: Vec<(&Variable, &Variable)> = Vec::new(); // (wᵢ, uᵢ)
    let mut cur = &*inner;
    while let GraphPattern::Extend {
        inner,
        variable,
        expression: Expression::Variable(u),
    } = cur
    {
        renames.push((variable, u));
        cur = inner;
    }
    let collapsed = match cur {
        GraphPattern::Group {
            inner: group_inner,
            variables: keys,
            aggregates,
        } => {
            let agg_vars: HashSet<&Variable> = aggregates.iter().map(|(v, _)| v).collect();
            let sources: HashSet<&Variable> = renames.iter().map(|(_, u)| *u).collect();
            let targets: HashSet<&Variable> = renames.iter().map(|(w, _)| *w).collect();
            let key_set: HashSet<&Variable> = keys.iter().collect();
            let projected: HashSet<&Variable> = variables.iter().collect();
            let ok = agg_vars.len() == aggregates.len()
                && renames.len() == aggregates.len()
                && sources == agg_vars
                && targets.len() == renames.len()
                && targets
                    .iter()
                    .all(|w| !key_set.contains(w) && !agg_vars.contains(w))
                && projected == key_set.union(&targets).copied().collect();
            ok.then(|| GraphPattern::Group {
                inner: group_inner.clone(),
                variables: keys.clone(),
                aggregates: aggregates
                    .iter()
                    .map(|(u, a)| {
                        let (w, _) = renames.iter().find(|(_, s)| *s == u).expect("renamed");
                        ((*w).clone(), a.clone())
                    })
                    .collect(),
            })
        }
        _ => None,
    };
    collapsed.unwrap_or(GraphPattern::Project { inner, variables })
}

/// Optimizes a query without the checks of [`optimize_with_report`].
fn optimize_unchecked(query: Query, options: Options) -> Query {
    let shared = Shared::new(&query);
    match query {
        Query::Select {
            dataset,
            pattern,
            base_iri,
        } => Query::Select {
            dataset,
            pattern: canon_select(optimize_select_root(pattern, options, &shared)),
            base_iri,
        },
        Query::Construct {
            template,
            dataset,
            pattern,
            base_iri,
        } => {
            // A CONSTRUCT query returns a set of triples, unless its template has blank
            // nodes, which are instantiated with fresh blank nodes for every solution.
            let template_has_bnodes = template.iter().any(|t| {
                matches!(t.subject, TermPattern::BlankNode(_))
                    || matches!(t.object, TermPattern::BlankNode(_))
            });
            let mut needed = Vec::new();
            for t in &template {
                for v in triple_pattern_vars(t) {
                    if !needed.contains(&v) {
                        needed.push(v);
                    }
                }
            }
            let bag = !options.set_semantics && template_has_bnodes;
            Query::Construct {
                template,
                dataset,
                pattern: canon_select(optimize_with_needed(pattern, &needed, bag, &shared)),
                base_iri,
            }
        }
        Query::Ask {
            dataset,
            pattern,
            base_iri,
        } => Query::Ask {
            dataset,
            // ASK only tests whether there is a solution: no variable is needed.
            pattern: canon_select(optimize_with_needed(pattern, &[], false, &shared)),
            base_iri,
        },
        q @ Query::Describe { .. } => q,
    }
}

/// `SELECT`: the root is `Slice? (Distinct | Reduced)? Project(S, X)`. The projection is kept
/// as it is (it defines the columns of the result); `X` is optimized with needed variables
/// `S` (`optSelect` in Lean).
fn optimize_select_root(pattern: GraphPattern, options: Options, shared: &Shared) -> GraphPattern {
    match pattern {
        GraphPattern::Slice {
            inner,
            start,
            length,
        } => GraphPattern::Slice {
            inner: Box::new(optimize_select_root(*inner, options, shared)),
            start,
            length,
        },
        GraphPattern::Distinct { inner } => GraphPattern::Distinct {
            inner: Box::new(optimize_select_root(
                *inner,
                Options {
                    set_semantics: true,
                },
                shared,
            )),
        },
        GraphPattern::Project { inner, variables } => {
            let inner = optimize_with_needed(*inner, &variables, !options.set_semantics, shared);
            GraphPattern::Project {
                inner: Box::new(inner),
                variables,
            }
        }
        // `REDUCED` or an unexpected shape: optimize as a whole, preserving multiplicities.
        other => optimize_full(other, !options.set_semantics, shared),
    }
}

/// Optimizes `pattern`, of which only the variables `needed` are used (`opt` in Lean).
fn optimize_with_needed(
    pattern: GraphPattern,
    needed: &[Variable],
    bag: bool,
    shared: &Shared,
) -> GraphPattern {
    let mut cx = Context::new(shared);
    let p = cx.to_pat(pattern, bag);
    let n = cx.var_list(needed);
    let p = core::opt(bag, &n, p);
    cx.from_pat(p)
}

/// Optimizes `pattern`, whose whole result is used (`optFull` in Lean).
fn optimize_full(pattern: GraphPattern, bag: bool, shared: &Shared) -> GraphPattern {
    let mut cx = Context::new(shared);
    let p = cx.to_pat(pattern, bag);
    let p = core::opt_full(bag, p);
    cx.from_pat(p)
}

/* ---------------------------------------------------------------------------------------- */
/* Conversion between spargebra and the core                                                */
/* ---------------------------------------------------------------------------------------- */

/// A variable of the core: a SPARQL variable, or a blank node of a basic graph pattern (which
/// SPARQL evaluates like a variable that is projected away).
enum VarKind {
    Var(Variable),
    Blank(BlankNode),
}

/// What an expression identifier of the core stands for.
enum ExprKind {
    /// `FILTER`, `BIND` or `OPTIONAL { … FILTER }` expression.
    Expr(Expression),
    /// `ORDER BY`. On result sets and multisets it is the identity, so it is given to the
    /// core as a filter whose condition is always true and that reads the variables of the
    /// order keys: the optimizer keeps these variables.
    Order(Vec<OrderExpression>),
}

/// State shared by all the conversions of one query.
#[derive(Clone)]
struct Shared(Rc<RefCell<HashSet<Variable>>>);

impl Shared {
    /// Records every variable of the query, so that made-up variables are fresh.
    fn new(query: &Query) -> Self {
        let mut vars = Vec::new();
        match query {
            Query::Select { pattern, .. }
            | Query::Describe { pattern, .. }
            | Query::Ask { pattern, .. } => pattern_vars(pattern, &mut vars),
            Query::Construct {
                template, pattern, ..
            } => {
                pattern_vars(pattern, &mut vars);
                for t in template {
                    vars.extend(triple_pattern_vars(t));
                }
            }
        }
        Self(Rc::new(RefCell::new(vars.into_iter().collect())))
    }

    /// A variable that does not occur in the query and was not made up before.
    fn fresh_variable(&self) -> Variable {
        let mut taken = self.0.borrow_mut();
        let mut i = 0;
        loop {
            let v = Variable::new_unchecked(format!("__unbound{i}"));
            if !taken.contains(&v) {
                taken.insert(v.clone());
                return v;
            }
            i += 1;
        }
    }
}

struct Context {
    shared: Shared,
    vars: Vec<VarKind>,
    var_ids: HashMap<Variable, u32>,
    consts: Vec<TermPattern>,
    exprs: Vec<ExprKind>,
    leaves: Vec<Option<GraphPattern>>,
    /// Labels already used when printing blank nodes back.
    blank_labels: HashMap<String, u32>,
}

fn list(ids: impl IntoIterator<Item = u32>) -> VarList {
    let ids: Vec<u32> = ids.into_iter().collect();
    let mut l = VarList::Nil;
    for id in ids.into_iter().rev() {
        l = VarList::Cons(id, Box::new(l));
    }
    l
}

fn list_to_vec(l: &VarList) -> Vec<u32> {
    let mut out = Vec::new();
    let mut cur = l;
    while let VarList::Cons(x, tl) = cur {
        out.push(*x);
        cur = tl;
    }
    out
}

impl Context {
    fn new(shared: &Shared) -> Self {
        Self {
            shared: shared.clone(),
            vars: Vec::new(),
            var_ids: HashMap::new(),
            consts: Vec::new(),
            exprs: Vec::new(),
            leaves: Vec::new(),
            blank_labels: HashMap::new(),
        }
    }

    fn var(&mut self, v: &Variable) -> u32 {
        if let Some(id) = self.var_ids.get(v) {
            return *id;
        }
        let id = self.vars.len() as u32;
        self.vars.push(VarKind::Var(v.clone()));
        self.var_ids.insert(v.clone(), id);
        id
    }

    fn var_list(&mut self, vs: &[Variable]) -> VarList {
        let ids: Vec<u32> = vs.iter().map(|v| self.var(v)).collect();
        list(ids)
    }

    fn fresh_blank(&mut self, b: &BlankNode) -> u32 {
        let id = self.vars.len() as u32;
        self.vars.push(VarKind::Blank(b.clone()));
        id
    }

    fn constant(&mut self, t: TermPattern) -> u32 {
        let id = self.consts.len() as u32;
        self.consts.push(t);
        id
    }

    fn expr(&mut self, e: Expression) -> Expr {
        let mut reads = Vec::new();
        expression_vars(&e, &mut reads);
        let reads = self.var_list(&reads);
        let id = self.exprs.len() as u32;
        self.exprs.push(ExprKind::Expr(e));
        Expr { id, reads }
    }

    fn order(&mut self, keys: Vec<OrderExpression>) -> Expr {
        let mut reads = Vec::new();
        for k in &keys {
            match k {
                OrderExpression::Asc(e) | OrderExpression::Desc(e) => {
                    expression_vars(e, &mut reads)
                }
            }
        }
        let reads = self.var_list(&reads);
        let id = self.exprs.len() as u32;
        self.exprs.push(ExprKind::Order(keys));
        Expr { id, reads }
    }

    /// A black box. `pv` must contain every variable a solution of `pattern` can bind and
    /// `cv` only variables that every solution binds (`Interp.LeafOK` in Lean).
    fn leaf(&mut self, pattern: GraphPattern, pv: &[Variable], cv: &[Variable]) -> Pat {
        let pv = self.var_list(pv);
        let cv = self.var_list(cv);
        let id = self.leaves.len() as u32;
        self.leaves.push(Some(pattern));
        Pat::Leaf(id, pv, cv)
    }

    /// A black box whose possible variables are its in-scope variables
    /// (SPARQL 1.1 §18.2.1) and that has no known certain variable.
    fn opaque(&mut self, pattern: GraphPattern) -> Pat {
        let pv = in_scope_vars(&pattern);
        self.leaf(pattern, &pv, &[])
    }

    fn position(&mut self, t: &TermPattern, blanks: &mut HashMap<BlankNode, u32>) -> Option<PTerm> {
        match t {
            TermPattern::Variable(v) => Some(PTerm::Var(self.var(v))),
            TermPattern::BlankNode(b) => {
                let id = match blanks.get(b) {
                    Some(id) => *id,
                    None => {
                        let id = self.fresh_blank(b);
                        blanks.insert(b.clone(), id);
                        id
                    }
                };
                Some(PTerm::Var(id))
            }
            TermPattern::NamedNode(_) | TermPattern::Literal(_) => {
                Some(PTerm::Const(self.constant(t.clone())))
            }
            #[allow(unreachable_patterns)]
            _ => None, // RDF 1.2 triple terms
        }
    }

    fn predicate(&mut self, p: &NamedNodePattern) -> PTerm {
        match p {
            NamedNodePattern::Variable(v) => PTerm::Var(self.var(v)),
            NamedNodePattern::NamedNode(n) => {
                PTerm::Const(self.constant(TermPattern::NamedNode(n.clone())))
            }
        }
    }

    /// Converts a basic graph pattern. Blank nodes get variables of their own, hidden by a
    /// projection on the variables of the pattern, which is how SPARQL evaluates them.
    fn bgp(&mut self, patterns: Vec<TriplePattern>) -> Pat {
        if patterns.is_empty() {
            return self.leaf(GraphPattern::Bgp { patterns }, &[], &[]);
        }
        let mut blanks = HashMap::new();
        let mut triples = Vec::new();
        for t in &patterns {
            let s = self.position(&t.subject, &mut blanks);
            let p = self.predicate(&t.predicate);
            let o = self.position(&t.object, &mut blanks);
            match (s, o) {
                (Some(s), Some(o)) => triples.push(Triple { s, p, o }),
                _ => return self.opaque(GraphPattern::Bgp { patterns }),
            }
        }
        let mut iter = triples.into_iter();
        let mut pat = Pat::Triple(iter.next().expect("non-empty"));
        for t in iter {
            pat = Pat::Join(Box::new(pat), Box::new(Pat::Triple(t)));
        }
        if blanks.is_empty() {
            pat
        } else {
            let mut vars = Vec::new();
            for t in &patterns {
                for v in triple_pattern_vars(t) {
                    if !vars.contains(&v) {
                        vars.push(v);
                    }
                }
            }
            Pat::Project(self.var_list(&vars), Box::new(pat))
        }
    }

    /// Converts a pattern to the core's representation. `bag` is the mode in which the core
    /// will process the pattern; it is used to optimize the inside of black boxes.
    fn to_pat(&mut self, pattern: GraphPattern, bag: bool) -> Pat {
        match pattern {
            GraphPattern::Bgp { patterns } => self.bgp(patterns),
            GraphPattern::Join { left, right } => Pat::Join(
                Box::new(self.to_pat(*left, bag)),
                Box::new(self.to_pat(*right, bag)),
            ),
            GraphPattern::Union { left, right } => Pat::Union(
                Box::new(self.to_pat(*left, bag)),
                Box::new(self.to_pat(*right, bag)),
            ),
            GraphPattern::LeftJoin {
                left,
                right,
                expression,
            } => {
                let l = self.to_pat(*left, bag);
                let r = self.to_pat(*right, bag);
                let e = expression.map(|e| self.expr(e));
                Pat::LeftJoin(Box::new(l), Box::new(r), e)
            }
            GraphPattern::Minus { left, right } => Pat::Minus(
                Box::new(self.to_pat(*left, bag)),
                Box::new(self.to_pat(*right, bag)),
            ),
            GraphPattern::Filter { expr, inner } => {
                let inner = self.to_pat(*inner, bag);
                Pat::Filter(self.expr(expr), Box::new(inner))
            }
            GraphPattern::Extend {
                inner,
                variable,
                expression,
            } => {
                let inner = self.to_pat(*inner, bag);
                let v = self.var(&variable);
                Pat::Extend(v, self.expr(expression), Box::new(inner))
            }
            GraphPattern::Project { inner, variables } => {
                let inner = self.to_pat(*inner, bag);
                Pat::Project(self.var_list(&variables), Box::new(inner))
            }
            // Under DISTINCT, duplicates do not matter: the core switches to set semantics.
            GraphPattern::Distinct { inner } => Pat::Distinct(Box::new(self.to_pat(*inner, false))),
            GraphPattern::OrderBy { inner, expression } => {
                let inner = self.to_pat(*inner, bag);
                Pat::Filter(self.order(expression), Box::new(inner))
            }
            GraphPattern::Values {
                variables,
                bindings,
            } => {
                let cv: Vec<Variable> = variables
                    .iter()
                    .enumerate()
                    .filter(|(i, _)| {
                        bindings
                            .iter()
                            .all(|row| matches!(row.get(*i), Some(Some(_))))
                    })
                    .map(|(_, v)| v.clone())
                    .collect();
                let pv = variables.clone();
                self.leaf(
                    GraphPattern::Values {
                        variables,
                        bindings,
                    },
                    &pv,
                    &cv,
                )
            }
            GraphPattern::Path {
                subject,
                path,
                object,
            } => {
                // A path binds its subject and object variables.
                let mut vs = Vec::new();
                for t in [&subject, &object] {
                    if let TermPattern::Variable(v) = t {
                        if !vs.contains(v) {
                            vs.push(v.clone());
                        }
                    }
                }
                let pattern = GraphPattern::Path {
                    subject,
                    path,
                    object,
                };
                let pv = in_scope_vars(&pattern);
                self.leaf(pattern, &pv, &vs)
            }
            GraphPattern::Graph { name, inner } => {
                // GRAPH is a function of the solutions of its inner pattern: optimize them in
                // the current mode, keeping all of them.
                let inner = optimize_full(*inner, bag, &self.shared);
                let cv: Vec<Variable> = match &name {
                    NamedNodePattern::Variable(v) => vec![v.clone()],
                    NamedNodePattern::NamedNode(_) => vec![],
                };
                let pattern = GraphPattern::Graph {
                    name,
                    inner: Box::new(inner),
                };
                let pv = in_scope_vars(&pattern);
                self.leaf(pattern, &pv, &cv)
            }
            // These depend on the multiplicities of the solutions of their inner pattern:
            // optimize it in bag mode, keeping all of its solutions.
            GraphPattern::Reduced { inner } => {
                let inner = optimize_full(*inner, true, &self.shared);
                self.opaque(GraphPattern::Reduced {
                    inner: Box::new(inner),
                })
            }
            GraphPattern::Slice {
                inner,
                start,
                length,
            } => {
                let inner = optimize_full(*inner, true, &self.shared);
                self.opaque(GraphPattern::Slice {
                    inner: Box::new(inner),
                    start,
                    length,
                })
            }
            GraphPattern::Group {
                inner,
                variables,
                aggregates,
            } => {
                let inner = optimize_full(*inner, true, &self.shared);
                self.opaque(GraphPattern::Group {
                    inner: Box::new(inner),
                    variables,
                    aggregates,
                })
            }
            // SERVICE and anything else is left untouched.
            other => self.opaque(other),
        }
    }

    fn variable(&mut self, id: u32) -> TermPattern {
        match &self.vars[id as usize] {
            VarKind::Var(v) => TermPattern::Variable(v.clone()),
            VarKind::Blank(b) => {
                // Blank nodes are local to one basic graph pattern. Patterns may be merged,
                // so distinct blank-node variables must get distinct labels.
                let label = b.as_str().to_owned();
                match self.blank_labels.get(&label) {
                    None => {
                        self.blank_labels.insert(label, id);
                        TermPattern::BlankNode(b.clone())
                    }
                    Some(owner) if *owner == id => TermPattern::BlankNode(b.clone()),
                    Some(_) => {
                        let fresh = BlankNode::default();
                        self.vars[id as usize] = VarKind::Blank(fresh.clone());
                        self.blank_labels.insert(fresh.as_str().to_owned(), id);
                        TermPattern::BlankNode(fresh)
                    }
                }
            }
        }
    }

    fn sparql_variable(&self, id: u32) -> Option<Variable> {
        match &self.vars[id as usize] {
            VarKind::Var(v) => Some(v.clone()),
            VarKind::Blank(_) => None,
        }
    }

    fn term(&mut self, t: &PTerm) -> TermPattern {
        match t {
            PTerm::Var(id) => self.variable(*id),
            PTerm::Const(id) => self.consts[*id as usize].clone(),
        }
    }

    fn triple(&mut self, t: &Triple) -> TriplePattern {
        let subject = self.term(&t.s);
        let predicate = match self.term(&t.p) {
            TermPattern::NamedNode(n) => NamedNodePattern::NamedNode(n),
            TermPattern::Variable(v) => NamedNodePattern::Variable(v),
            other => unreachable!("invalid predicate {other}"),
        };
        let object = self.term(&t.o);
        TriplePattern {
            subject,
            predicate,
            object,
        }
    }

    fn expression(&self, e: &Expr) -> &ExprKind {
        &self.exprs[e.id as usize]
    }

    /// Converts the core's representation back.
    fn from_pat(&mut self, p: Pat) -> GraphPattern {
        match p {
            Pat::Triple(t) => GraphPattern::Bgp {
                patterns: vec![self.triple(&t)],
            },
            Pat::Join(a, b) => {
                let a = self.from_pat(*a);
                let b = self.from_pat(*b);
                match (a, b) {
                    (
                        GraphPattern::Bgp { patterns: mut pa },
                        GraphPattern::Bgp { patterns: pb },
                    ) => {
                        pa.extend(pb);
                        GraphPattern::Bgp { patterns: pa }
                    }
                    (a, b) => GraphPattern::Join {
                        left: Box::new(a),
                        right: Box::new(b),
                    },
                }
            }
            Pat::Union(a, b) => GraphPattern::Union {
                left: Box::new(self.from_pat(*a)),
                right: Box::new(self.from_pat(*b)),
            },
            Pat::LeftJoin(a, b, e) => {
                let expression = e.map(|e| match self.expression(&e) {
                    ExprKind::Expr(x) => x.clone(),
                    ExprKind::Order(_) => unreachable!("ORDER BY used as a condition"),
                });
                GraphPattern::LeftJoin {
                    left: Box::new(self.from_pat(*a)),
                    right: Box::new(self.from_pat(*b)),
                    expression,
                }
            }
            Pat::Minus(a, b) => GraphPattern::Minus {
                left: Box::new(self.from_pat(*a)),
                right: Box::new(self.from_pat(*b)),
            },
            Pat::Filter(e, a) => {
                let inner = Box::new(self.from_pat(*a));
                match self.expression(&e) {
                    ExprKind::Expr(x) => GraphPattern::Filter {
                        expr: x.clone(),
                        inner,
                    },
                    ExprKind::Order(keys) => GraphPattern::OrderBy {
                        inner,
                        expression: keys.clone(),
                    },
                }
            }
            Pat::Extend(v, e, a) => {
                let expression = match self.expression(&e) {
                    ExprKind::Expr(x) => x.clone(),
                    ExprKind::Order(_) => unreachable!("ORDER BY used as a BIND"),
                };
                GraphPattern::Extend {
                    inner: Box::new(self.from_pat(*a)),
                    variable: self.sparql_variable(v).expect("BIND to a blank node"),
                    expression,
                }
            }
            Pat::Project(s, a) => {
                // Projections only ever contain SPARQL variables: those of the query, those
                // of a basic graph pattern, or `pv` of a pattern that hides its blank nodes.
                // `pv` lists may contain duplicates; projection is about membership.
                let mut variables = Vec::new();
                for id in list_to_vec(&s) {
                    if let Some(v) = self.sparql_variable(id) {
                        push_var(&v, &mut variables);
                    }
                }
                if variables.is_empty() {
                    // spargebra prints an empty projection as `SELECT *`. Projecting on a
                    // variable that occurs nowhere else has the same meaning.
                    variables.push(self.shared.fresh_variable());
                }
                GraphPattern::Project {
                    inner: Box::new(self.from_pat(*a)),
                    variables,
                }
            }
            Pat::Distinct(a) => GraphPattern::Distinct {
                inner: Box::new(self.from_pat(*a)),
            },
            Pat::Leaf(id, _, _) => self.leaves[id as usize]
                .take()
                .expect("each black box occurs once"),
        }
    }
}

/* ---------------------------------------------------------------------------------------- */
/* Printing                                                                                 */
/* ---------------------------------------------------------------------------------------- */

// spargebra's `Display` for `GraphPattern` is only faithful for the shapes its parser
// produces. For example, it prints `Join(A, Join(LeftJoin(B, C), D))` as `A B OPTIONAL { C } D`,
// which is parsed back as `Join(LeftJoin(Join(A, B), C), D)`, and it merges nested
// `SELECT` modifiers. The functions below rewrite the optimized pattern into an equivalent
// one that is printed faithfully. They only use:
// * associativity of join;
// * `Join(Bgp([]), P) = P`, used to make the printer put braces around `P`;
// * `π_V(P) = P` when `V` contains the in-scope variables of `P` (`SELECT *`).

/// The empty basic graph pattern, the unit of join.
fn empty_bgp() -> GraphPattern {
    GraphPattern::Bgp {
        patterns: Vec::new(),
    }
}

/// `{ p }`: printed with braces when `p` is a left join, minus, extend or filter.
fn braced(p: GraphPattern) -> GraphPattern {
    GraphPattern::Join {
        left: Box::new(empty_bgp()),
        right: Box::new(p),
    }
}

fn is_select_modifier(p: &GraphPattern) -> bool {
    matches!(
        p,
        GraphPattern::Project { .. }
            | GraphPattern::Distinct { .. }
            | GraphPattern::Reduced { .. }
            | GraphPattern::Slice { .. }
            | GraphPattern::OrderBy { .. }
    )
}

/// A pattern printed as `SELECT … WHERE { … } ORDER BY … LIMIT …`: at most one modifier of
/// each kind, in the order in which SPARQL applies them.
fn canon_select(p: GraphPattern) -> GraphPattern {
    let mut cur = p;
    let mut slice = None;
    let mut distinct = None;
    let mut project = None;
    let mut order = None;
    if let GraphPattern::Slice {
        inner,
        start,
        length,
    } = cur
    {
        slice = Some((start, length));
        cur = *inner;
    }
    match cur {
        GraphPattern::Distinct { inner } => {
            distinct = Some(true);
            cur = *inner;
        }
        GraphPattern::Reduced { inner } => {
            distinct = Some(false);
            cur = *inner;
        }
        other => cur = other,
    }
    if let GraphPattern::Project { inner, variables } = cur {
        project = Some(variables);
        cur = *inner;
    }
    if let GraphPattern::OrderBy { inner, expression } = cur {
        order = Some(expression);
        cur = *inner;
    }
    let mut body = if is_select_modifier(&cur) {
        // A modifier out of order: it starts a subquery of its own.
        GraphPattern::Join {
            left: Box::new(empty_bgp()),
            right: Box::new(canon_select(cur)),
        }
    } else {
        canon_group(cur)
    };
    if let Some(expression) = order {
        body = GraphPattern::OrderBy {
            inner: Box::new(body),
            expression,
        };
    }
    if let Some(variables) = project {
        body = GraphPattern::Project {
            inner: Box::new(body),
            variables,
        };
    }
    match distinct {
        Some(true) => {
            body = GraphPattern::Distinct {
                inner: Box::new(body),
            }
        }
        Some(false) => {
            body = GraphPattern::Reduced {
                inner: Box::new(body),
            }
        }
        None => {}
    }
    if let Some((start, length)) = slice {
        body = GraphPattern::Slice {
            inner: Box::new(body),
            start,
            length,
        };
    }
    body
}

/// A pattern printed as the whole content of a group `{ … }`: filters, which SPARQL applies
/// to the whole group, then a sequence.
fn canon_group(p: GraphPattern) -> GraphPattern {
    let mut filters = Vec::new();
    let mut cur = p;
    while let GraphPattern::Filter { expr, inner } = cur {
        filters.push(expr);
        cur = *inner;
    }
    let mut body = canon_seq(cur);
    for expr in filters.into_iter().rev() {
        body = GraphPattern::Filter {
            expr,
            inner: Box::new(body),
        };
    }
    body
}

/// A pattern printed as a sequence of elements of a group, possibly followed by other
/// elements: no filter at its top, and only self-contained elements after its first one.
fn canon_seq(p: GraphPattern) -> GraphPattern {
    match p {
        GraphPattern::Join { left, right } => match *right {
            GraphPattern::Join {
                left: middle,
                right,
            } => canon_seq(GraphPattern::Join {
                left: Box::new(GraphPattern::Join {
                    left,
                    right: middle,
                }),
                right,
            }),
            right @ (GraphPattern::LeftJoin { .. }
            | GraphPattern::Minus { .. }
            | GraphPattern::Extend { .. }
            | GraphPattern::Filter { .. }) => {
                // Printed as `left { right }`.
                GraphPattern::Join {
                    left: Box::new(canon_seq(*left)),
                    right: Box::new(canon_group(right)),
                }
            }
            right => GraphPattern::Join {
                left: Box::new(canon_seq(*left)),
                right: Box::new(canon_atom(right)),
            },
        },
        GraphPattern::LeftJoin {
            left,
            right,
            expression,
        } => {
            // Printed as `left OPTIONAL { right FILTER(expression) }`: the filters of `right`
            // would become part of the condition.
            let right = match canon_group(*right) {
                f @ GraphPattern::Filter { .. } => braced(f),
                r => r,
            };
            GraphPattern::LeftJoin {
                left: Box::new(canon_seq(*left)),
                right: Box::new(right),
                expression,
            }
        }
        GraphPattern::Minus { left, right } => GraphPattern::Minus {
            left: Box::new(canon_seq(*left)),
            right: Box::new(canon_group(*right)),
        },
        GraphPattern::Extend {
            inner,
            variable,
            expression,
        } => GraphPattern::Extend {
            inner: Box::new(canon_seq(*inner)),
            variable,
            expression,
        },
        f @ GraphPattern::Filter { .. } => braced(canon_group(f)),
        other => canon_atom(other),
    }
}

/// A self-contained element of a group.
fn canon_atom(p: GraphPattern) -> GraphPattern {
    match p {
        GraphPattern::Union { left, right } => GraphPattern::Union {
            left: Box::new(canon_group(*left)),
            right: Box::new(canon_group(*right)),
        },
        GraphPattern::Graph { name, inner } => GraphPattern::Graph {
            name,
            inner: Box::new(canon_group(*inner)),
        },
        GraphPattern::Service {
            name,
            inner,
            silent,
        } => GraphPattern::Service {
            name,
            inner: Box::new(canon_group(*inner)),
            silent,
        },
        GraphPattern::Group {
            inner,
            variables,
            aggregates,
        } => GraphPattern::Group {
            inner: Box::new(canon_group(*inner)),
            variables,
            aggregates,
        },
        p if is_select_modifier(&p) => canon_select(p),
        p @ (GraphPattern::Join { .. }
        | GraphPattern::LeftJoin { .. }
        | GraphPattern::Minus { .. }
        | GraphPattern::Extend { .. }
        | GraphPattern::Filter { .. }) => {
            // Not reached from `canon_seq`; keep the printer's braces.
            match canon_group(p) {
                j @ GraphPattern::Join { .. } => j,
                g => braced(g),
            }
        }
        other => other,
    }
}

/* ---------------------------------------------------------------------------------------- */
/* Variables of patterns and expressions                                                    */
/* ---------------------------------------------------------------------------------------- */

fn push_var(v: &Variable, out: &mut Vec<Variable>) {
    if !out.contains(v) {
        out.push(v.clone());
    }
}

fn triple_pattern_vars(t: &TriplePattern) -> Vec<Variable> {
    let mut out = Vec::new();
    term_pattern_vars(&t.subject, &mut out);
    if let NamedNodePattern::Variable(v) = &t.predicate {
        push_var(v, &mut out);
    }
    term_pattern_vars(&t.object, &mut out);
    out
}

fn term_pattern_vars(t: &TermPattern, out: &mut Vec<Variable>) {
    match t {
        TermPattern::Variable(v) => push_var(v, out),
        #[allow(unreachable_patterns)]
        TermPattern::NamedNode(_) | TermPattern::BlankNode(_) | TermPattern::Literal(_) => {}
        #[allow(unreachable_patterns)]
        _ => {
            // RDF 1.2 triple term: use its display to find variables would be fragile; it
            // cannot be reached without the `sparql-12` feature of spargebra.
        }
    }
}

/// The in-scope variables of a pattern (SPARQL 1.1 §18.2.1): every variable that a solution
/// of the pattern can bind.
fn in_scope_vars(p: &GraphPattern) -> Vec<Variable> {
    let mut out = Vec::new();
    p.on_in_scope_variable(|v| push_var(v, &mut out));
    out
}

/// Every variable occurring in an expression, including in `EXISTS` patterns.
fn expression_vars(e: &Expression, out: &mut Vec<Variable>) {
    match e {
        Expression::NamedNode(_) | Expression::Literal(_) => {}
        Expression::Variable(v) | Expression::Bound(v) => push_var(v, out),
        Expression::Or(a, b)
        | Expression::And(a, b)
        | Expression::Equal(a, b)
        | Expression::SameTerm(a, b)
        | Expression::Greater(a, b)
        | Expression::GreaterOrEqual(a, b)
        | Expression::Less(a, b)
        | Expression::LessOrEqual(a, b)
        | Expression::Add(a, b)
        | Expression::Subtract(a, b)
        | Expression::Multiply(a, b)
        | Expression::Divide(a, b) => {
            expression_vars(a, out);
            expression_vars(b, out);
        }
        Expression::In(a, l) => {
            expression_vars(a, out);
            for x in l {
                expression_vars(x, out);
            }
        }
        Expression::UnaryPlus(a) | Expression::UnaryMinus(a) | Expression::Not(a) => {
            expression_vars(a, out)
        }
        Expression::Exists(p) => pattern_vars(p, out),
        Expression::If(a, b, c) => {
            expression_vars(a, out);
            expression_vars(b, out);
            expression_vars(c, out);
        }
        Expression::Coalesce(l) | Expression::FunctionCall(_, l) => {
            for x in l {
                expression_vars(x, out);
            }
        }
    }
}

/// Every variable occurring in a pattern.
fn pattern_vars(p: &GraphPattern, out: &mut Vec<Variable>) {
    let mut vars = Vec::new();
    let mut exprs = Vec::new();
    walk_pattern(p, &mut |e| exprs.push(e.clone()), &mut |v| {
        push_var(v, &mut vars)
    });
    for v in &vars {
        push_var(v, out);
    }
    for e in &exprs {
        expression_vars(e, out);
    }
}

/// Visits the expressions and variables of a pattern. Expressions are passed whole (the
/// callback is responsible for `EXISTS`).
fn walk_pattern(
    p: &GraphPattern,
    on_expr: &mut dyn FnMut(&Expression),
    on_var: &mut dyn FnMut(&Variable),
) {
    let on_term = |t: &TermPattern, on_var: &mut dyn FnMut(&Variable)| {
        let mut vs = Vec::new();
        term_pattern_vars(t, &mut vs);
        for v in &vs {
            on_var(v);
        }
    };
    match p {
        GraphPattern::Bgp { patterns } => {
            for t in patterns {
                for v in triple_pattern_vars(t) {
                    on_var(&v);
                }
            }
        }
        GraphPattern::Path {
            subject, object, ..
        } => {
            on_term(subject, on_var);
            on_term(object, on_var);
        }
        GraphPattern::Join { left, right }
        | GraphPattern::Union { left, right }
        | GraphPattern::Minus { left, right } => {
            walk_pattern(left, on_expr, on_var);
            walk_pattern(right, on_expr, on_var);
        }
        GraphPattern::LeftJoin {
            left,
            right,
            expression,
        } => {
            walk_pattern(left, on_expr, on_var);
            walk_pattern(right, on_expr, on_var);
            if let Some(e) = expression {
                on_expr(e);
            }
        }
        GraphPattern::Filter { expr, inner } => {
            on_expr(expr);
            walk_pattern(inner, on_expr, on_var);
        }
        GraphPattern::Graph { name, inner } | GraphPattern::Service { name, inner, .. } => {
            if let NamedNodePattern::Variable(v) = name {
                on_var(v);
            }
            walk_pattern(inner, on_expr, on_var);
        }
        GraphPattern::Extend {
            inner,
            variable,
            expression,
        } => {
            on_var(variable);
            on_expr(expression);
            walk_pattern(inner, on_expr, on_var);
        }
        GraphPattern::Values { variables, .. } => {
            for v in variables {
                on_var(v);
            }
        }
        GraphPattern::OrderBy { inner, expression } => {
            for k in expression {
                match k {
                    OrderExpression::Asc(e) | OrderExpression::Desc(e) => on_expr(e),
                }
            }
            walk_pattern(inner, on_expr, on_var);
        }
        GraphPattern::Project { inner, variables } => {
            for v in variables {
                on_var(v);
            }
            walk_pattern(inner, on_expr, on_var);
        }
        GraphPattern::Distinct { inner }
        | GraphPattern::Reduced { inner }
        | GraphPattern::Slice { inner, .. } => walk_pattern(inner, on_expr, on_var),
        GraphPattern::Group {
            inner,
            variables,
            aggregates,
        } => {
            for v in variables {
                on_var(v);
            }
            for (v, a) in aggregates {
                on_var(v);
                if let spargebra::algebra::AggregateExpression::FunctionCall { expr, .. } = a {
                    on_expr(expr);
                }
            }
            walk_pattern(inner, on_expr, on_var);
        }
        #[allow(unreachable_patterns)]
        _ => {
            // Patterns of SPARQL extensions (LATERAL): visit their variables conservatively.
            for v in in_scope_vars(p) {
                on_var(&v);
            }
        }
    }
}

/// Whether the query contains an expression that the optimizer does not handle:
///
/// * a function whose result is not determined by its arguments (`RAND()`, `UUID()`,
///   `STRUUID()`, `BNODE()`): the optimizer assumes that an expression only depends on the
///   variables it reads;
/// * `EXISTS` or `NOT EXISTS`: SPARQL 1.1 defines them by substituting the current solution
///   into the pattern, which engines interpret differently (see
///   `docs/decisions/02-expressions-no-exists.md`).
fn has_unsupported_expression(query: &Query) -> bool {
    let pattern = match query {
        Query::Select { pattern, .. }
        | Query::Construct { pattern, .. }
        | Query::Describe { pattern, .. }
        | Query::Ask { pattern, .. } => pattern,
    };
    let mut found = false;
    walk_pattern(
        pattern,
        &mut |e| found |= expression_is_unsupported(e),
        &mut |_| {},
    );
    found
}

fn expression_is_unsupported(e: &Expression) -> bool {
    match e {
        Expression::NamedNode(_)
        | Expression::Literal(_)
        | Expression::Variable(_)
        | Expression::Bound(_) => false,
        Expression::Or(a, b)
        | Expression::And(a, b)
        | Expression::Equal(a, b)
        | Expression::SameTerm(a, b)
        | Expression::Greater(a, b)
        | Expression::GreaterOrEqual(a, b)
        | Expression::Less(a, b)
        | Expression::LessOrEqual(a, b)
        | Expression::Add(a, b)
        | Expression::Subtract(a, b)
        | Expression::Multiply(a, b)
        | Expression::Divide(a, b) => expression_is_unsupported(a) || expression_is_unsupported(b),
        Expression::In(a, l) => {
            expression_is_unsupported(a) || l.iter().any(expression_is_unsupported)
        }
        Expression::UnaryPlus(a) | Expression::UnaryMinus(a) | Expression::Not(a) => {
            expression_is_unsupported(a)
        }
        Expression::Exists(_) => true,
        Expression::If(a, b, c) => {
            expression_is_unsupported(a)
                || expression_is_unsupported(b)
                || expression_is_unsupported(c)
        }
        Expression::Coalesce(l) => l.iter().any(expression_is_unsupported),
        Expression::FunctionCall(f, l) => {
            matches!(
                f,
                Function::Rand | Function::Uuid | Function::StrUuid | Function::BNode
            ) || l.iter().any(expression_is_unsupported)
        }
    }
}

/* ---------------------------------------------------------------------------------------- */
/* WebAssembly                                                                              */
/* ---------------------------------------------------------------------------------------- */

#[cfg(test)]
mod tests {
    use super::*;

    fn parse(q: &str) -> Query {
        spargebra::SparqlParser::new().parse_query(q).unwrap()
    }

    fn bgp(s: &str) -> GraphPattern {
        let Query::Select { pattern, .. } = parse(&format!("SELECT * WHERE {{ {s} }}")) else {
            unreachable!()
        };
        match pattern {
            GraphPattern::Project { inner, .. } => *inner,
            p => p,
        }
    }

    fn select(pattern: GraphPattern) -> Query {
        let mut variables = Vec::new();
        pattern.on_in_scope_variable(|v| push_var(v, &mut variables));
        Query::Select {
            dataset: None,
            pattern: GraphPattern::Project {
                inner: Box::new(pattern),
                variables,
            },
            base_iri: None,
        }
    }

    #[test]
    fn unfaithful_printing_is_detected() {
        // `Join(A, Join(LeftJoin(B, C), D))` is printed as `A B OPTIONAL { C } D`, which is
        // parsed as `Join(LeftJoin(Join(A, B), C), D)`: a different query.
        let p = GraphPattern::Join {
            left: Box::new(bgp("?a <http://e/p> ?b")),
            right: Box::new(GraphPattern::Join {
                left: Box::new(GraphPattern::LeftJoin {
                    left: Box::new(bgp("?b <http://e/q> ?c")),
                    right: Box::new(bgp("?a <http://e/r> ?d")),
                    expression: None,
                }),
                right: Box::new(bgp("?d <http://e/s> ?e")),
            }),
        };
        let q = select(p);
        assert!(!prints_faithfully(&q), "{q}");
        // The printing workarounds fix it.
        let Query::Select { pattern, .. } = q else {
            unreachable!()
        };
        assert!(prints_faithfully(&Query::Select {
            dataset: None,
            pattern: canon_select(pattern),
            base_iri: None,
        }));
    }

    #[test]
    fn parsed_queries_print_faithfully() {
        for q in [
            "SELECT ?x (COUNT(*) AS ?c) WHERE { ?x <http://e/p> ?y } GROUP BY ?x HAVING (COUNT(*) > 1)",
            "SELECT (SUM(?y) * 2 AS ?s) WHERE { ?x <http://e/p> ?y }",
            "ASK { ?x <http://e/p> ?y OPTIONAL { ?y <http://e/q> ?z } }",
            "CONSTRUCT { ?x <http://e/p> [] } WHERE { ?x <http://e/p> ?y . ?y <http://e/q>+ ?z }",
            "SELECT * WHERE { { SELECT DISTINCT * WHERE { ?x <http://e/p> _:b } } ?x <http://e/q> ?y }",
        ] {
            let q = parse(q);
            assert!(prints_faithfully(&q), "{q}");
        }
    }
}

#[cfg(feature = "wasm")]
mod wasm {
    use wasm_bindgen::prelude::*;

    /// Optimizes a SPARQL query. With `setSemantics`, duplicate results are assumed not to
    /// matter even without `DISTINCT` (see `Options::set_semantics`).
    #[wasm_bindgen(js_name = optimize)]
    pub fn optimize(query: &str, set_semantics: Option<bool>) -> Result<String, JsError> {
        super::optimize_str(
            query,
            super::Options {
                set_semantics: set_semantics.unwrap_or(false),
            },
        )
        .map_err(|e| JsError::new(&e))
    }

    /// Parses a SPARQL query and serializes it back without optimizing it, in the same
    /// form as the output of `optimize` (full IRIs, no prefixes).
    #[wasm_bindgen(js_name = normalize)]
    pub fn normalize(query: &str) -> Result<String, JsError> {
        spargebra::SparqlParser::new()
            .parse_query(query)
            .map(|q| q.to_string())
            .map_err(|e| JsError::new(&e.to_string()))
    }
}
