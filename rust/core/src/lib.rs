//! Verified core of the SPARQL query optimizer.
//!
//! This crate is the Rust implementation of the reference optimizer
//! `SparqlAlgebra.Opt.opt` in `SparqlAlgebraFormalization/Optimizer/Optimize.lean`.
//! It is translated to Lean by Charon and Aeneas (`verification/`), and the translation is
//! proved to compute the same result as the reference implementation, which is itself proved
//! correct (`SparqlAlgebra.Opt.opt_correct`).
//!
//! The code is written for Aeneas: it only uses enums, `Box`, recursion and `u32`
//! comparisons. Variable sets are linked lists (`VarList`), so there are no vectors, loops or
//! arithmetic, and therefore no overflow or out-of-bounds case to rule out.
//!
//! Variables, RDF terms, expressions and black boxes are identified by `u32`s that the caller
//! (the crate `sparql-optimizer`) assigns. The optimizer only compares variable identifiers.

/// A list of variables, `List Var` in the reference implementation.
#[cfg_attr(feature = "derive", derive(Debug, Clone, PartialEq, Eq))]
pub enum VarList {
    Nil,
    Cons(u32, Box<VarList>),
}

/// A position of a triple pattern: a variable or an RDF term (`Var ⊕ Term`).
#[cfg_attr(feature = "derive", derive(Debug, Clone, PartialEq, Eq))]
pub enum PTerm {
    Var(u32),
    Const(u32),
}

/// A triple pattern.
#[cfg_attr(feature = "derive", derive(Debug, Clone, PartialEq, Eq))]
pub struct Triple {
    pub s: PTerm,
    pub p: PTerm,
    pub o: PTerm,
}

/// An expression: its identifier and the variables it reads.
#[cfg_attr(feature = "derive", derive(Debug, Clone, PartialEq, Eq))]
pub struct Expr {
    pub id: u32,
    pub reads: VarList,
}

/// A graph pattern, `Opt.Pat` in the reference implementation.
#[cfg_attr(feature = "derive", derive(Debug, Clone, PartialEq, Eq))]
pub enum Pat {
    Triple(Triple),
    Join(Box<Pat>, Box<Pat>),
    Union(Box<Pat>, Box<Pat>),
    LeftJoin(Box<Pat>, Box<Pat>, Option<Expr>),
    Minus(Box<Pat>, Box<Pat>),
    Filter(Expr, Box<Pat>),
    Extend(u32, Expr, Box<Pat>),
    Project(VarList, Box<Pat>),
    Distinct(Box<Pat>),
    /// A black box: identifier, possible variables, certain variables.
    Leaf(u32, VarList, VarList),
}

/* ---------------------------------------------------------------------------------------- */
/* Variable lists                                                                           */
/* ---------------------------------------------------------------------------------------- */

/// `x ∈ l`.
pub fn contains(l: &VarList, x: u32) -> bool {
    match l {
        VarList::Nil => false,
        VarList::Cons(y, tl) => {
            if *y == x {
                true
            } else {
                contains(tl, x)
            }
        }
    }
}

/// A copy of `l`.
pub fn copy(l: &VarList) -> VarList {
    match l {
        VarList::Nil => VarList::Nil,
        VarList::Cons(x, tl) => VarList::Cons(*x, Box::new(copy(tl))),
    }
}

/// `a ++ b`.
pub fn append(a: &VarList, b: &VarList) -> VarList {
    match a {
        VarList::Nil => copy(b),
        VarList::Cons(x, tl) => VarList::Cons(*x, Box::new(append(tl, b))),
    }
}

/// The elements of `a` that are in `s`.
pub fn inter(a: &VarList, s: &VarList) -> VarList {
    match a {
        VarList::Nil => VarList::Nil,
        VarList::Cons(x, tl) => {
            let r = inter(tl, s);
            if contains(s, *x) {
                VarList::Cons(*x, Box::new(r))
            } else {
                r
            }
        }
    }
}

/// `∀ x ∈ l, x ∈ n → x ∈ c`.
pub fn covered(l: &VarList, n: &VarList, c: &VarList) -> bool {
    match l {
        VarList::Nil => true,
        VarList::Cons(x, tl) => {
            if contains(n, *x) {
                if contains(c, *x) {
                    covered(tl, n, c)
                } else {
                    false
                }
            } else {
                covered(tl, n, c)
            }
        }
    }
}

/// `l ⊆ t`.
pub fn subset(l: &VarList, t: &VarList) -> bool {
    match l {
        VarList::Nil => true,
        VarList::Cons(x, tl) => {
            if contains(t, *x) {
                subset(tl, t)
            } else {
                false
            }
        }
    }
}

/* ---------------------------------------------------------------------------------------- */
/* Possible and certain variables                                                           */
/* ---------------------------------------------------------------------------------------- */

fn pos_vars(t: &PTerm, rest: VarList) -> VarList {
    match t {
        PTerm::Var(x) => VarList::Cons(*x, Box::new(rest)),
        PTerm::Const(_) => rest,
    }
}

/// The variables of a triple pattern.
pub fn triple_vars(t: &Triple) -> VarList {
    pos_vars(&t.s, pos_vars(&t.p, pos_vars(&t.o, VarList::Nil)))
}

/// The variables read by an optional expression.
pub fn reads_of(e: &Option<Expr>) -> VarList {
    match e {
        None => VarList::Nil,
        Some(e) => copy(&e.reads),
    }
}

/// Possible variables (`Pat.pv`).
pub fn pv(p: &Pat) -> VarList {
    match p {
        Pat::Triple(t) => triple_vars(t),
        Pat::Join(a, b) => append(&pv(a), &pv(b)),
        Pat::Union(a, b) => append(&pv(a), &pv(b)),
        Pat::LeftJoin(a, b, _) => append(&pv(a), &pv(b)),
        Pat::Minus(a, _) => pv(a),
        Pat::Filter(_, a) => pv(a),
        Pat::Extend(v, _, a) => VarList::Cons(*v, Box::new(pv(a))),
        Pat::Project(s, a) => inter(&pv(a), s),
        Pat::Distinct(a) => pv(a),
        Pat::Leaf(_, p, _) => copy(p),
    }
}

/// Certain variables (`Pat.cv`).
pub fn cv(p: &Pat) -> VarList {
    match p {
        Pat::Triple(t) => triple_vars(t),
        Pat::Join(a, b) => append(&cv(a), &cv(b)),
        Pat::Union(a, b) => inter(&cv(a), &cv(b)),
        Pat::LeftJoin(a, _, _) => cv(a),
        Pat::Minus(a, _) => cv(a),
        Pat::Filter(_, a) => cv(a),
        Pat::Extend(_, _, a) => cv(a),
        Pat::Project(s, a) => inter(&cv(a), s),
        Pat::Distinct(a) => cv(a),
        Pat::Leaf(_, _, c) => copy(c),
    }
}

/* ---------------------------------------------------------------------------------------- */
/* The optimizer                                                                            */
/* ---------------------------------------------------------------------------------------- */

/// `π_t(p)`, unless `p` only binds variables of `t` anyway (`restrictTo`).
pub fn restrict_to(t: VarList, p: Pat) -> Pat {
    if subset(&pv(&p), &t) {
        p
    } else {
        Pat::Project(t, Box::new(p))
    }
}

/// The optimizer (`opt`). Only the variables `n` of the result of `p` are used. `bag`
/// switches off the rewrites that are only correct under set semantics (`DISTINCT`).
pub fn opt(bag: bool, n: &VarList, p: Pat) -> Pat {
    match p {
        Pat::Triple(t) => Pat::Triple(t),
        Pat::Join(a, b) => {
            let nb = append(n, &pv(&b));
            let a2 = opt(bag, &nb, *a);
            let na = append(n, &pv(&a2));
            let b2 = opt(bag, &na, *b);
            Pat::Join(Box::new(a2), Box::new(b2))
        }
        Pat::Union(a, b) => {
            let a2 = opt(bag, n, *a);
            let b2 = opt(bag, n, *b);
            Pat::Union(Box::new(a2), Box::new(b2))
        }
        Pat::LeftJoin(a, b, e) => {
            if !bag && covered(&pv(&b), n, &cv(&a)) {
                opt(bag, n, *a)
            } else {
                let r = reads_of(&e);
                let nb = append(&append(n, &pv(&b)), &r);
                let a2 = opt(bag, &nb, *a);
                let na = append(&append(n, &pv(&a2)), &r);
                let b2 = opt(bag, &na, *b);
                Pat::LeftJoin(Box::new(a2), Box::new(b2), e)
            }
        }
        Pat::Minus(a, b) => {
            let nb = append(n, &pv(&b));
            let a2 = opt(bag, &nb, *a);
            let na = pv(&a2);
            let b2 = opt(bag, &na, *b);
            Pat::Minus(Box::new(a2), Box::new(b2))
        }
        Pat::Filter(e, a) => {
            let ne = append(n, &e.reads);
            let a2 = opt(bag, &ne, *a);
            Pat::Filter(e, Box::new(a2))
        }
        Pat::Extend(v, e, a) => {
            if contains(n, v) {
                let ne = VarList::Cons(v, Box::new(append(n, &e.reads)));
                let a2 = opt(bag, &ne, *a);
                Pat::Extend(v, e, Box::new(a2))
            } else {
                opt(bag, n, *a)
            }
        }
        Pat::Project(s, a) => {
            let ns = inter(n, &s);
            let a2 = opt(bag, &ns, *a);
            if covered(&pv(&a2), n, &s) {
                a2
            } else {
                Pat::Project(s, Box::new(a2))
            }
        }
        Pat::Distinct(a) => {
            if bag {
                let t = pv(&a);
                let a2 = opt(false, &t, *a);
                Pat::Distinct(Box::new(restrict_to(t, a2)))
            } else {
                opt(bag, n, *a)
            }
        }
        Pat::Leaf(i, p, c) => Pat::Leaf(i, p, c),
    }
}

/// Optimize a pattern whose whole result is used (`optFull`).
pub fn opt_full(bag: bool, p: Pat) -> Pat {
    let t = pv(&p);
    let p2 = opt(bag, &t, p);
    restrict_to(t, p2)
}
