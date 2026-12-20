//! Differential tests: original and optimized queries are evaluated with `spareval` on
//! random datasets and their results compared.
//!
//! * Without options, the results must be equal as multisets (bag semantics).
//! * With `Options::set_semantics`, they must be equal as sets.

use oxrdf::{Dataset, GraphName, Literal, NamedNode, Quad, Term};
use spareval::{QueryEvaluator, QueryResults};
use spargebra::{Query, SparqlParser};
use sparql_optimizer::{optimize, optimize_with_report, Fallback, Options};
use std::collections::BTreeMap;

const EX: &str = "http://example.com/";

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }
    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }
}

fn random_dataset(rng: &mut Rng) -> Dataset {
    let nodes = ["a", "b", "c", "d"];
    let preds = ["p", "q", "r"];
    let mut dataset = Dataset::new();
    let n = 4 + rng.below(14);
    for _ in 0..n {
        let s = NamedNode::new(format!("{EX}{}", rng.pick(&nodes))).unwrap();
        let p = NamedNode::new(format!("{EX}{}", rng.pick(&preds))).unwrap();
        let o: Term = if rng.chance(20) {
            Literal::from(rng.below(3) as i64).into()
        } else {
            NamedNode::new(format!("{EX}{}", rng.pick(&nodes)))
                .unwrap()
                .into()
        };
        dataset.insert(&Quad::new(s, p, o, GraphName::DefaultGraph));
    }
    dataset
}

/// Results as a sorted list of canonical strings (one per solution or triple).
fn evaluate(query: &Query, dataset: &Dataset) -> Option<Vec<String>> {
    let evaluator = QueryEvaluator::new();
    match evaluator.prepare(query).execute(dataset).ok()? {
        QueryResults::Solutions(solutions) => {
            let mut out = Vec::new();
            for s in solutions {
                let s = s.ok()?;
                let row: BTreeMap<String, String> = s
                    .iter()
                    .map(|(v, t)| (v.as_str().to_owned(), t.to_string()))
                    .collect();
                out.push(format!("{row:?}"));
            }
            out.sort();
            Some(out)
        }
        QueryResults::Boolean(b) => Some(vec![b.to_string()]),
        QueryResults::Graph(triples) => {
            let mut out = Vec::new();
            for t in triples {
                out.push(t.ok()?.to_string());
            }
            out.sort();
            out.dedup();
            Some(out)
        }
    }
}

fn check(query: &str, rng: &mut Rng, datasets: usize) {
    let parsed = SparqlParser::new()
        .parse_query(query)
        .unwrap_or_else(|e| panic!("{e}\n{query}"));
    for set_semantics in [false, true] {
        let report = optimize_with_report(parsed.clone(), Options { set_semantics });
        // None of the test queries uses a feature that is not optimized, so a fallback is a
        // failure of the run-time checks.
        assert_eq!(
            report.fallback, None,
            "set_semantics={set_semantics}\nquery:\n{query}"
        );
        let optimized = report.query;
        let reparsed = SparqlParser::new()
            .parse_query(&optimized.to_string())
            .unwrap_or_else(|e| panic!("invalid output: {e}\n{query}\n=>\n{optimized}"));
        for _ in 0..datasets {
            let dataset = random_dataset(rng);
            let (Some(mut expected), Some(mut actual)) =
                (evaluate(&parsed, &dataset), evaluate(&reparsed, &dataset))
            else {
                continue;
            };
            if set_semantics {
                expected.dedup();
                actual.dedup();
            }
            assert_eq!(
                expected, actual,
                "set_semantics={set_semantics}\nquery:\n{query}\noptimized:\n{optimized}\ndataset:\n{dataset}"
            );
        }
    }
}

/* ---------------------------------------------------------------------------------------- */
/* Hand-written queries                                                                     */
/* ---------------------------------------------------------------------------------------- */

const QUERIES: &[&str] = &[
    // Optionals of which only one chain is used.
    "PREFIX : <http://example.com/>
     SELECT DISTINCT ?x ?l WHERE {
       ?x :p ?y .
       OPTIONAL { ?x :q ?n }
       OPTIONAL { ?x :r ?c }
       OPTIONAL { ?c :q ?l }
     }",
    // The same without DISTINCT.
    "PREFIX : <http://example.com/>
     SELECT ?x ?l WHERE {
       ?x :p ?y .
       OPTIONAL { ?x :q ?n }
       OPTIONAL { ?x :r ?c }
       OPTIONAL { ?c :q ?l }
     }",
    // An optional that binds a variable used by a FILTER is kept.
    "PREFIX : <http://example.com/>
     SELECT DISTINCT ?x WHERE {
       ?x :p ?y .
       OPTIONAL { ?x :q ?l }
       OPTIONAL { ?x :r ?t }
       FILTER(!BOUND(?l))
     }",
    // BIND and VALUES after the optionals.
    "PREFIX : <http://example.com/>
     SELECT DISTINCT ?x ?name ?val WHERE {
       ?x :p ?y .
       OPTIONAL { ?x :q ?n }
       OPTIONAL { ?x :r ?l }
       VALUES ?x { :a :b }
       BIND(\"n\" AS ?name)
       BIND(?n AS ?val)
     }",
    // Optional with a filter inside.
    "PREFIX : <http://example.com/>
     SELECT DISTINCT ?x WHERE {
       ?x :p ?y .
       OPTIONAL { ?x :q ?z FILTER(?z != :a) }
     }",
    // Optional whose variables are all certain on the left: dropped even if projected.
    "PREFIX : <http://example.com/>
     SELECT DISTINCT ?x ?y WHERE { ?x :p ?y OPTIONAL { ?y :q ?x } }",
    // Subqueries.
    "PREFIX : <http://example.com/>
     SELECT ?x ?y WHERE { { SELECT ?x ?y WHERE { ?x :p ?y } } ?y :q ?z }",
    "PREFIX : <http://example.com/>
     SELECT ?x WHERE { { SELECT ?x WHERE { ?x :p ?y } } ?x :q ?y }",
    "PREFIX : <http://example.com/>
     SELECT ?x WHERE { { SELECT ?x WHERE { ?x :p ?y } } }",
    "PREFIX : <http://example.com/>
     SELECT DISTINCT ?x WHERE { { SELECT DISTINCT ?x ?y WHERE { ?x :p ?y OPTIONAL { ?y :q ?z } } } }",
    "PREFIX : <http://example.com/>
     SELECT ?x ?c WHERE { { SELECT ?x (COUNT(*) AS ?c) WHERE { ?x :p ?y OPTIONAL { ?y :q ?z } } GROUP BY ?x } }",
    "PREFIX : <http://example.com/>
     SELECT * WHERE { { SELECT * WHERE { ?x :p ?y } } OPTIONAL { ?y :q ?z } }",
    // Subquery whose hidden variable is used by a sibling: not flattened.
    "PREFIX : <http://example.com/>
     SELECT ?x ?y WHERE { { SELECT ?x WHERE { ?x :p ?y } } OPTIONAL { ?x :q ?y } }",
    // Blank nodes.
    "PREFIX : <http://example.com/>
     SELECT ?x WHERE { ?x :p [] . { SELECT ?x WHERE { ?x :q _:b . _:b :r ?y } } }",
    "PREFIX : <http://example.com/>
     SELECT DISTINCT ?x WHERE { ?x :p _:b . OPTIONAL { ?x :q ?y } }",
    // UNION and MINUS.
    "PREFIX : <http://example.com/>
     SELECT DISTINCT ?x WHERE { { ?x :p ?y OPTIONAL { ?y :q ?z } } UNION { ?x :q ?y } MINUS { ?x :r ?z } }",
    // ORDER BY on a variable bound by an optional.
    "PREFIX : <http://example.com/>
     SELECT DISTINCT ?x WHERE { ?x :p ?y OPTIONAL { ?x :q ?z } } ORDER BY ?z ?x",
    // Paths. (Queries with EXISTS are not optimized: `queries_with_exists_are_not_optimized`.)
    "PREFIX : <http://example.com/>
     SELECT DISTINCT ?x WHERE { ?x :p+ ?y OPTIONAL { ?y :q ?z } FILTER(?x != :b) }",
    // ASK and CONSTRUCT.
    "PREFIX : <http://example.com/>
     ASK { ?x :p ?y OPTIONAL { ?y :q ?z } }",
    "PREFIX : <http://example.com/>
     CONSTRUCT { ?x :s ?y } WHERE { ?x :p ?y OPTIONAL { ?y :q ?z } OPTIONAL { ?x :r ?w } }",
    // From query-util.test.ts ("Double subquery + subquery"), with smaller limits.
    "PREFIX : <http://example.com/>
     SELECT DISTINCT ?this ?__propName ?__propVal {
       VALUES ?__propName { \"q\" \"r\" }
       { SELECT DISTINCT ?this WHERE {
           SELECT ?this WHERE {
             ?this :p :a .
             OPTIONAL { ?this :q ?q . }
             OPTIONAL { ?this :r ?r . }
           } ORDER BY ?this
         } ORDER BY ?this LIMIT 10 OFFSET 0 }
       { SELECT * WHERE {
           ?this :p :a .
           OPTIONAL { ?this :q ?q . }
           OPTIONAL { ?this :r ?r . }
       } }
       BIND(IF(?__propName = \"q\", ?q, IF(?__propName = \"r\", ?r, \"N/A\")) AS ?__propVal)
       FILTER ( BOUND(?__propVal) )
     } LIMIT 100000",
];

#[test]
fn hand_written_queries() {
    let mut rng = Rng(0x9E3779B97F4A7C15);
    for q in QUERIES {
        check(q, &mut rng, 60);
    }
}

#[test]
fn optional_chain_is_dropped() {
    let q = SparqlParser::new().parse_query(QUERIES[0]).unwrap();
    let out = optimize(q, Options::default()).to_string();
    assert!(!out.contains("?n"), "{out}");
    assert!(out.contains("?c") && out.contains("?l"), "{out}");
}

#[test]
fn optionals_without_distinct_are_kept_by_default() {
    let q = SparqlParser::new().parse_query(QUERIES[1]).unwrap();
    let out = optimize(q.clone(), Options::default()).to_string();
    assert!(out.contains("?n"), "{out}");
    let out = optimize(
        q,
        Options {
            set_semantics: true,
        },
    )
    .to_string();
    assert!(!out.contains("?n"), "{out}");
}

#[test]
fn queries_with_exists_are_not_optimized() {
    for q in [
        "PREFIX : <http://example.com/>
         SELECT DISTINCT ?x WHERE { ?x :p ?y OPTIONAL { ?x :q ?z } FILTER EXISTS { ?x :r ?w } }",
        "PREFIX : <http://example.com/>
         SELECT DISTINCT ?x WHERE { ?x :p ?y OPTIONAL { ?x :q ?z } BIND(NOT EXISTS { ?y :r ?x } AS ?b) }",
        "PREFIX : <http://example.com/>
         ASK { { SELECT ?x { ?x :p ?y } } OPTIONAL { ?x :q ?z FILTER NOT EXISTS { ?z :r ?x } } }",
    ] {
        let q = SparqlParser::new().parse_query(q).unwrap();
        for set_semantics in [false, true] {
            let report = optimize_with_report(q.clone(), Options { set_semantics });
            assert_eq!(report.fallback, Some(Fallback::UnsupportedExpression));
            assert_eq!(report.query, q);
        }
    }
}

#[test]
fn subqueries_are_flattened() {
    for (q, expected_selects) in [
        (QUERIES[6], 1),
        (QUERIES[7], 2),
        (QUERIES[8], 1),
        (QUERIES[12], 2),
    ] {
        let q = SparqlParser::new().parse_query(q).unwrap();
        let out = optimize(q, Options::default()).to_string();
        assert_eq!(out.matches("SELECT").count(), expected_selects, "{out}");
    }
}

/* ---------------------------------------------------------------------------------------- */
/* Random queries                                                                           */
/* ---------------------------------------------------------------------------------------- */

struct Gen<'a> {
    rng: &'a mut Rng,
    binds: usize,
}

const VARS: &[&str] = &["?x", "?y", "?z", "?w"];
const CONSTS: &[&str] = &[":a", ":b", ":c"];
const PREDS: &[&str] = &[":p", ":q", ":r"];

impl Gen<'_> {
    fn term(&mut self) -> String {
        if self.rng.chance(80) {
            self.rng.pick(VARS).to_owned()
        } else {
            self.rng.pick(CONSTS).to_owned()
        }
    }

    fn triple(&mut self) -> String {
        let p = if self.rng.chance(10) {
            self.rng.pick(VARS).to_owned()
        } else {
            self.rng.pick(PREDS).to_owned()
        };
        format!("{} {} {} .", self.term(), p, self.term())
    }

    fn group(&mut self, depth: usize) -> String {
        let mut parts = vec![self.triple()];
        let n = self.rng.below(4);
        for _ in 0..n {
            let part = match self.rng.below(if depth == 0 { 3 } else { 12 }) {
                0 | 1 => self.triple(),
                2 => format!("OPTIONAL {{ {} }}", self.triple()),
                3 | 4 => format!("OPTIONAL {{ {} }}", self.group(depth - 1)),
                5 => format!(
                    "{{ {} }} UNION {{ {} }}",
                    self.group(depth - 1),
                    self.group(depth - 1)
                ),
                6 => {
                    let v = self.rng.pick(VARS);
                    match self.rng.below(4) {
                        0 => format!("FILTER(BOUND({v}))"),
                        1 => format!("FILTER(!BOUND({v}))"),
                        2 => format!("FILTER({v} != {})", self.rng.pick(CONSTS)),
                        _ => format!("FILTER({v} = {})", self.rng.pick(VARS)),
                    }
                }
                7 => {
                    self.binds += 1;
                    let src = self.term();
                    format!("BIND({src} AS ?b{})", self.binds)
                }
                8 => format!("MINUS {{ {} }}", self.group(depth - 1)),
                9 => format!(
                    "VALUES {} {{ {} UNDEF {} }}",
                    self.rng.pick(VARS),
                    self.rng.pick(CONSTS),
                    self.rng.pick(CONSTS)
                ),
                10 => self.subquery(depth - 1),
                // A property path (queries with EXISTS are not optimized, so the generator
                // does not produce them).
                _ => format!(
                    "{} {}+ {} .",
                    self.term(),
                    self.rng.pick(PREDS),
                    self.term()
                ),
            };
            parts.push(part);
        }
        parts.join(" ")
    }

    fn projection(&mut self) -> String {
        if self.rng.chance(20) {
            return "*".to_owned();
        }
        let mut vs: Vec<&str> = VARS
            .iter()
            .copied()
            .filter(|_| self.rng.chance(50))
            .collect();
        if vs.is_empty() {
            vs.push(VARS[0]);
        }
        vs.join(" ")
    }

    fn subquery(&mut self, depth: usize) -> String {
        let distinct = if self.rng.chance(30) { "DISTINCT " } else { "" };
        let proj = self.projection();
        let body = self.group(depth);
        format!("{{ SELECT {distinct}{proj} WHERE {{ {body} }} }}")
    }

    fn query(&mut self) -> String {
        let body = self.group(2);
        let q = match self.rng.below(10) {
            0 => format!("ASK {{ {body} }}"),
            1 => format!("CONSTRUCT {{ ?x :s ?y }} WHERE {{ {body} }}"),
            _ => {
                let distinct = if self.rng.chance(50) { "DISTINCT " } else { "" };
                let proj = self.projection();
                let order = if self.rng.chance(20) {
                    " ORDER BY ?y"
                } else {
                    ""
                };
                format!("SELECT {distinct}{proj} WHERE {{ {body} }}{order}")
            }
        };
        format!("PREFIX : <{EX}> {q}")
    }
}

#[test]
fn random_queries() {
    // `RANDOM_QUERIES=n` runs a longer campaign.
    let n: usize = std::env::var("RANDOM_QUERIES")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(1500);
    let seed: u64 = std::env::var("RANDOM_SEED")
        .ok()
        .and_then(|n| n.parse().ok())
        .unwrap_or(0x2545F4914F6CDD1D);
    let mut rng = Rng(seed);
    let mut checked = 0;
    for _ in 0..n {
        let text = {
            let mut g = Gen {
                rng: &mut rng,
                binds: 0,
            };
            g.query()
        };
        if SparqlParser::new().parse_query(&text).is_err() {
            continue;
        }
        check(&text, &mut rng, 12);
        checked += 1;
    }
    assert!(
        checked * 3 > n * 2,
        "only {checked} of {n} queries were valid"
    );
}
