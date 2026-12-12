export interface Example {
  title: string;
  /** What the optimizer does with it, shown under the editor. */
  note: string;
  query: string;
  setSemantics?: boolean;
}

const PREFIXES = `PREFIX ex: <http://example.org/>
PREFIX rdf: <http://www.w3.org/1999/02/22-rdf-syntax-ns#>
`;

export const EXAMPLES: Example[] = [
  {
    title: "Unused OPTIONAL (DISTINCT)",
    note: "?email is never used and ?person is always bound by the required part, so the OPTIONAL is dropped.",
    query: `${PREFIXES}
SELECT DISTINCT ?person WHERE {
  ?person a ex:Person .
  OPTIONAL { ?person ex:email ?email }
}`,
  },
  {
    title: "Used OPTIONAL is kept",
    note: "?email is projected, so the OPTIONAL changes the results and stays.",
    query: `${PREFIXES}
SELECT DISTINCT ?person ?email WHERE {
  ?person a ex:Person .
  OPTIONAL { ?person ex:email ?email }
}`,
  },
  {
    title: "OPTIONAL without DISTINCT",
    note: "Without DISTINCT, dropping the OPTIONAL can change how often a result appears, so it is kept. Tick “set semantics” to drop it anyway.",
    query: `${PREFIXES}
SELECT ?person WHERE {
  ?person a ex:Person .
  OPTIONAL { ?person ex:email ?email }
}`,
  },
  {
    title: "OPTIONAL that can bind a shared variable",
    note: "The OPTIONAL comes first, so ?x may be unbound when it is evaluated: it can bind ?x and is kept.",
    query: `${PREFIXES}
SELECT DISTINCT ?x WHERE {
  OPTIONAL { ?x ex:p ?y }
  ?x a ex:C .
}`,
  },
  {
    title: "Flatten a subquery",
    note: "The subquery hides no variable that is used outside it, so its projection is removed.",
    query: `${PREFIXES}
SELECT ?person ?name WHERE {
  ?person ex:worksFor ?org .
  {
    SELECT ?person ?name WHERE { ?person ex:name ?name }
  }
}`,
  },
  {
    title: "Subquery that hides a variable",
    note: "The subquery hides ?name, which its sibling also uses. Flattening would join on ?name, so the subquery stays.",
    query: `${PREFIXES}
SELECT ?person ?org WHERE {
  ?person ex:worksFor ?org .
  { SELECT ?person WHERE { ?person ex:name ?name } }
  ?org ex:name ?name .
}`,
  },
  {
    title: "Unused BIND",
    note: "?age is computed but never used, so the BIND is removed.",
    query: `${PREFIXES}
SELECT ?person WHERE {
  ?person ex:born ?year .
  BIND(2026 - ?year AS ?age)
}`,
  },
  {
    title: "Nested DISTINCT",
    note: "The inner DISTINCT is redundant under the outer one, and the subquery is flattened.",
    query: `${PREFIXES}
SELECT DISTINCT ?x WHERE {
  { SELECT DISTINCT ?x WHERE { ?x ex:p ?y } }
}`,
  },
  {
    title: "ASK",
    note: "ASK only asks whether there is a result, so the OPTIONAL is dropped.",
    query: `${PREFIXES}
ASK {
  ?x a ex:C .
  OPTIONAL { ?x ex:label ?label }
}`,
  },
];
