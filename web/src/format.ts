// Display helpers for the queries produced by the optimizer.
//
// The optimizer (via spargebra) serializes queries on one line with full IRIs. These
// functions shorten IRIs with the prefixes of the user's query and indent the result. They
// work on tokens, so IRIs, string literals and variables are never split or rewritten.

const RDF_TYPE = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type";

type TokenKind = "iri" | "pname" | "string" | "var" | "word" | "ws" | "punct";
interface Token {
  kind: TokenKind;
  text: string;
}

/** Splits a query into tokens. Unknown characters become one-character `punct` tokens. */
export function tokenize(src: string): Token[] {
  const tokens: Token[] = [];
  let i = 0;
  const push = (kind: TokenKind, end: number) => {
    tokens.push({ kind, text: src.slice(i, end) });
    i = end;
  };
  while (i < src.length) {
    const c = src[i];
    if (/\s/.test(c)) {
      let j = i + 1;
      while (j < src.length && /\s/.test(src[j])) j++;
      push("ws", j);
    } else if (c === "<") {
      // An IRI is `<` … `>` without whitespace; otherwise `<` is the comparison operator.
      const m = /^<[^\s<>"{}|^`\\]*>/.exec(src.slice(i));
      push(m ? "iri" : "punct", i + (m ? m[0].length : 1));
    } else if (c === '"' || c === "'") {
      push("string", stringEnd(src, i));
    } else if ((c === "?" || c === "$") && /[\wÀ-￿]/.test(src[i + 1] ?? "")) {
      let j = i + 1;
      while (j < src.length && /[\w·À-￿]/.test(src[j])) j++;
      push("var", j);
    } else if (/[\wÀ-￿]/.test(c)) {
      let j = i + 1;
      while (j < src.length && /[\wÀ-￿-]/.test(src[j])) j++;
      push("word", j);
    } else {
      push("punct", i + 1);
    }
  }
  return tokens;
}

/** Index just past the string literal starting at `start` (short or long form). */
function stringEnd(src: string, start: number): number {
  const q = src[start];
  const long = src.startsWith(q.repeat(3), start);
  const close = long ? q.repeat(3) : q;
  let j = start + close.length;
  while (j < src.length) {
    if (src[j] === "\\") j += 2;
    else if (src.startsWith(close, j)) return j + close.length;
    else j++;
  }
  return src.length;
}

/** `PREFIX` declarations of a query, as prefix → namespace IRI, in order of appearance. */
export function extractPrefixes(query: string): Map<string, string> {
  const prefixes = new Map<string, string>();
  const tokens = tokenize(query).filter((t) => t.kind !== "ws");
  for (let k = 0; k + 2 < tokens.length; k++) {
    if (tokens[k].kind !== "word" || tokens[k].text.toUpperCase() !== "PREFIX") continue;
    // `PREFIX ex: <…>` tokenizes as word "ex", ":", iri; `PREFIX : <…>` as ":", iri.
    let name = "";
    let n = k + 1;
    if (tokens[n].kind === "word") name = tokens[n++].text;
    if (tokens[n]?.text !== ":" || tokens[n + 1]?.kind !== "iri") continue;
    prefixes.set(name, tokens[n + 1].text.slice(1, -1));
  }
  return prefixes;
}

const LOCAL_NAME = /^([A-Za-z0-9_À-￿]([A-Za-z0-9_.\-·À-￿]*[A-Za-z0-9_\-·À-￿])?)?$/;

const XSD = "http://www.w3.org/2001/XMLSchema#";

/** Literals of these datatypes are written without quotes when their form allows it. */
const SHORT_LITERALS: Record<string, RegExp> = {
  [XSD + "integer"]: /^[+-]?\d+$/,
  [XSD + "decimal"]: /^[+-]?\d*\.\d+$/,
  [XSD + "boolean"]: /^(true|false)$/,
};

/**
 * Makes a query shorter to read: replaces full IRIs by prefixed names where one of
 * `prefixes` applies (longest namespace first), `rdf:type` in predicate position by `a`,
 * and `"1"^^xsd:integer` and the like by `1`. Returns the new tokens and the prefixes used.
 */
function shorten(tokens: Token[], prefixes: Map<string, string>): { tokens: Token[]; used: Set<string> } {
  const byLength = [...prefixes].sort((a, b) => b[1].length - a[1].length);
  const used = new Set<string>();
  const significant = (from: number, step: 1 | -1): Token | undefined => {
    for (let k = from + step; k >= 0 && k < tokens.length; k += step) {
      if (tokens[k].kind !== "ws") return tokens[k];
    }
    return undefined;
  };
  const isTerm = (t?: Token) =>
    t !== undefined &&
    (t.kind === "var" || t.kind === "iri" || t.kind === "pname" || t.kind === "string" || t.text === "]");
  const out: Token[] = [];
  let parens = 0;
  for (let k = 0; k < tokens.length; k++) {
    const t = tokens[k];
    if (t.text === "(") parens++;
    if (t.text === ")") parens--;
    if (t.kind === "string" && tokens[k + 1]?.text === "^" && tokens[k + 2]?.text === "^" && tokens[k + 3]?.kind === "iri") {
      const lexical = t.text.slice(1, -1);
      if (SHORT_LITERALS[tokens[k + 3].text.slice(1, -1)]?.test(lexical)) {
        out.push({ kind: "word", text: lexical });
        k += 3;
        continue;
      }
    }
    if (t.kind !== "iri") {
      out.push(t);
      continue;
    }
    const iri = t.text.slice(1, -1);
    if (iri === RDF_TYPE && parens === 0 && isTerm(significant(k, -1)) && isTerm(significant(k, 1))) {
      out.push({ kind: "word", text: "a" });
      continue;
    }
    const prefix = byLength.find(([, ns]) => iri.startsWith(ns) && LOCAL_NAME.test(iri.slice(ns.length)));
    if (prefix) {
      used.add(prefix[0]);
      out.push({ kind: "pname", text: `${prefix[0]}:${iri.slice(prefix[1].length)}` });
    } else {
      out.push(t);
    }
  }
  return { tokens: out, used };
}

/** Keywords that start a new line inside a group graph pattern. */
const CLAUSES = new Set(["FILTER", "OPTIONAL", "MINUS", "BIND", "VALUES", "GRAPH", "SERVICE"]);
/** Keywords that start a new line after the closing brace of a query's WHERE clause. */
const MODIFIERS = new Set(["GROUP", "HAVING", "ORDER", "LIMIT", "OFFSET"]);

/** Lays tokens out with one triple or clause per line and nested groups indented. */
function layout(tokens: Token[], indentUnit = "  "): string {
  const lines: string[] = [];
  let line = "";
  let depth = 0;
  let parens = 0;
  const newline = () => {
    if (line.trim() !== "") lines.push(indentUnit.repeat(depth) + line.trim());
    line = "";
  };
  const next = (k: number) => {
    for (let j = k + 1; j < tokens.length; j++) if (tokens[j].kind !== "ws") return tokens[j];
    return undefined;
  };
  for (let k = 0; k < tokens.length; k++) {
    const t = tokens[k];
    if (t.kind === "ws") {
      if (line !== "" && !line.endsWith(" ")) line += " ";
      continue;
    }
    const upper = t.kind === "word" ? t.text.toUpperCase() : "";
    if (upper !== "" && parens === 0 && (CLAUSES.has(upper) || MODIFIERS.has(upper))) {
      newline();
    }
    if (t.text === "(") parens++;
    if (t.text === ")") parens = Math.max(0, parens - 1);
    if (parens > 0) {
      // Inside an expression (e.g. FILTER(EXISTS { … })): keep everything on one line.
      line += t.text;
    } else if (t.text === "{") {
      if (next(k)?.text === "}") {
        // Empty group: keep `{ }` on one line.
        line += "{ }";
        while (tokens[k].text !== "}") k++;
        continue;
      }
      line += "{";
      newline();
      depth++;
    } else if (t.text === "}") {
      newline();
      depth = Math.max(0, depth - 1);
      line = "}";
      const n = next(k);
      if (n === undefined || (n.text !== ")" && n.text !== "." && n.text !== "," && n.text.toUpperCase() !== "UNION")) {
        newline();
      }
    } else if (t.text === "." && t.kind === "punct") {
      // Triple terminator (decimals are inside literals or `word` tokens).
      line = line.trimEnd() + " .";
      newline();
    } else {
      // Keep the serializer's own spacing within a line.
      line += t.text;
    }
  }
  newline();
  return lines.join("\n");
}

export interface DisplayOptions {
  /**
   * Shorten IRIs with these prefixes (from the user's query) and declare the ones used;
   * also write `a` and short literals (see `shorten`). Undefined: print as serialized.
   */
  prefixes?: Map<string, string>;
  /** Indent: one triple or clause per line. */
  pretty: boolean;
}

/** Formats a query serialized by the optimizer for display. */
export function formatQuery(query: string, options: DisplayOptions): string {
  let tokens = tokenize(query);
  let header = "";
  if (options.prefixes) {
    const { tokens: shortened, used } = shorten(tokens, options.prefixes);
    tokens = shortened;
    header = [...options.prefixes]
      .filter(([name]) => used.has(name))
      .map(([name, ns]) => `PREFIX ${name}: <${ns}>\n`)
      .join("");
  }
  const body = options.pretty ? layout(tokens) : tokens.map((t) => t.text).join("").trim();
  return header + body;
}
