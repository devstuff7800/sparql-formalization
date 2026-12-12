import init, { normalize, optimize } from "../pkg/sparql_optimizer.js";
import { diffLines } from "./diff";
import { EXAMPLES } from "./examples";
import { extractPrefixes, formatQuery } from "./format";

const $ = <T extends HTMLElement>(id: string) => document.getElementById(id) as T;

const input = $<HTMLTextAreaElement>("input");
const output = $<HTMLPreElement>("output");
const status = $<HTMLSpanElement>("status");
const note = $<HTMLParagraphElement>("note");
const copyButton = $<HTMLButtonElement>("copy");
const exampleSelect = $<HTMLSelectElement>("example");
const setSemantics = $<HTMLInputElement>("set-semantics");
const usePrefixes = $<HTMLInputElement>("prefixes");
const pretty = $<HTMLInputElement>("pretty");
const showDiff = $<HTMLInputElement>("diff");

/** The optimized query as displayed, for the copy button. */
let lastOptimized = "";

function setStatus(text: string, kind: "changed" | "unchanged" | "error" | "") {
  status.textContent = text;
  status.className = `badge ${kind}`;
}

function errorMessage(e: unknown): string {
  return e instanceof Error ? e.message : String(e);
}

function run() {
  const query = input.value;
  saveState();
  if (query.trim() === "") {
    output.textContent = "";
    lastOptimized = "";
    copyButton.disabled = true;
    setStatus("Empty", "");
    return;
  }

  let normalized: string;
  let optimized: string;
  const start = performance.now();
  try {
    normalized = normalize(query);
    optimized = optimize(query, setSemantics.checked);
  } catch (e) {
    output.replaceChildren(errorLine(errorMessage(e)));
    lastOptimized = "";
    copyButton.disabled = true;
    setStatus("Parse error", "error");
    return;
  }
  const ms = performance.now() - start;

  const display = {
    prefixes: usePrefixes.checked ? extractPrefixes(query) : undefined,
    pretty: pretty.checked,
  };
  const before = formatQuery(normalized, display);
  const after = formatQuery(optimized, display);
  lastOptimized = after;
  copyButton.disabled = false;

  const changed = normalized !== optimized;
  setStatus(`${changed ? "Optimized" : "No change"} · ${ms < 0.1 ? "<0.1" : ms.toFixed(1)} ms`, changed ? "changed" : "unchanged");

  if (showDiff.checked) {
    output.replaceChildren(
      ...diffLines(before.split("\n"), after.split("\n")).map(({ op, text }) => {
        const line = document.createElement("span");
        line.className = `line ${op}`;
        line.textContent = `${op === "add" ? "+" : op === "del" ? "-" : " "} ${text}\n`;
        return line;
      }),
    );
  } else {
    output.textContent = after;
  }
}

function errorLine(message: string): HTMLElement {
  const el = document.createElement("span");
  el.className = "error";
  el.textContent = message;
  return el;
}

/* State in the URL hash, so a query can be shared by its link. */

function saveState() {
  const params = new URLSearchParams();
  params.set("q", input.value);
  if (setSemantics.checked) params.set("set", "1");
  history.replaceState(null, "", `#${params}`);
}

function loadState(): boolean {
  const params = new URLSearchParams(location.hash.slice(1));
  const q = params.get("q");
  if (q === null) return false;
  input.value = q;
  setSemantics.checked = params.get("set") === "1";
  return true;
}

function loadExample(index: number) {
  const example = EXAMPLES[index];
  input.value = example.query;
  setSemantics.checked = example.setSemantics ?? false;
  note.textContent = example.note;
  note.hidden = false;
  run();
}

/* Wiring */

EXAMPLES.forEach((example, i) => exampleSelect.add(new Option(example.title, String(i))));
exampleSelect.addEventListener("change", () => {
  if (exampleSelect.value !== "") loadExample(Number(exampleSelect.value));
});

let pending: number | undefined;
input.addEventListener("input", () => {
  // Editing makes the example's note stale.
  note.hidden = true;
  exampleSelect.value = "";
  clearTimeout(pending);
  pending = window.setTimeout(run, 120);
});

// Tab indents instead of leaving the editor.
input.addEventListener("keydown", (e) => {
  if (e.key !== "Tab" || e.shiftKey || e.ctrlKey || e.altKey || e.metaKey) return;
  e.preventDefault();
  input.setRangeText("  ", input.selectionStart, input.selectionEnd, "end");
  input.dispatchEvent(new Event("input"));
});

for (const box of [setSemantics, usePrefixes, pretty, showDiff]) box.addEventListener("change", run);

copyButton.addEventListener("click", async () => {
  await navigator.clipboard.writeText(lastOptimized);
  copyButton.textContent = "Copied";
  setTimeout(() => (copyButton.textContent = "Copy"), 1200);
});

try {
  await init();
} catch (e) {
  setStatus("Failed to load WebAssembly", "error");
  output.replaceChildren(errorLine(errorMessage(e)));
  throw e;
}
if (!loadState()) {
  exampleSelect.value = "0";
  loadExample(0);
} else {
  run();
}
input.focus();
