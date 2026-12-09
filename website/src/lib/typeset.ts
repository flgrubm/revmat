/**
 * The typesetting of a page's text, on the HTML tree, after the formulas
 * are MathML (src/lib/markdown.ts). Modest on purpose: what a careful
 * copy-editor would do, nothing that changes words.
 *
 *   - `smartPunctuation`: typographic quotes and apostrophes, `…` for three
 *     dots, and a spaced em dash tied to the word before it;
 *   - `finishText`: ties (no-break spaces) between a word that numbers and
 *     its number ("Theorem III.7.2", "Chapter III", "§ IV.1"), between an
 *     initial and a name, and between a word and a one-symbol formula after
 *     it; and each formula glued to the punctuation that touches it, since
 *     browsers allow a line break on both sides of a <math>, even before a
 *     comma.
 *
 * Code, formulas, figures and raw HTML are left as they are.
 */
import type { Element, ElementContent, Root, Text } from "hast";

/** The class of the span that holds an inline formula. */
export const FORMULA = "formula";

/** Elements whose text is not prose. */
const NOT_PROSE = new Set(["code", "pre", "kbd", "samp", "script", "style", "svg", "math"]);

/** Elements that start a new run of text: quotes do not pair across them. */
const BLOCKS = new Set([
  "blockquote",
  "br",
  "caption",
  "dd",
  "div",
  "dt",
  "figcaption",
  "figure",
  "h1",
  "h2",
  "h3",
  "h4",
  "h5",
  "h6",
  "li",
  "ol",
  "p",
  "section",
  "table",
  "td",
  "th",
  "tr",
  "ul",
]);

function classesOf(node: Element): string[] {
  return (node.properties["className"] as string[] | undefined) ?? [];
}

function opaque(node: Element): boolean {
  if (NOT_PROSE.has(node.tagName)) return true;
  const cls = classesOf(node);
  return cls.includes(FORMULA) || cls.includes("math-display") || cls.includes("figure");
}

function visitProse(
  node: Root | Element,
  on: { text: (t: Text) => void; atom: () => void; block: () => void },
) {
  for (const child of node.children) {
    if (child.type === "text") on.text(child);
    else if ((child as { type: string }).type === "raw") on.atom();
    else if (child.type === "element") {
      if (opaque(child)) {
        on.atom();
        continue;
      }
      const block = BLOCKS.has(child.tagName);
      if (block) on.block();
      visitProse(child, on);
      if (block) on.block();
    }
  }
}

const WORD_END = /[\p{L}\p{N}\p{M})\]}.,;:!?*%’”…]/u;
const OPENING = /[\s([{‘“—–/-]/u;

/**
 * A text's quotes, apostrophes and ellipses, typographically, given the
 * character before it. Returns the text and its last character.
 */
export function smarten(text: string, before: string): [string, string] {
  let out = "";
  let prev = before;
  for (let i = 0; i < text.length; i++) {
    const c = text[i] ?? "";
    const next = text[i + 1] ?? "";
    if (c === "'") {
      out += WORD_END.test(prev) ? "’" : /[\p{L}\p{N}]/u.test(next) ? "‘" : "’";
    } else if (c === '"') {
      out += prev === "" || OPENING.test(prev) ? "“" : "”";
    } else if (c === "." && text.startsWith("...", i)) {
      out += "…";
      i += 2;
    } else out += c;
    prev = out.at(-1) ?? prev;
  }
  out = out.replace(/ —(?= |$)/g, " —");
  return [out, prev];
}

/** Quotes, apostrophes, ellipses and em dashes in the tree's prose. */
export function smartPunctuation(tree: Root | Element) {
  let prev = " ";
  visitProse(tree, {
    text: (t) => {
      const [value, last] = smarten(t.value, prev);
      t.value = value;
      if (value !== "") prev = last;
    },
    atom: () => {
      prev = "x";
    },
    block: () => {
      prev = " ";
    },
  });
}

/** A string's quotes, for text outside a tree (a title, a summary). */
export function smartString(text: string): string {
  return smarten(text, " ")[0];
}

const NBSP = " ";

const NUMBERED =
  /(?<![\p{L}])((?:[Tt]heorems?|[Ll]emmas?|[Dd]efinitions?|[Cc]orollar(?:y|ies)|[Pp]ropositions?|[Cc]hapters?|[Ss]ections?|[Ee]xercises?|[Ee]xamples?|[Rr]emarks?|[Ff]igures?|[Tt]ables?|[Pp]ages?|[Ss]teps?|[Ll]ayers?|pp?\.|§)) (?=[\dIVX§]|[A-Z]\.?\d)/gu;
const INITIAL = /(?<![\p{L}.])(\p{Lu}\.) (?=\p{Lu}[\p{Ll}’'])/gu;

/** Ties and formulas glued to their punctuation; run after the tree is
 * complete. */
export function finishText(tree: Root) {
  ties(tree);
  glue(tree);
}

function ties(node: Root | Element) {
  node.children.forEach((child, i) => {
    if (child.type === "element") {
      if (!opaque(child)) ties(child);
      return;
    }
    if (child.type !== "text") return;
    let value = child.value.replace(NUMBERED, `$1${NBSP}`).replace(INITIAL, `$1${NBSP}`);
    // A word and a one-symbol formula after it: "the set $X$".
    const next = node.children[i + 1];
    if (next?.type === "element" && classesOf(next).includes(FORMULA)) {
      const symbols = (next.data as { symbols?: string } | undefined)?.symbols ?? "";
      if ([...symbols].length <= 2) value = value.replace(/(\p{L}) $/u, `$1${NBSP}`);
    }
    child.value = value;
  });
}

const LEADING = /^[^ \t\n]+/;
const TRAILING = /[^ \t\n]+$/;

function glue(node: Root | Element) {
  for (let i = 0; i < node.children.length; i++) {
    const child = node.children[i];
    if (child?.type !== "element") continue;
    if (!classesOf(child).includes(FORMULA)) {
      if (!opaque(child)) glue(child);
      continue;
    }
    const before = node.children[i - 1];
    const after = node.children[i + 1];
    const lead = before?.type === "text" ? (TRAILING.exec(before.value)?.[0] ?? "") : "";
    const trail = after?.type === "text" ? (LEADING.exec(after.value)?.[0] ?? "") : "";
    if (!lead && !trail) continue;
    if (lead && before?.type === "text") before.value = before.value.slice(0, -lead.length);
    if (trail && after?.type === "text") after.value = after.value.slice(trail.length);
    const text = (value: string): ElementContent[] => (value ? [{ type: "text", value }] : []);
    const tie: Element = {
      type: "element",
      tagName: "span",
      properties: { className: ["math-tie"] },
      children: [...text(lead), child, ...text(trail)],
    };
    node.children[i] = tie;
  }
}
