/**
 * The bibliography, docs/references.bib, which the docstrings and the
 * site's pages cite by key ("[Simpson2009], Theorem III.7.2"). The site
 * lists it at /references/, each entry at the anchor of its key, and links
 * a bracketed key in a page there.
 *
 * The parser reads what the file holds: `@type{key, field = {value}, …}`
 * with braced or quoted values, LaTeX accents (`{\'a}`), `--` for an en
 * dash and inline maths (`$\Sigma^0_1$`, set by the caller).
 */
import { readRepo } from "./repo";

export const BIB = "docs/references.bib";

export interface BibEntry {
  type: string;
  key: string;
  fields: Record<string, string>;
}

/** The value of a field: from after `=` to the comma or brace that ends it. */
function readValue(text: string, from: number): { value: string; end: number } {
  let i = from;
  while (/\s/.test(text[i] ?? "")) i++;
  const c = text[i];
  if (c === "{") {
    let depth = 0;
    const start = i + 1;
    for (; i < text.length; i++) {
      if (text[i] === "{") depth++;
      else if (text[i] === "}") {
        depth--;
        if (depth === 0) return { value: text.slice(start, i), end: i + 1 };
      }
    }
    throw new Error(`${BIB}: unbalanced braces`);
  }
  if (c === '"') {
    const end = text.indexOf('"', i + 1);
    return { value: text.slice(i + 1, end), end: end + 1 };
  }
  const m = /^[^,}\s]+/.exec(text.slice(i));
  return { value: m?.[0] ?? "", end: i + (m?.[0].length ?? 0) };
}

export function parseBib(text: string): BibEntry[] {
  const entries: BibEntry[] = [];
  for (const m of text.matchAll(/@(\w+)\s*\{\s*([^,\s]+)\s*,/g)) {
    const type = (m[1] ?? "").toLowerCase();
    const key = m[2] ?? "";
    const fields: Record<string, string> = {};
    let i = m.index + m[0].length;
    for (;;) {
      const field = /^\s*(\w+)\s*=/.exec(text.slice(i));
      if (!field) break;
      const { value, end } = readValue(text, i + field[0].length);
      fields[(field[1] ?? "").toLowerCase()] = value.replace(/\s+/g, " ").trim();
      i = end;
      const comma = /^\s*,/.exec(text.slice(i));
      if (!comma) break;
      i += comma[0].length;
    }
    entries.push({ type, key, fields });
  }
  return entries;
}

const ACCENTS: Record<string, Record<string, string>> = {
  "'": { a: "á", e: "é", i: "í", o: "ó", u: "ú", y: "ý", A: "Á", E: "É", O: "Ó", c: "ć" },
  "`": { a: "à", e: "è", i: "ì", o: "ò", u: "ù" },
  '"': { a: "ä", e: "ë", i: "ï", o: "ö", u: "ü", A: "Ä", O: "Ö", U: "Ü" },
  "^": { a: "â", e: "ê", i: "î", o: "ô", u: "û" },
  "~": { a: "ã", n: "ñ", o: "õ" },
  v: { c: "č", s: "š", z: "ž", r: "ř", e: "ě", C: "Č", S: "Š", Z: "Ž" },
};

/** A field's text: accents, dashes and ties as characters, braces gone;
 * maths (`$…$`) is left for the caller. */
export function bibText(value: string): string {
  return value
    .replace(/\{?\\([`'"^~]|v )\{?([A-Za-z])\}?\}?/g, (all, accent: string, letter: string) => {
      const table = ACCENTS[accent.trim()];
      return table?.[letter] ?? all;
    })
    .replace(/---/g, "—")
    .replace(/--/g, "–")
    .replace(/~/g, " ")
    .replace(/(?<!\\)[{}]/g, "");
}

/** "Simpson, Stephen G. and Smith, Rick L." → "Stephen G. Simpson and Rick L. Smith". */
export function authors(value: string): string {
  const names = bibText(value)
    .split(/\s+and\s+/)
    .map((name) => {
      const parts = name.split(",").map((p) => p.trim());
      if (parts.length === 3) return `${parts[2]} ${parts[0]}, ${parts[1]}`;
      if (parts.length === 2) return `${parts[1]} ${parts[0]}`;
      return name.trim();
    });
  if (names.length <= 2) return names.join(" and ");
  return `${names.slice(0, -1).join(", ")} and ${names.at(-1)}`;
}

let cached: BibEntry[] | undefined;

/** The repository's bibliography, read once. */
export function bibliography(): BibEntry[] {
  cached ??= parseBib(readRepo(BIB));
  return cached;
}
