/**
 * The API documentation that doc-gen4 writes (`docs` in the repository's
 * shell, into .lake/build/doc), read at build time to link the site's pages
 * to it and to quote declarations from the repository. The site publishes
 * that directory unchanged at /docs/ (the workflow copies it in), so a link
 * is `<base>docs/` followed by doc-gen4's own address.
 *
 * Two files of doc-gen4's are read:
 *   - declarations/declaration-data.bmp, JSON despite its name: every
 *     declaration it documents (the library's, Foundation's, Mathlib's and
 *     Lean core's) with its `docLink`, and every module with its `url`;
 *   - a module's page, `ReverseMath/Principles/KL.html`, whose declarations
 *     each carry a source link ending in `#L<start>-L<end>`: the lines the
 *     declaration occupies in the module's file.
 *
 * Without the docs (the nix sandbox, a fresh clone) `available` is false:
 * links keep their words and quoted declarations are placeholders. With
 * REQUIRE_LEAN_DOCS=1 (CI) missing docs and unknown names fail the build.
 */
import { existsSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { GITHUB, LEAN_DOCS_DIR, REQUIRE_LEAN_DOCS, readRepo, repoHas, withBase } from "./repo";

/** The library's root namespace and module, which names may omit. */
export const ROOT = "ReverseMath";

interface DeclarationData {
  declarations: Record<string, { docLink: string; kind: string }>;
  modules: Record<string, { url: string }>;
}

export interface Target {
  kind: "declaration" | "module";
  /** The full name. */
  name: string;
  /** doc-gen4's address, relative to its root: `ReverseMath/Principles/KL.html#…`. */
  link: string;
  /** For a declaration: theorem, def, class, structure, instance, … */
  declKind?: string;
}

export interface Source {
  name: string;
  module: string;
  /** From the repository's root: `ReverseMath/Principles/KL.lean`. */
  path: string;
  start: number;
  end: number;
  /** The lines start..end of the file, as they are in the working tree. */
  code: string;
}

export class SourceError extends Error {}

function decodeEntities(text: string): string {
  return text
    .replaceAll("&lt;", "<")
    .replaceAll("&gt;", ">")
    .replaceAll("&quot;", '"')
    .replaceAll("&#39;", "'")
    .replaceAll("&#x27;", "'")
    .replaceAll("&amp;", "&");
}

/** The source lines of every declaration on a module page of doc-gen4's. */
export function sourceRanges(html: string): Map<string, { start: number; end: number }> {
  const out = new Map<string, { start: number; end: number }>();
  const decl =
    /<div class="decl[^"]*" id="([^"]+)">\s*<div class="[a-z_]+">\s*<div class="gh_link"><a href="[^"]*#L(\d+)-L(\d+)">/g;
  for (const m of html.matchAll(decl)) {
    out.set(decodeEntities(m[1] ?? ""), { start: Number(m[2]), end: Number(m[3]) });
  }
  return out;
}

/** The last component of a name: `ReverseMath.RCA₀.kl_iff_aca` → `kl_iff_aca`. */
export function shortName(name: string): string {
  const guillemets = /«([^»]*)»$/.exec(name);
  if (guillemets) return guillemets[1] ?? name;
  return name.split(".").at(-1) ?? name;
}

const KEYWORD =
  /^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|unsafe|nonrec|public|scoped)\s+)*(?:theorem|lemma|def|abbrev|structure|class(?:\s+inductive)?|instance|inductive|opaque|axiom|irreducible_def)\b(?:\s*\([^)]*\))?\s+(\S+)/;

/** The code with its comments and strings blanked out, line structure kept. */
export function blankComments(code: string): string {
  let out = "";
  let i = 0;
  const blank = (text: string) => text.replace(/[^\n]/g, " ");
  while (i < code.length) {
    if (code.startsWith("--", i)) {
      const nl = code.indexOf("\n", i);
      const end = nl === -1 ? code.length : nl;
      out += blank(code.slice(i, end));
      i = end;
    } else if (code.startsWith("/-", i)) {
      const from = i;
      let nest = 0;
      while (i < code.length) {
        if (code.startsWith("/-", i)) {
          nest++;
          i += 2;
        } else if (code.startsWith("-/", i)) {
          nest--;
          i += 2;
          if (nest === 0) break;
        } else i++;
      }
      out += blank(code.slice(from, i));
    } else if (code[i] === '"') {
      const from = i;
      i++;
      while (i < code.length && code[i] !== '"') i += code[i] === "\\" ? 2 : 1;
      i++;
      out += `"${blank(code.slice(from + 1, i - 1))}"`;
    } else {
      out += code[i];
      i++;
    }
  }
  return out;
}

/**
 * Checks that `code`, read from the working tree at doc-gen4's lines, is the
 * declaration `name`: its first declaration keyword is followed by a name
 * that ends in the short name. Fails when the file changed since the docs
 * were built.
 */
export function checkSource(name: string, code: string, where: string): void {
  const short = shortName(name);
  const header = blankComments(code)
    .split("\n")
    .map((line) => KEYWORD.exec(line.trim()))
    .find((m) => m !== null);
  const written = header?.[1]?.replace(/[:({[]$/, "") ?? "";
  if (written !== short && !written.endsWith(`.${short}`)) {
    throw new SourceError(
      `${where}: the API docs place ${name} at lines that do not declare it` +
        ` (found ${header ? `\`${written}\`` : "no declaration"}): the sources changed since the docs were built; rebuild the docs (\`docs\`)`,
    );
  }
}

/**
 * The statement of a declaration: its source up to the first `:=` (or
 * `where`, or a `|` that starts a line) outside brackets, comments and
 * strings, after the declaration's keyword.
 */
export function statementOf(code: string): string {
  const plain = blankComments(code);
  let startAt = 0;
  let offset = 0;
  for (const line of plain.split("\n")) {
    if (KEYWORD.test(line.trim())) {
      startAt = offset;
      break;
    }
    offset += line.length + 1;
  }
  const open = "([{⟨⦃⟦⟪";
  const close = ")]}⟩⦄⟧⟫";
  let depth = 0;
  for (let i = startAt; i < plain.length; i++) {
    const c = plain[i] ?? "";
    if (open.includes(c)) depth++;
    else if (close.includes(c)) depth--;
    else if (depth === 0) {
      if (plain.startsWith(":=", i)) return code.slice(0, i).trimEnd();
      if (/^\swhere\b/.test(plain.slice(i, i + 7))) return code.slice(0, i).trimEnd();
      if (c === "\n" && /^\n\s*\|/.test(plain.slice(i, i + 40))) return code.slice(0, i).trimEnd();
    }
  }
  return code.trimEnd();
}

/** The statement without the docstring and the attributes above it: from the
 * line that has the declaration's keyword. */
export function signatureOf(code: string): string {
  const statement = statementOf(code);
  const lines = blankComments(statement).split("\n");
  const at = lines.findIndex((line) => KEYWORD.test(line.trim()));
  return at < 0 ? statement : statement.split("\n").slice(at).join("\n");
}

export class LeanDocs {
  readonly available: boolean;
  private data: DeclarationData | undefined;
  private ranges = new Map<string, Map<string, { start: number; end: number }>>();

  readonly dir: string;

  constructor(dir: string = LEAN_DOCS_DIR) {
    this.dir = dir;
    const index = join(dir, "declarations", "declaration-data.bmp");
    this.available = existsSync(index);
    if (this.available) {
      const data = JSON.parse(readFileSync(index, "utf8")) as DeclarationData;
      if (typeof data.declarations !== "object" || typeof data.modules !== "object")
        throw new Error(`${index}: not doc-gen4's index of declarations`);
      this.data = data;
    } else if (REQUIRE_LEAN_DOCS) {
      throw new Error(
        `REQUIRE_LEAN_DOCS=1, but there are no API docs at ${dir} (build them with \`docs\`; the website shell links them)`,
      );
    }
  }

  /** A declaration or module by its full name, or by its name without `ReverseMath.`. */
  find(name: string): Target | undefined {
    if (!this.data) return undefined;
    for (const full of [`${ROOT}.${name}`, name]) {
      const d = this.data.declarations[full];
      if (d) {
        return {
          kind: "declaration",
          name: full,
          link: d.docLink.replace(/^\.\//, ""),
          declKind: d.kind,
        };
      }
    }
    for (const full of name === ROOT ? [ROOT] : [`${ROOT}.${name}`, name]) {
      const m = this.data.modules[full];
      if (m) return { kind: "module", name: full, link: m.url.replace(/^\.\//, "") };
    }
    return undefined;
  }

  /** A declaration or module by its exact full name, as `lean:` links and
   * `decl=` give it. */
  exact(name: string): Target | undefined {
    const t = this.find(name);
    return t?.name === name ? t : undefined;
  }

  /** A module by its exact full name, as `lean:module:` links give it: some
   * names (`ReverseMath.Model.Definable`) are both a module and a
   * declaration, and `lean:NAME` means the declaration. */
  module(name: string): Target | undefined {
    const m = this.data?.modules[name];
    return m ? { kind: "module", name, link: m.url.replace(/^\.\//, "") } : undefined;
  }

  /** The site's address of a target: under /docs/. */
  href(base: string, target: Target): string {
    return withBase(base, `docs/${target.link}`);
  }

  /** The source of a declaration of the library, from the lines the docs
   * give, checked against the working tree. */
  source(name: string, where: string): Source {
    const target = this.exact(name);
    if (target?.kind !== "declaration") {
      throw new SourceError(`${where}: decl=${name}: no declaration of that name in the API docs`);
    }
    const page = target.link.split("#")[0] ?? "";
    const module = page
      .replace(/\.html$/, "")
      .split("/")
      .join(".");
    if (module !== ROOT && !module.startsWith(`${ROOT}.`)) {
      throw new SourceError(
        `${where}: decl=${name}: declared in ${module}, not in the library; only the library's code is quoted`,
      );
    }
    let ranges = this.ranges.get(page);
    if (!ranges) {
      ranges = sourceRanges(readFileSync(join(this.dir, page), "utf8"));
      this.ranges.set(page, ranges);
    }
    const range = ranges.get(name);
    if (!range) {
      throw new SourceError(
        `${where}: decl=${name}: its module page gives no source lines for it (is it a field or constructor?); rebuild the docs (\`docs\`) if it is new`,
      );
    }
    const path = `${module.split(".").join("/")}.lean`;
    if (!repoHas(path))
      throw new SourceError(`${where}: decl=${name}: ${path} is not in the repository`);
    const lines = readRepo(path).split("\n");
    if (range.end > lines.length) {
      throw new SourceError(
        `${where}: decl=${name}: the docs give lines ${range.start}–${range.end}, but ${path} has ${lines.length}; rebuild the docs (\`docs\`)`,
      );
    }
    const code = lines.slice(range.start - 1, range.end).join("\n");
    checkSource(name, code, `${where}: decl=${name}`);
    return { name, module, path, start: range.start, end: range.end, code };
  }
}

/** The lines of a declaration on GitHub, on the main branch. */
export function githubLines(source: Pick<Source, "path" | "start" | "end">): string {
  return `${GITHUB}/blob/main/${source.path}#L${source.start}-L${source.end}`;
}

let shared: LeanDocs | undefined;

/** The docs at .cache/lean-docs, read once. */
export function leanDocs(): LeanDocs {
  shared ??= new LeanDocs();
  return shared;
}
