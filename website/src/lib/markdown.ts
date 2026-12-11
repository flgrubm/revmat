/**
 * The site's Markdown, as website/CONTENT.md describes it to authors,
 * rendered at build time: unified (remark-parse, remark-gfm, remark-math,
 * remark-rehype, rehype-stringify), then these steps on the HTML tree:
 *
 *   - formulas, `$…$` in a line and `$$…$$` on lines of their own, become
 *     MathML (src/lib/math.ts); a displayed one scrolls sideways if it must;
 *   - ` ```lean ` blocks are highlighted (src/lib/highlight.ts), and
 *     ` ```lean decl=NAME ` inserts the declaration's source from the
 *     repository, at the lines the API docs give (src/lib/lean-docs.ts),
 *     with a header that links its entry in the API docs and its lines on
 *     GitHub; `decl=NAME statement` cuts it at its `:=`, and
 *     `decl=NAME signature` leaves out its docstring too;
 *   - ` ```figure NAME ` becomes the figure drawn at build time
 *     (src/figures/); an unknown name fails the build;
 *   - `[text](lean:NAME)` links a declaration's or module's entry in the API
 *     docs, `[text](lean:module:NAME)` a module's (for the names that are
 *     both, such as `ReverseMath.Model.Definable`); inline code that is exactly a declaration's or module's name,
 *     in full or without `ReverseMath.`, links there by itself, the first
 *     time in each section;
 *   - a bracketed key of docs/references.bib, `[Simpson2009]`, links the
 *     references page; a bracketed key that looks like one but is not in the
 *     file fails the build;
 *   - links from the site's root, `/guide/systems/`, get the base path;
 *   - headings get ids and anchors and make the page's list of sections;
 *     tables scroll sideways inside a region of their own, and on a phone
 *     their rows are stacked (`tableCells`);
 *   - the prose is typeset (src/lib/typeset.ts).
 *
 * Without the API docs, names keep their words and quoted declarations are
 * placeholders; with REQUIRE_LEAN_DOCS=1 an unknown name fails the build.
 */
import type { Element, ElementContent, Root, RootContent, Text } from "hast";
import rehypeStringify from "rehype-stringify";
import remarkGfm from "remark-gfm";
import remarkMath from "remark-math";
import remarkParse from "remark-parse";
import remarkRehype from "remark-rehype";
import { unified } from "unified";
import { type FigureContext, renderFigure } from "../figures/index";
import { escapeHtml, highlight } from "./highlight";
import {
  githubLines,
  type LeanDocs,
  SourceError,
  shortName,
  signatureOf,
  statementOf,
} from "./lean-docs";
import { mathml, texReading } from "./math";
import { REQUIRE_LEAN_DOCS, withBase } from "./repo";
import { FORMULA, finishText, smartPunctuation } from "./typeset";

export interface RenderContext {
  /** The site's base path, `/revmat/` or `/`. */
  base: string;
  /** The file being rendered, for error messages. */
  from: string;
  docs: LeanDocs;
  /** The keys of docs/references.bib. */
  citations: ReadonlySet<string>;
  /** The examples that quote a declaration, by its full name (the strata
   * figure links a principle to its example). */
  examples?: ReadonlyMap<string, { href: string; title: string }>;
  /** Fail on an unknown name (default: REQUIRE_LEAN_DOCS). */
  strict?: boolean;
  /** Only the first paragraph's content, without links (`renderInline`). */
  inline?: boolean;
}

export interface Heading {
  depth: number;
  id: string;
  /** The heading's content as HTML, formulas included, without its anchor. */
  html: string;
}

export interface Rendered {
  html: string;
  headings: Heading[];
}

// ------------------------------------------------------------------ hast

type Parent = Root | Element;

function el(
  tagName: string,
  properties: Element["properties"],
  children: ElementContent[],
): Element {
  return { type: "element", tagName, properties, children };
}

function raw(value: string): ElementContent {
  return { type: "raw", value } as unknown as ElementContent;
}

function classes(node: Element): string[] {
  return (node.properties["className"] as string[] | undefined) ?? [];
}

/** A node's text; a formula's reading for a formula. */
function text(node: ElementContent | RootContent): string {
  if (node.type === "text") return node.value;
  if (node.type === "element") {
    const reading = (node.data as { reading?: string } | undefined)?.reading;
    if (reading !== undefined) return reading;
    return node.children.map(text).join("");
  }
  return "";
}

/** The columns whose cells say themselves what they are. */
const SELF_EVIDENT = new Set(["Lean", "place"]);

/**
 * What a table needs to be read on a phone, where site.css stacks the cells of
 * a row: the roles that `display: block` would take from its elements, and in a
 * table of three or more columns the column's name on every cell but the
 * first (`data-label`), which site.css shows before it. A first column with
 * sentences in it is marked (`table-lead`), so that it keeps its width.
 */
function tableCells(table: Element) {
  table.properties["role"] = "table";
  const rows: Element[] = [];
  walk(table, (node) => {
    if (node.tagName === "thead" || node.tagName === "tbody") node.properties["role"] = "rowgroup";
    if (node.tagName === "tr") rows.push(node);
  });
  let names: string[] = [];
  let lead = false;
  for (const row of rows) {
    row.properties["role"] = "row";
    const cells = row.children.filter((c): c is Element => c.type === "element");
    const head = cells.every((c) => c.tagName === "th");
    if (head) names = cells.map((c) => text(c).trim());
    else if (cells[0] && text(cells[0]).trim().length > 40) lead = true;
    cells.forEach((cell, i) => {
      cell.properties["role"] = head ? "columnheader" : "cell";
      const name = names[i] ?? "";
      if (!head && i > 0 && names.length > 2 && name && !SELF_EVIDENT.has(name)) {
        cell.properties["dataLabel"] = name;
      }
    });
  }
  if (lead) table.properties["className"] = ["table-lead"];
}

/** Nodes with their links replaced by their content: for a heading's entry
 * in a list of sections, or a title inside a link. */
function unlink(nodes: ElementContent[]): ElementContent[] {
  return nodes.flatMap((n) => {
    if (n.type !== "element") return [n];
    if (n.tagName === "a") return unlink(n.children);
    return [{ ...n, children: unlink(n.children) }];
  });
}

function walk(node: Parent, visit: (el: Element, parent: Parent, index: number) => void) {
  for (let i = 0; i < node.children.length; i++) {
    const child = node.children[i];
    if (child?.type === "element") {
      visit(child, node, i);
      // The visit may have replaced the child; walk what is there now.
      const now = node.children[i];
      if (now?.type === "element") walk(now, visit);
    }
  }
}

export function slug(value: string): string {
  return value
    .toLowerCase()
    .normalize("NFKD")
    .replace(/[̀-ͯ]/g, "")
    .replace(/[^a-z0-9]+/g, "-")
    .replace(/^-|-$/g, "");
}

// ---------------------------------------------------------------- maths

function inlineFormula(tex: string): Element {
  const out = mathml(tex, false);
  const symbols = out
    .replace(/<annotation[^>]*>[\s\S]*?<\/annotation>/g, "")
    .replace(/<[^>]+>/g, "")
    .replace(/\s+/g, "");
  // A formula of more than about 20 symbols may not fit a phone's line, and
  // MathML does not break; such a one scrolls sideways (site.css).
  const long = [...symbols].length > 20;
  const node = el("span", { className: long ? [FORMULA, "formula-long"] : [FORMULA] }, [raw(out)]);
  node.data = { reading: texReading(tex), symbols } as Element["data"];
  return node;
}

function displayFormula(tex: string): Element {
  return el("div", { className: ["math-display"], tabIndex: 0 }, [raw(mathml(tex, true))]);
}

function renderMath(tree: Root) {
  walk(tree, (node, parent, index) => {
    if (node.tagName === "code" && classes(node).includes("math-inline")) {
      parent.children.splice(index, 1, inlineFormula(text(node)));
    } else if (node.tagName === "pre") {
      const code = node.children.find(
        (c): c is Element => c.type === "element" && c.tagName === "code",
      );
      if (code && classes(code).includes("math-display")) {
        parent.children.splice(index, 1, displayFormula(text(code)));
      }
    }
  });
}

// ----------------------------------------------------------------- names

function unknown(ctx: RenderContext, message: string): void {
  if (!ctx.docs.available) return;
  if (ctx.strict ?? REQUIRE_LEAN_DOCS) throw new Error(`${ctx.from}: ${message}`);
  console.warn(`${ctx.from}: ${message} (kept as text; REQUIRE_LEAN_DOCS=1 makes this an error)`);
}

/** A quoted declaration: its header and its code, or the placeholder that
 * says the API docs are not built. */
async function declBlock(
  ctx: RenderContext,
  name: string,
  part: "statement" | "signature" | undefined,
): Promise<string> {
  const docs = ctx.docs;
  const label = `<code>${escapeHtml(name)}</code>`;
  if (!docs.available) {
    return `<div class="decl decl-missing"><p>${label}: this build has no API documentation, from which the declaration is quoted. Build it with <code>docs</code> in the repository's shell.</p></div>`;
  }
  let source: ReturnType<LeanDocs["source"]>;
  try {
    source = docs.source(name, ctx.from);
  } catch (e) {
    if (
      e instanceof SourceError &&
      !(ctx.strict ?? REQUIRE_LEAN_DOCS) &&
      /no declaration/.test(e.message)
    ) {
      console.warn(`${e.message} (a placeholder; REQUIRE_LEAN_DOCS=1 makes this an error)`);
      return `<div class="decl decl-missing"><p>${label}: not in this build's API documentation.</p></div>`;
    }
    throw e;
  }
  const target = docs.exact(name);
  const code =
    part === "signature"
      ? signatureOf(source.code)
      : part === "statement"
        ? statementOf(source.code)
        : source.code;
  const href = target ? docs.href(ctx.base, target) : undefined;
  const title = href
    ? `<a class="decl-name" href="${escapeHtml(href)}">${escapeHtml(name)}</a>`
    : `<span class="decl-name">${escapeHtml(name)}</span>`;
  const lines = `lines ${source.start}–${source.end}`;
  return (
    `<figure class="decl${part ? " decl-statement" : ""}">` +
    `<figcaption class="decl-head">${title}` +
    `<a class="decl-source" href="${escapeHtml(githubLines(source))}" aria-label="${escapeHtml(`${shortName(name)}: source, ${source.path}, ${lines}`)}">source</a>` +
    `</figcaption>${await highlight(code, "lean")}</figure>`
  );
}

/** A `lean:` link's target: `lean:NAME` a declaration (or, if there is
 * none of that name, a module), `lean:module:NAME` a module. */
function leanHref(ctx: RenderContext, link: string): string | undefined {
  const module = link.startsWith("module:");
  const name = module ? link.slice(7) : link;
  const target = module ? ctx.docs.module(name) : ctx.docs.exact(name);
  if (target) return ctx.docs.href(ctx.base, target);
  unknown(
    ctx,
    module
      ? `lean:${link} names no module in the API docs`
      : `lean:${link} names no declaration or module in the API docs`,
  );
  return undefined;
}

const CITATION = /\[([A-Z][A-Za-z]+[0-9]{4}[a-z]?)\]/g;

/** Bracketed keys of the bibliography in a text, as links. */
function citations(ctx: RenderContext, node: Text): ElementContent[] | undefined {
  const out: ElementContent[] = [];
  let last = 0;
  for (const m of node.value.matchAll(CITATION)) {
    const key = m[1] ?? "";
    if (!ctx.citations.has(key)) {
      throw new Error(`${ctx.from}: [${key}] is not a key of docs/references.bib`);
    }
    if (m.index > last) out.push({ type: "text", value: node.value.slice(last, m.index) });
    out.push(
      el("a", { className: ["cite"], href: withBase(ctx.base, `references/#${key}`) }, [
        { type: "text", value: `[${key}]` },
      ]),
    );
    last = m.index + m[0].length;
  }
  if (out.length === 0) return undefined;
  if (last < node.value.length) out.push({ type: "text", value: node.value.slice(last) });
  return out;
}

// ---------------------------------------------------------------- render

/** Markdown as the site's HTML. */
export async function renderMarkdown(markdown: string, ctx: RenderContext): Promise<Rendered> {
  const mdast = unified().use(remarkParse).use(remarkGfm).use(remarkMath).parse(markdown);
  const tree = (await unified().use(remarkRehype).run(mdast)) as Root;
  renderMath(tree);

  const headings: Heading[] = [];
  const used = new Map<string, number>();
  const blocks: { parent: Parent; node: Element; html: Promise<string> }[] = [];
  const figureCtx: FigureContext = {
    base: ctx.base,
    docs: ctx.docs,
    examples: ctx.examples ?? new Map(),
    from: ctx.from,
  };
  let linkedInSection = new Set<string>();
  let tables = 0;
  let section = "";

  walk(tree, (node, parent, index) => {
    if (node.tagName === "h1") {
      throw new Error(
        `${ctx.from}: a first-level heading; the title is the frontmatter's, sections are ## and ###`,
      );
    }
    if (/^h[2-4]$/.test(node.tagName)) {
      const label = text(node).trim();
      section = label;
      let id = slug(label) || "section";
      const n = used.get(id) ?? 0;
      used.set(id, n + 1);
      if (n > 0) id = `${id}-${n}`;
      node.properties = { ...node.properties, id };
      if (node.tagName === "h2") linkedInSection = new Set();
      headings.push({ depth: Number(node.tagName[1]), id, html: "" });
      node.children.push(
        el(
          "a",
          { className: ["anchor"], href: `#${id}`, ariaLabel: `Link to this section: ${label}` },
          [{ type: "text", value: "#" }],
        ),
      );
    }
    if (
      node.tagName === "table" &&
      !(parent.type === "element" && classes(parent).includes("table-wrap"))
    ) {
      parent.children.splice(
        index,
        1,
        el(
          "div",
          {
            className: ["table-wrap"],
            role: "region",
            ariaLabel: `Table ${++tables}${section ? `, in ${section}` : ""}`,
            tabIndex: 0,
          },
          [node],
        ),
      );
      tableCells(node);
    }
    if (node.tagName === "a" && typeof node.properties["href"] === "string") {
      const href = node.properties["href"];
      if (href.startsWith("lean:")) {
        const target = leanHref(ctx, decodeURIComponent(href.slice(5)));
        if (target) {
          node.properties["href"] = target;
          node.properties["className"] = ["lean-link"];
        } else {
          parent.children.splice(index, 1, el("span", { className: ["unlinked"] }, node.children));
        }
      } else if (href.startsWith("/") && !href.startsWith("//")) {
        node.properties["href"] = withBase(ctx.base, href);
      }
    }
    if (
      node.tagName === "code" &&
      !(parent.type === "element" && ["pre", "a"].includes(parent.tagName))
    ) {
      const name = text(node);
      const target = ctx.docs.available && /^[^\s]+$/.test(name) ? ctx.docs.find(name) : undefined;
      if (target && !linkedInSection.has(target.name)) {
        linkedInSection.add(target.name);
        parent.children.splice(
          index,
          1,
          el("a", { className: ["lean-link"], href: ctx.docs.href(ctx.base, target) }, [node]),
        );
      }
    }
    if (node.tagName === "pre") {
      const code = node.children.find(
        (c): c is Element => c.type === "element" && c.tagName === "code",
      );
      if (!code) return;
      const lang =
        classes(code)
          .find((c) => c.startsWith("language-"))
          ?.slice(9) ?? "";
      const meta = ((code.data as { meta?: string } | undefined)?.meta ?? "").trim();
      const body = text(code);
      if (lang === "figure") {
        const [name = "", ...rest] = meta.split(/\s+/);
        if (rest.length > 0) throw new Error(`${ctx.from}: \`figure ${meta}\`: one name only`);
        blocks.push({
          parent,
          node,
          html: Promise.resolve(renderFigure(name, figureCtx, body.trim())),
        });
      } else if (lang === "lean" && meta.startsWith("decl=")) {
        const m = /^decl=(\S+)(?:\s+(statement|signature))?$/.exec(meta);
        if (!m)
          throw new Error(
            `${ctx.from}: \`lean ${meta}\`: write decl=NAME, decl=NAME statement or decl=NAME signature`,
          );
        if (body.trim() !== "") {
          throw new Error(
            `${ctx.from}: \`lean ${meta}\` has code inside; a quoted declaration is empty`,
          );
        }
        blocks.push({
          parent,
          node,
          html: declBlock(ctx, m[1] ?? "", m[2] as "statement" | "signature" | undefined),
        });
      } else {
        blocks.push({ parent, node, html: highlight(body, lang || "text") });
      }
    }
  });

  // Citations, in text outside code and links.
  const cite = (node: Parent) => {
    for (let i = 0; i < node.children.length; i++) {
      const child = node.children[i];
      if (!child) continue;
      if (child.type === "element") {
        if (!["code", "pre", "a"].includes(child.tagName) && !classes(child).includes(FORMULA))
          cite(child);
        continue;
      }
      if (child.type !== "text") continue;
      const out = citations(ctx, child);
      if (out) {
        (node.children as ElementContent[]).splice(i, 1, ...out);
        i += out.length - 1;
      }
    }
  };
  cite(tree);

  smartPunctuation(tree);
  finishText(tree);

  for (const block of blocks) {
    const at = block.parent.children.indexOf(block.node);
    if (at === -1) throw new Error(`${ctx.from}: a code block moved while rendering`);
    block.parent.children[at] = raw(await block.html) as Element;
  }

  // The headings' content, for the page's list of sections: after the
  // typesetting, without the anchor.
  const toHtml = (nodes: ElementContent[]) =>
    unified()
      .use(rehypeStringify, { allowDangerousHtml: true })
      .stringify({ type: "root", children: nodes } as Root);
  walk(tree, (node) => {
    const id = node.properties["id"];
    const h = headings.find((x) => x.id === id && /^h[2-4]$/.test(node.tagName));
    if (h) {
      h.html = toHtml(
        unlink(
          node.children.filter((c) => !(c.type === "element" && classes(c).includes("anchor"))),
        ),
      );
    }
  });

  if (ctx.inline) {
    const first = tree.children.find((c): c is Element => c.type === "element");
    return { html: toHtml(unlink(first?.tagName === "p" ? first.children : [])), headings };
  }
  const html = unified()
    .use(rehypeStringify, { allowDangerousHtml: true })
    .stringify(tree as Root & { children: (RootContent | Text)[] });
  return { html, headings };
}

/** A line of Markdown (a title, a summary) as inline HTML: formulas,
 * code, emphasis and typography, no paragraph around it. */
export async function renderInline(markdown: string, ctx: RenderContext): Promise<string> {
  return (await renderMarkdown(markdown, { ...ctx, inline: true })).html;
}
