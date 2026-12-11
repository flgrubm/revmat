/**
 * The pages of the guide and the examples, read from Astro's collections
 * (src/content.config.ts) and rendered by the site's pipeline
 * (src/lib/markdown.ts), each once per build. Every page needs the same
 * context: the base path, the API docs, the bibliography's keys, and which
 * example quotes which declaration (for the links of the graph of systems).
 */
import { getCollection } from "astro:content";
import { LEVELS } from "../data/landing";
import { bibliography } from "./bib";
import { leanDocs } from "./lean-docs";
import { type Heading, type RenderContext, renderInline, renderMarkdown } from "./markdown";
import { plainText } from "./math";
import { withBase } from "./repo";
import { smartString } from "./typeset";

export type Section = "guide" | "examples" | "fixtures";

/** A system (or another axiom) that a page is about. */
export interface Place {
  /** Its level, 0 to 6; none for an axiom that is not one of the systems. */
  level: number | undefined;
  nameHtml: string;
  saysHtml: string;
  equivalent: boolean;
  open: boolean;
}

export interface Page {
  section: Section;
  slug: string;
  order: number;
  group: string | undefined;
  href: string;
  /** The title as plain text, for <title> and labels. */
  title: string;
  /** The title as HTML, formulas as MathML. */
  titleHtml: string;
  summaryHtml: string;
  summary: string;
  /** The systems the page is about, the strongest first. */
  place: Place[];
  body: string;
  /** The source file, for error messages. */
  from: string;
}

export const SECTIONS: Record<Section, { title: string; dir: string }> = {
  guide: { title: "Guide", dir: "src/content/guide" },
  examples: { title: "Examples", dir: "src/content/examples" },
  fixtures: { title: "Fixtures", dir: "src/lib/__fixtures__/guide" },
};

const base = import.meta.env.BASE_URL;

/** The pages of a section in reading order. */
async function load(section: Section): Promise<Page[]> {
  if (section === "fixtures" && process.env["SITE_FIXTURES"] !== "1") return [];
  const entries = await getCollection(section as "guide");
  const ctx = await baseContext();
  const pages = await Promise.all(
    entries.map(async (e) => {
      const from = `${SECTIONS[section].dir}/${e.id}.md`;
      return {
        section,
        slug: e.id,
        order: e.data.order,
        group: e.data.group,
        href: withBase(base, `${section}/${e.id}/`),
        title: smartString(plainText(e.data.title)),
        titleHtml: await renderInline(e.data.title, { ...ctx, from }),
        summary: smartString(plainText(e.data.summary)),
        summaryHtml: await renderInline(e.data.summary, { ...ctx, from }),
        place: await Promise.all(
          (e.data.place ?? []).map(async (p) => {
            const level = p.system ? LEVELS.findIndex((l) => l.system === p.system) : undefined;
            const name = level === undefined ? (p.axiom ?? "") : `$${LEVELS[level]?.tex}$`;
            return {
              level,
              nameHtml: await renderInline(name, { ...ctx, from }),
              saysHtml: await renderInline(p.says, { ...ctx, from }),
              equivalent: p.equivalent,
              open: p.open,
            };
          }),
        ),
        body: e.body ?? "",
        from,
      };
    }),
  );
  pages.sort((a, b) => a.order - b.order || a.slug.localeCompare(b.slug));
  const orders = pages.map((p) => p.order);
  const twice = orders.find((o, i) => orders.indexOf(o) !== i);
  if (twice !== undefined) throw new Error(`${section}: two pages have order ${twice}`);
  const groups = pages.map((p) => p.group).filter((g, i, all) => g !== all[i - 1]);
  const apart = groups.find((g, i) => groups.indexOf(g) !== i);
  if (apart !== undefined)
    throw new Error(`${section}: pages outside the group "${apart}" come between its pages`);
  return pages;
}

const cache = new Map<Section, Promise<Page[]>>();

export function pagesOf(section: Section): Promise<Page[]> {
  let pages = cache.get(section);
  if (!pages) {
    pages = load(section);
    cache.set(section, pages);
  }
  return pages;
}

let examplesByDecl: Promise<Map<string, { href: string; title: string }>> | undefined;

/** The first example (in reading order) that quotes a declaration, by the
 * declaration's full name: ```` ```lean decl=NAME ````. */
export function examplesByDeclaration(): Promise<Map<string, { href: string; title: string }>> {
  examplesByDecl ??= (async () => {
    const map = new Map<string, { href: string; title: string }>();
    for (const p of await pagesOf("examples")) {
      for (const m of p.body.matchAll(/^\s*`{3,}\s*lean\s+decl=(\S+)/gm)) {
        const name = m[1];
        if (name && !map.has(name)) map.set(name, { href: p.href, title: p.title });
      }
    }
    return map;
  })();
  return examplesByDecl;
}

let context: Promise<Omit<RenderContext, "from">> | undefined;

/** What rendering any page needs, but its file name. */
function baseContext(): Promise<Omit<RenderContext, "from">> {
  context ??= Promise.resolve({
    base,
    docs: leanDocs(),
    citations: new Set(bibliography().map((e) => e.key)),
  });
  return context;
}

/** A page's body as HTML, with its sections. */
export async function renderPage(page: Page): Promise<{ html: string; headings: Heading[] }> {
  return renderMarkdown(page.body, {
    ...(await baseContext()),
    examples: await examplesByDeclaration(),
    from: page.from,
  });
}

/** Any Markdown of the site's own (the landing page's), rendered like a page. */
export async function renderSiteMarkdown(markdown: string, from: string, inline = false) {
  const ctx = { ...(await baseContext()), examples: await examplesByDeclaration(), from };
  return inline
    ? { html: await renderInline(markdown, ctx), headings: [] }
    : renderMarkdown(markdown, ctx);
}

/** The figure context for a figure drawn outside Markdown (such as the landing page's links). */
export async function figureContext(from: string) {
  return { base, docs: leanDocs(), examples: await examplesByDeclaration(), from };
}
