/**
 * The site's figures, drawn at build time as inline SVG (website/CONTENT.md,
 * "Figures"): a page asks for one with a fenced block ```` ```figure NAME ````,
 * whose content, if any, replaces the default caption. Each figure's data is
 * in src/data/, with the sources it comes from; its drawing is here.
 *
 * A figure is coloured and set by classes of site.css only, so it follows
 * the light and the dark scheme and passes the Content-Security-Policy. A
 * figure that is too wide for a phone is drawn twice, a wide and a narrow
 * version (the systems also at a medium width), and site.css shows the one
 * that fits the width the figure gets.
 */
import type { LeanDocs } from "../lib/lean-docs";
import { REQUIRE_LEAN_DOCS } from "../lib/repo";
import { bridge } from "./bridge";
import { layers } from "./layers";
import { pipeline } from "./pipeline";
import { esc } from "./svg";
import { systems } from "./systems";

export interface FigureContext {
  base: string;
  docs: LeanDocs;
  /** The examples that quote a declaration, by its full name. */
  examples: ReadonlyMap<string, { href: string; title: string }>;
  from: string;
  /** Ids already given in the page, so that a second figure gets new ones. */
  ids?: Map<string, number>;
}

export interface Drawn {
  /** The SVG (one or two <svg> elements). */
  svg: string;
  /** The default caption, as HTML; none if empty. */
  caption: string;
}

const FIGURES: Record<string, (ctx: FigureContext) => Drawn> = {
  systems,
  layers,
  pipeline,
  bridge,
};

export const FIGURE_NAMES = Object.keys(FIGURES);

/** An id unique in the page: `systems`, then `systems-2`, … */
export function uniqueId(ctx: FigureContext, name: string): string {
  ctx.ids ??= new Map();
  const n = (ctx.ids.get(name) ?? 0) + 1;
  ctx.ids.set(name, n);
  return n === 1 ? `fig-${name}` : `fig-${name}-${n}`;
}

/**
 * Where a declaration named in a figure links: the example that quotes it,
 * if one does, otherwise its entry in the API docs; nothing without the
 * docs. A name the docs lack fails the build under REQUIRE_LEAN_DOCS.
 */
export function linkFor(ctx: FigureContext, name: string): string | undefined {
  return ctx.examples.get(name)?.href ?? docsLink(ctx, name);
}

/** A declaration's or module's entry in the API docs, as `linkFor` checks it. */
export function docsLink(ctx: FigureContext, name: string): string | undefined {
  const target = ctx.docs.exact(name);
  if (target) return ctx.docs.href(ctx.base, target);
  if (ctx.docs.available) {
    const message = `${ctx.from}: a figure names ${name}, which the API docs do not have`;
    if (REQUIRE_LEAN_DOCS) throw new Error(message);
    console.warn(message);
  }
  return undefined;
}

/** A figure as HTML: the drawing and its caption. */
export function renderFigure(name: string, ctx: FigureContext, caption = ""): string {
  const draw = FIGURES[name];
  if (!draw) {
    throw new Error(
      `${ctx.from}: no figure named \`${name}\`; the site has ${FIGURE_NAMES.join(", ")} (website/CONTENT.md)`,
    );
  }
  const drawn = draw(ctx);
  const text = caption ? esc(caption) : drawn.caption;
  const figcaption = text ? `<figcaption>${text}</figcaption>` : "";
  return `<figure class="figure figure-${name}">${drawn.svg}${figcaption}</figure>`;
}
