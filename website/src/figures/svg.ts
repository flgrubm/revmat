/**
 * The pieces the figures are drawn with: SVG elements as strings, with
 * classes for every colour and face (src/styles/site.css, "Figures"), since
 * the site's Content-Security-Policy allows no `style` attribute.
 *
 * Coordinates are CSS pixels at the figure's natural size. Text is measured
 * with the faces' own advance widths (src/fonts/metrics.json, written by
 * scripts/fonts.py): STIX Two Text at weights 400 and 600, and JuliaMono,
 * whose every glyph has one width.
 */
import metrics from "../fonts/metrics.json" with { type: "json" };

export type Attrs = Record<string, string | number | undefined>;

export function esc(text: string): string {
  return text
    .replace(/&/g, "&amp;")
    .replace(/</g, "&lt;")
    .replace(/>/g, "&gt;")
    .replace(/"/g, "&quot;");
}

function round(n: number): number {
  return Math.round(n * 10) / 10;
}

function attrs(a: Attrs): string {
  return Object.entries(a)
    .filter((e): e is [string, string | number] => e[1] !== undefined && e[1] !== "")
    .map(([k, v]) => ` ${k}="${esc(String(typeof v === "number" ? round(v) : v))}"`)
    .join("");
}

export function tag(name: string, a: Attrs, ...children: string[]): string {
  return children.length === 0
    ? `<${name}${attrs(a)}/>`
    : `<${name}${attrs(a)}>${children.join("")}</${name}>`;
}

export const g = (a: Attrs, ...children: string[]) => tag("g", a, ...children);

const TEXT = metrics.text as Record<"400" | "600", Record<string, number>>;
const MONO = metrics.mono.advance;

/** The width of `content` in STIX Two Text at `size` px; a character the
 * face lacks (set in the fallback) counts as an em. */
export function textWidth(content: string, size: number, weight: 400 | 600 = 400): number {
  const table = TEXT[weight === 600 ? "600" : "400"];
  let units = 0;
  for (const c of content) units += table[String(c.codePointAt(0))] ?? 1000;
  return (units * size) / 1000;
}

/** The width of `content` in JuliaMono at `size` px. */
export function codeWidth(content: string, size: number): number {
  return ([...content].length * MONO * size) / 1000;
}

/** A line of text; `cls` picks its face and colour. */
export function text(x: number, y: number, content: string, cls: string, more: Attrs = {}): string {
  return tag("text", { x, y, class: cls, ...more }, esc(content));
}

/** Words broken into lines no wider than `width`. */
export function wrap(content: string, width: number, measure: (s: string) => number): string[] {
  const lines: string[] = [];
  let line = "";
  for (const word of content.split(" ")) {
    const next = line ? `${line} ${word}` : word;
    if (line && measure(next) > width) {
      lines.push(line);
      line = word;
    } else line = next;
  }
  if (line) lines.push(line);
  return lines;
}

/** A rectangle with corners rounded by `r`. */
export function rect(x: number, y: number, w: number, h: number, cls: string, more: Attrs = {}) {
  return tag("rect", { x, y, width: w, height: h, class: cls, ...more });
}

export function line(
  x1: number,
  y1: number,
  x2: number,
  y2: number,
  cls: string,
  more: Attrs = {},
) {
  return tag("line", { x1, y1, x2, y2, class: cls, ...more });
}

export function path(d: string, cls: string, more: Attrs = {}) {
  return tag("path", { d, class: cls, ...more });
}

/** A link inside an SVG: an <a> whose accessible name is `label`. */
export function link(href: string, label: string, ...children: string[]): string {
  return tag("a", { href, "aria-label": label }, ...children);
}

/** An arrowhead marker, `id` unique in the page, coloured by `cls`. */
export function arrowMarker(id: string, cls: string): string {
  return tag(
    "marker",
    {
      id,
      viewBox: "0 0 10 10",
      refX: 9,
      refY: 5,
      markerWidth: 7,
      markerHeight: 7,
      orient: "auto-start-reverse",
    },
    path("M 0 0 L 10 5 L 0 10 z", cls),
  );
}

/**
 * The <svg> element of a figure: sized by its viewBox, scaled down by CSS
 * to the width it gets, with a title and a description that a screen
 * reader reads. `variant` (`wide`, `medium`, `narrow`) is for figures
 * drawn more than once, of which site.css shows the one that fits.
 */
export function svg(
  id: string,
  w: number,
  h: number,
  title: string,
  desc: string,
  body: string,
  variant?: string,
): string {
  const titleId = `${id}-title`;
  const descId = `${id}-desc`;
  return tag(
    "svg",
    {
      xmlns: "http://www.w3.org/2000/svg",
      viewBox: `0 0 ${Math.ceil(w)} ${Math.ceil(h)}`,
      width: Math.ceil(w),
      height: Math.ceil(h),
      class: variant ? `fig-svg fig-${variant}` : "fig-svg",
      role: "group",
      "aria-labelledby": titleId,
      "aria-describedby": descId,
    },
    tag("title", { id: titleId }, esc(title)),
    tag("desc", { id: descId }, esc(desc)),
    body,
  );
}
