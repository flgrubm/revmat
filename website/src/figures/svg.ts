/**
 * The pieces the figures are drawn with: SVG elements as strings, with
 * classes for every colour and face (src/styles/site.css, "Figures"), since
 * the site's Content-Security-Policy allows no `style` attribute.
 *
 * Coordinates are CSS pixels at the figure's natural size. Text is measured
 * with the faces' own advance widths (src/fonts/metrics.json, written by
 * scripts/fonts.py): STIX Two Text at weights 400 and 600, and JuliaMono,
 * whose every glyph has one width.
 *
 * The labels name formula classes and systems in Unicode (Π¹₁-CA₀, Σ¹ₖ-AC₀,
 * RT²ₖ). STIX Two Text has the superscript and subscript digits but no
 * subscript letters, which would come from JuliaMono, and it sets a
 * superscript and a subscript side by side. So `text` sets every script as
 * a formula would: at 70% of the size, raised or lowered, a letter in
 * italic, a subscript under the superscript before it (and the star of RCA₀*
 * over the 0). The names of systems, principles and models are in STIX Two
 * Math's sans-serif, as \mathsf sets them in the pages.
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
/** What the labels take from STIX Two Math: sans-serif capitals and signs. */
const MATH = metrics.figures as Record<string, number>;
const MONO = metrics.mono.advance;

/** Unicode's superscripts and subscripts, as the characters they raise or
 * lower. */
const SUPERSCRIPTS: Record<string, string> = Object.fromEntries(
  [..."⁰¹²³⁴⁵⁶⁷⁸⁹ⁿⁱ⁺⁻"].map((c, i) => [c, "0123456789ni+-"[i] ?? ""]),
);
const SUBSCRIPTS: Record<string, string> = Object.fromEntries(
  [..."₀₁₂₃₄₅₆₇₈₉ₖₙₘᵢⱼₐₛ₊₋"].map((c, i) => [c, "0123456789knmijas+-"[i] ?? ""]),
);

/** The size of a script, and how far it is raised or lowered, in ems of
 * the text around it: TeX's in text style, near enough (a subscript goes
 * lower under a superscript, to keep them apart). */
const SCRIPT = 0.7;
const RAISE = 0.36;
const LOWER = 0.15;
const LOWER_UNDER = 0.24;
/** A prime is drawn at the size of the text, since its glyph is small and
 * high already, and raised a little. */
const PRIME = "′";
const RAISE_PRIME = 0.08;
const supSize = (s: string) => (s === PRIME ? 1 : SCRIPT);

/** The names that the pages write with \mathsf. */
const NAMES =
  /(?<!\p{L})(?:(?:RCA|WKL|ACA|ATR|CA|AC|DC|SRT|RT|COH|S?CAC|[CS]?ADS|REC|ARITH|PA|Z)(?!\p{L})|B(?=Σ))/gu;

/** `s` with its names in the sans-serif capitals of STIX Two Math. */
function sansNames(s: string): string {
  return s.replace(NAMES, (name) =>
    String.fromCodePoint(...[...name].map((c) => c.charCodeAt(0) - 0x41 + 0x1d5a0)),
  );
}

interface Run {
  base: string;
  sup: string;
  sub: string;
}

/** A label as runs of text, each followed by its scripts, if any. */
function runs(content: string): Run[] {
  const out: Run[] = [{ base: "", sup: "", sub: "" }];
  for (const c of content) {
    let last = out[out.length - 1] as Run;
    const sup = SUPERSCRIPTS[c];
    const sub = SUBSCRIPTS[c];
    if (sup !== undefined && last.sub === "") last.sup += sup;
    else if (sub !== undefined) last.sub += sub;
    else if (c === "*" && last.sub !== "" && last.sup === "") last.sup = "∗";
    else if (c === "⁺" && last.sub !== "" && last.sup === "") last.sup = "+";
    else if (c === PRIME && last.sub !== "" && last.sup === "") last.sup = PRIME;
    else {
      if (last.sup !== "" || last.sub !== "") {
        last = { base: "", sup: "", sub: "" };
        out.push(last);
      }
      last.base += c;
    }
  }
  return out.map((r) => ({ ...r, base: sansNames(r.base) }));
}

/** The width of `content` in STIX Two Text at `size` px, its scripts set as
 * `text` sets them; a character the face lacks counts as an em. */
export function textWidth(content: string, size: number, weight: 400 | 600 = 400): number {
  const table = TEXT[weight === 600 ? "600" : "400"];
  const units = (s: string) => {
    let n = 0;
    for (const c of s) {
      const cp = String(c.codePointAt(0));
      n += table[cp] ?? MATH[cp] ?? 1000;
    }
    return n;
  };
  let total = 0;
  for (const r of runs(content)) {
    total += units(r.base) + Math.max(supSize(r.sup) * units(r.sup), SCRIPT * units(r.sub));
  }
  return (total * size) / 1000;
}

/** The advance of a script `s`, in ems of its size. */
function advance(s: string): number {
  let n = 0;
  for (const c of s) {
    const cp = String(c.codePointAt(0));
    n += TEXT["400"][cp] ?? MATH[cp] ?? 1000;
  }
  return n / 1000;
}

const em = (n: number) => `${Math.round(n * 1000) / 1000}em`;

/** A script: a letter in italic, a digit or sign upright. */
function script(s: string, attrs: Attrs): string {
  return tag(
    "tspan",
    { "font-size": `${SCRIPT * 100}%`, ...attrs },
    /^[a-z]+$/.test(s) ? tag("tspan", { "font-style": "italic" }, esc(s)) : esc(s),
  );
}

/** A label's content as SVG: its text, and its scripts as tspans. `dy` and
 * `dx` are in ems of the element they are on. */
function scripted(content: string): string {
  let out = "";
  // How far the pen is from the baseline, in ems of the text's size.
  let shift = 0;
  let pad = 0;
  for (const r of runs(content)) {
    if (r.base !== "") {
      const attrs: Attrs = {};
      if (shift !== 0) attrs["dy"] = em(-shift);
      if (pad > 0) attrs["dx"] = em(pad);
      out += shift !== 0 || pad > 0 ? tag("tspan", attrs, esc(r.base)) : esc(r.base);
      shift = 0;
      pad = 0;
    }
    if (r.sup !== "") {
      const size = supSize(r.sup);
      const raise = r.sup === PRIME ? RAISE_PRIME : RAISE;
      out += script(r.sup, { "font-size": `${size * 100}%`, dy: em((-raise - shift) / size) });
      shift = -raise;
    }
    if (r.sub !== "") {
      const back = r.sup !== "" ? (advance(r.sup) * supSize(r.sup)) / SCRIPT : 0;
      const lower = r.sup !== "" ? LOWER_UNDER : LOWER;
      out += script(r.sub, {
        dy: em((lower - shift) / SCRIPT),
        ...(back > 0 ? { dx: em(-back) } : {}),
      });
      shift = lower;
      pad =
        r.sup !== "" ? Math.max(0, supSize(r.sup) * advance(r.sup) - SCRIPT * advance(r.sub)) : 0;
    }
  }
  return out;
}

/** The width of `content` in JuliaMono at `size` px. */
export function codeWidth(content: string, size: number): number {
  return ([...content].length * MONO * size) / 1000;
}

/** A line of text; `cls` picks its face and colour. Its superscripts and
 * subscripts are set as in a formula; their tspans hold plain characters
 * ("Π", "1", "1"), so a line with scripts is an image named by its Unicode
 * text ("Π¹₁-CA₀"), which is what a screen reader reads.
 *
 * A browser underlines each script at its own height, so such a line gets a
 * rule of its own, under its subscripts, which site.css shows in a link. */
export function text(x: number, y: number, content: string, cls: string, more: Attrs = {}): string {
  const body = scripted(content);
  if (body === esc(content)) return tag("text", { x, y, class: cls, ...more }, body);
  const line = tag(
    "text",
    { x, y, class: `${cls} scripted`, role: "img", "aria-label": content, ...more },
    body,
  );
  const size = more["font-size"];
  if (typeof size !== "number") return line;
  const width = textWidth(content, size);
  const anchor = more["text-anchor"];
  const left = anchor === "middle" ? x - width / 2 : anchor === "end" ? x - width : x;
  const scripts = runs(content).some((r) => r.sup !== "" || r.sub !== "");
  const depth = y + size * (scripts ? 0.32 : 0.15);
  return line + tag("line", { x1: left, y1: depth, x2: left + width, y2: depth, class: "under" });
}

/** A line of code, as it is written: JuliaMono has every character. */
export function code(x: number, y: number, content: string, cls: string, more: Attrs = {}): string {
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

/** An arrowhead marker, `id` unique in the page, coloured by `cls`, `size`
 * times as large as its line is thick. */
export function arrowMarker(id: string, cls: string, size = 7): string {
  return tag(
    "marker",
    {
      id,
      viewBox: "0 0 10 10",
      refX: 8,
      refY: 5,
      markerWidth: size,
      markerHeight: size,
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
