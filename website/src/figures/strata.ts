/**
 * The `strata` figure, and the landing page's picture: the subsystems of
 * second-order arithmetic as horizontal bands, RCA₀* at the bottom and Z₂
 * at the top, each band in its colour of the strata ramp (site.css,
 * `--stratum-*`), naming its system and carrying the ordinary theorems the
 * library places there (src/data/strata.ts) as small labelled marks:
 *   - a filled disc: equivalent to the system over RCA₀, a reversal (in the
 *     band of RCA₀: over RCA₀*);
 *   - a ring: provable in the system, with no reversal in the library.
 * Each mark links to the example that quotes its declaration, if there is
 * one, otherwise to the declaration's entry in the API docs. A boundary
 * between two bands is solid where the library separates the systems (the
 * upper band names the countermodel) and dashed where it does not.
 *
 * Beside the chain stand the choice schemes, with arrows for the
 * implications the library proves (from the stronger system to the
 * weaker). Drawn three times, and site.css shows the one that fits the
 * width the figure gets: wide, with the marks flowing in rows beside the
 * system's name and the choice schemes in a column on the right; medium (a
 * tablet, or the column of a page), the same without the column, the choice
 * schemes as lines of text below; narrow (a phone), one mark a line.
 */
import {
  CHOICE,
  CHOICE_IMPLICATIONS,
  type Implication,
  STRATA,
  type Stratum,
} from "../data/strata";
import type { Drawn, FigureContext } from "./index";
import { docsLink, linkFor, uniqueId } from "./index";
import { arrowMarker, esc, g, line, link, rect, svg, tag, text, textWidth, wrap } from "./svg";

interface Layout {
  /** The bands' width. */
  width: number;
  /** Width of the column with the system's name, or 0 to set the name
   * above the marks. */
  side: number;
  /** Width of the column of the choice schemes on the right, or 0 to set
   * them as text under the bands. */
  branch: number;
  /** Font sizes: the system's name, the marks' labels, the small print. */
  name: number;
  label: number;
  small: number;
}

const WIDE: Layout = { width: 800, side: 210, branch: 250, name: 32, label: 18, small: 15 };
const MEDIUM: Layout = { width: 720, side: 190, branch: 0, name: 30, label: 17, small: 14.5 };
const NARROW: Layout = { width: 320, side: 0, branch: 0, name: 24, label: 16, small: 13.5 };

const PAD = 16;
const GAP = 22;

interface Mark {
  x: number;
  y: number;
  lines: string[];
  principle: Stratum["principles"][number];
}

/** The marks of a band laid out from (x0, y0) in a width `w`: in rows, or
 * one a line when `stack`. Returns them and the height they take. */
function placeMarks(s: Stratum, x0: number, y0: number, w: number, l: Layout, stack: boolean) {
  const marks: Mark[] = [];
  const rowH = l.label * 1.75;
  const dot = l.label * 0.95;
  let x = x0;
  let y = y0;
  for (const p of s.principles) {
    if (stack) {
      const lines = wrap(p.label, w - dot, (t) => textWidth(t, l.label));
      marks.push({ x: x0, y, lines, principle: p });
      y += rowH + (lines.length - 1) * l.label * 1.25;
      continue;
    }
    const mw = dot + textWidth(p.label, l.label);
    if (x > x0 && x + mw > x0 + w) {
      x = x0;
      y += rowH;
    }
    marks.push({ x, y, lines: [p.label], principle: p });
    x += mw + GAP;
  }
  const height = s.principles.length === 0 ? rowH : stack ? y - y0 : y - y0 + rowH;
  return { marks, height };
}

/** The system over which a band's reversals are proved. */
const baseOf = (s: Stratum): string => (s.name === "RCA₀" ? "RCA₀*" : "RCA₀");

function drawMark(ctx: FigureContext, m: Mark, s: Stratum, l: Layout): string {
  const p = m.principle;
  const r = l.label * 0.3;
  const cy = m.y - l.label * 0.33;
  const disc =
    p.kind === "equivalent"
      ? tag("circle", { cx: m.x + r, cy, r, class: "st-dot" })
      : tag("circle", { cx: m.x + r, cy, r: r - 0.75, class: "st-ring" });
  const tx = m.x + l.label * 0.95;
  const labels = m.lines
    .map((t, i) => text(tx, m.y + i * l.label * 1.25, t, "st-label", { "font-size": l.label }))
    .join("");
  const what =
    p.kind === "equivalent"
      ? `equivalent to ${s.name} over ${baseOf(s)}`
      : s.name === "RCA₀" || s.name === "RCA₀*"
        ? `provable in ${s.name}`
        : `provable in ${s.name}; no reversal in the library`;
  const declared = p.lean.replace(/^ReverseMath\./, "");
  const example = ctx.examples.get(p.lean);
  const source = p.reference ? `, ${p.reference}` : "";
  const tip = `${p.label}: ${what}. ${declared}${source}${example ? `. Worked example: ${example.title}` : ""}`;
  const href = linkFor(ctx, p.lean);
  const body = tag("title", {}, esc(tip)) + disc + labels;
  return href ? link(href, tip, body) : g({ class: "st-unlinked" }, body);
}

function drawBand(
  ctx: FigureContext,
  s: Stratum,
  index: number,
  below: Stratum | undefined,
  y: number,
  l: Layout,
): { svg: string; height: number } {
  const stack = l.side === 0;
  const sideW = stack ? l.width - 2 * PAD : l.side - PAD;
  let head = "";
  let hy = y + PAD + l.name * 0.85;
  const nameHref = docsLink(ctx, s.lean);
  const nameText = text(PAD, hy, s.name, "st-name", { "font-size": l.name });
  head += nameHref ? link(nameHref, `${s.name} in the API docs`, nameText) : nameText;
  hy += l.small * 1.55;
  for (const t of wrap(s.sets, sideW, (x) => textWidth(x, l.small))) {
    head += text(PAD, hy, t, "st-sets", { "font-size": l.small });
    hy += l.small * 1.3;
  }
  if (below && s.separation) {
    const sep = `${below.name} ⊬ ${s.name}: ${s.separation.countermodel}`;
    const href = linkFor(ctx, s.separation.lean);
    const example = ctx.examples.get(s.separation.lean);
    // On two lines, after the colon, if it is wider than the column.
    const measure = (x: string) => textWidth(x, l.small);
    const lines =
      measure(sep) <= sideW
        ? [sep]
        : [`${below.name} ⊬ ${s.name}:`, ...wrap(s.separation.countermodel, sideW, measure)];
    const t = lines
      .map((words, i) =>
        text(PAD, hy + l.small * (0.15 + i * 1.3), words, "st-sep", { "font-size": l.small }),
      )
      .join("");
    head += href
      ? link(
          href,
          `${below.name} does not prove ${s.name}: ${s.separation.countermodel}${example ? `. Worked example: ${example.title}` : ""}`,
          t,
        )
      : t;
    hy += l.small * (1.5 + (lines.length - 1) * 1.3);
  }
  const headH = hy - y - l.small * 0.4;

  const mx = stack ? PAD : l.side + PAD;
  const my = stack ? y + headH + l.label * 0.9 : y + PAD + l.name * 0.85 - l.label * 0.1;
  const mw = stack ? l.width - 2 * PAD : l.width - mx - PAD;
  const { marks, height } = placeMarks(s, mx, my, mw, l, stack);
  const body =
    marks.length === 0
      ? text(mx, my, "no ordinary theorem formalized here yet", "st-none", { "font-size": l.small })
      : marks.map((m) => drawMark(ctx, m, s, l)).join("");
  const bottom = Math.max(y + headH + PAD, my + height - l.label * 0.6 + PAD);
  const h = bottom - y;
  return {
    svg: rect(0, y, l.width, h, `st-band st-${index}`) + g({ class: "st-ink" }, head, body),
    height: h,
  };
}

/** An implication as words: `Σ¹₂-AC₀ ⇒ Π¹₁-CA₀`. */
function implicationWords(imp: Implication): string {
  const from = imp.when === "k = 2" ? imp.from.replace("ₖ", "₂") : imp.from;
  return `${from} ⇒ ${imp.to}`;
}

/** The choice schemes in a column right of the bands, at `x`. */
function drawBranches(
  ctx: FigureContext,
  x: number,
  w: number,
  places: Map<string, { top: number; bottom: number }>,
  bandsW: number,
  marker: string,
  l: Layout,
): string {
  const boxW = 140;
  const boxH = 40;
  const bx = x + w - boxW;
  // The stronger scheme level with Z₂'s band, the weaker with ATR₀'s: away
  // from the systems they imply, so that each arrow reads.
  const levels = ["Z₂", "ATR₀"];
  const boxes = new Map<string, { x: number; y: number }>();
  let out = text(
    bx + boxW,
    (places.get("Z₂")?.top ?? 0) + PAD + l.small * 0.4,
    "beside the chain",
    "st-branch-head",
    { "text-anchor": "end", "font-size": l.small },
  );
  CHOICE.forEach((b, i) => {
    const level = places.get(levels[i] ?? "ATR₀");
    if (!level) return;
    const cy = (level.top + level.bottom) / 2 + (i === 0 ? 8 : 0);
    boxes.set(b.name, { x: bx, y: cy - boxH / 2 });
    const body =
      rect(bx, cy - boxH / 2, boxW, boxH, "st-branch", { rx: 4 }) +
      text(bx + boxW / 2, cy + l.label * 0.36, b.name, "st-branch-name", {
        "font-size": l.label,
        "text-anchor": "middle",
      });
    const href = docsLink(ctx, b.lean);
    out += href ? link(href, `${b.name} in the API docs`, body) : body;
  });
  for (const imp of CHOICE_IMPLICATIONS) {
    const from = boxes.get(imp.from);
    if (!from) continue;
    const toBox = boxes.get(imp.to);
    const toBand = places.get(imp.to);
    let arrow = "";
    let label = "";
    if (toBox) {
      const ax = from.x + boxW / 2;
      arrow = line(ax, from.y + boxH, ax, toBox.y - 2, "st-arrow", {
        "marker-end": `url(#${marker})`,
      });
    } else if (toBand) {
      const y0 = from.y + boxH / 2 + (toBand.top > from.y ? 6 : -6);
      const ty = toBand.top > from.y ? toBand.top + 26 : toBand.bottom - 26;
      arrow = line(from.x - 2, y0, bandsW + 4, ty, "st-arrow", { "marker-end": `url(#${marker})` });
      const words = imp.strict ? `strict: ${imp.strict.countermodel}` : (imp.when ?? "");
      const lx = (from.x + bandsW) / 2 + 4;
      const ly = (y0 + ty) / 2 + (toBand.top > from.y ? 16 : -8);
      if (words) label = text(lx, ly, words, "st-arrow-text", { "font-size": l.small });
    }
    const tip = `${implicationWords(imp)}${imp.strict ? `, strictly: ${imp.strict.countermodel}` : ""}`;
    const href = linkFor(ctx, imp.lean);
    const body = tag("title", {}, esc(tip)) + arrow + label;
    out += href ? link(href, tip, body) : body;
  }
  return out;
}

/** The choice schemes as lines of text under the bands (the narrow figure). */
function branchLines(ctx: FigureContext, y: number, l: Layout): { svg: string; height: number } {
  let out = text(PAD, y + PAD + l.small, "Beside the chain", "st-branch-head", {
    "font-size": l.small,
  });
  let ly = y + PAD + l.small + l.label * 1.7;
  for (const imp of CHOICE_IMPLICATIONS) {
    const words =
      implicationWords(imp) + (imp.strict ? `, strict: ${imp.strict.countermodel}` : "");
    const t = text(PAD, ly, words, "st-branch-line", { "font-size": l.label });
    const href = linkFor(ctx, imp.lean);
    out += href ? link(href, words, t) : t;
    ly += l.label * 1.6;
  }
  const height = ly - y + PAD - l.label * 1.2;
  return { svg: rect(0, y, l.width, height, "st-branch-panel") + out, height };
}

/** The figure at one layout. */
function drawStrata(ctx: FigureContext, l: Layout, variant: string): string {
  const id = uniqueId(ctx, `strata-${variant}`);
  const marker = `${id}-arrow`;
  const bands: { svg: string; height: number; index: number; top: number }[] = [];
  const places = new Map<string, { top: number; bottom: number }>();
  let y = 0;
  for (let i = STRATA.length - 1; i >= 0; i--) {
    const s = STRATA[i];
    if (!s) continue;
    const band = drawBand(ctx, s, i, STRATA[i - 1], y, l);
    bands.push({ ...band, index: i, top: y });
    places.set(s.name, { top: y, bottom: y + band.height });
    y += band.height;
  }
  // Solid where the upper system is separated from the lower, dashed where
  // not; each boundary is drawn with the lower band, on its top edge.
  const edges = new Map<number, string>();
  for (const band of bands) {
    if (band.index === 0) continue;
    const upper = STRATA[band.index];
    const by = band.top + band.height;
    edges.set(
      band.index - 1,
      line(
        0,
        by,
        l.width,
        by,
        upper?.separation ? "st-edge st-edge-proved" : "st-edge st-edge-open",
      ),
    );
  }
  // From the top band down: each band, and its boundary, lies over the one above.
  let body = bands
    .map((b) => g({ class: `st-layer st-layer-${b.index}` }, b.svg, edges.get(b.index) ?? ""))
    .join("");
  let width = l.width;
  if (l.branch > 0) {
    body += drawBranches(ctx, l.width + 20, l.branch - 20, places, l.width, marker, l);
    width += l.branch;
  } else {
    const panel = branchLines(ctx, y + 12, l);
    body += panel.svg;
    y += 12 + panel.height;
  }
  const title =
    "The subsystems of second-order arithmetic, from RCA₀* at the bottom to Z₂ at the top, with the theorems the library places in each, and the choice schemes beside them";
  const desc = `${STRATA.map((s) => {
    const eq = s.principles.filter((p) => p.kind === "equivalent").map((p) => p.label);
    const pr = s.principles.filter((p) => p.kind === "proved").map((p) => p.label);
    const parts = [
      `${s.name}: ${s.sets}`,
      eq.length ? `equivalent over ${baseOf(s)}: ${eq.join(", ")}` : "",
      pr.length ? `provable, no reversal in the library: ${pr.join(", ")}` : "",
      s.separation
        ? `strictly stronger than the system below, by ${s.separation.countermodel}`
        : "",
    ].filter((x) => x !== "");
    return `${parts.join("; ")}.`;
  }).join(" ")} Beside the chain: ${CHOICE_IMPLICATIONS.map(
    (i) => implicationWords(i) + (i.strict ? `, strictly, by ${i.strict.countermodel}` : ""),
  ).join("; ")}.`;
  return svg(
    id,
    width,
    y,
    title,
    desc,
    tag("defs", {}, arrowMarker(marker, "st-arrowhead")) + body,
    variant,
  );
}

export function strata(ctx: FigureContext): Drawn {
  return {
    svg:
      drawStrata(ctx, WIDE, "wide") +
      drawStrata(ctx, MEDIUM, "medium") +
      drawStrata(ctx, NARROW, "narrow"),
    caption: LEGEND,
  };
}

/** Whether some boundary of the chain is drawn dashed. */
const OPEN_BOUNDARY = STRATA.slice(1).some((s) => !s.separation);

/** The key to the marks and boundaries, as HTML. */
export const LEGEND =
  '<span class="st-key"><span class="st-key-dot" aria-hidden="true"></span>equivalent to the system over RCA₀ (in the band of RCA₀: over RCA₀*)</span> ' +
  '<span class="st-key"><span class="st-key-ring" aria-hidden="true"></span>provable in it, no reversal in the library</span> ' +
  '<span class="st-key"><span class="st-key-solid" aria-hidden="true"></span>strictly stronger, by the countermodel named</span>' +
  (OPEN_BOUNDARY
    ? ' <span class="st-key"><span class="st-key-dashed" aria-hidden="true"></span>strictness not formalized</span>'
    : "");
