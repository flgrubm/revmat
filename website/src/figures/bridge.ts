/**
 * The `bridge` figure: what the library takes from Foundation
 * (src/data/bridge.ts), one row each: Foundation's side on the left, the
 * library's on the right, and between them an arrow saying how the one
 * becomes the other. The rows of the first-order bridge are marked by a
 * bracket. On a phone the two sides of a row stand one above the other.
 * A label `words: Name` sets `Name` as code; each side and each named
 * connection links to its declaration.
 */
import { ROWS, type Side } from "../data/bridge";
import type { Drawn, FigureContext } from "./index";
import { docsLink, uniqueId } from "./index";
import {
  arrowMarker,
  code,
  codeWidth,
  line,
  link,
  path,
  rect,
  svg,
  tag,
  text,
  textWidth,
  wrap,
} from "./svg";

interface Layout {
  width: number;
  /** Width of each side's box; 0 for the stacked layout. */
  side: number;
}

const WIDE: Layout = { width: 860, side: 250 };
const NARROW: Layout = { width: 340, side: 0 };

const LABEL = 15;
const SMALL = 13.5;
const CODE = 12.5;
const PAD = 12;

/** A side's box: its label wrapped to `w`, linked. */
function sideBox(ctx: FigureContext, s: Side, x: number, y: number, w: number, cls: string) {
  const lines = wrap(s.label, w - 2 * PAD, (t) => textWidth(t, LABEL));
  const h = PAD * 2 + lines.length * LABEL * 1.3 - LABEL * 0.3;
  const labels = lines
    .map((t, i) => text(x + PAD, y + PAD + LABEL * 0.8 + i * LABEL * 1.3, t, "br-label"))
    .join("");
  const href = docsLink(ctx, s.lean);
  const body = rect(x, y, w, h, `br-box ${cls}`, { rx: 5 }) + labels;
  return { svg: href ? link(href, `${s.label}: ${s.lean}`, body) : body, h };
}

/** The connection's words, wrapped, then its Lean name as code. */
function viaText(label: string, x: number, y: number, w: number, anchor: "start" | "middle") {
  const [words = label, name] = label.split(/: (?=[\w.₀₁]+$)/u);
  const lines = wrap(words + (name ? ":" : ""), w, (t) => textWidth(t, SMALL));
  let out = "";
  let ly = y;
  for (const t of lines) {
    out += text(x, ly, t, "br-via", { "text-anchor": anchor });
    ly += SMALL * 1.3;
  }
  if (name) {
    if (codeWidth(name, CODE) > w + 2) throw new Error(`bridge: ${name} is too wide`);
    out += code(x, ly, name, "br-via-code", { "text-anchor": anchor });
    ly += SMALL * 1.3;
  }
  return { svg: out, bottom: ly - SMALL * 1.3 };
}

function draw(ctx: FigureContext, l: Layout, variant: string): string {
  const id = uniqueId(ctx, `bridge-${variant}`);
  const marker = `${id}-arrow`;
  const stacked = l.side === 0;
  const headY = 18;
  let body = "";
  if (stacked) {
    body += text(0, headY, "Foundation → this library", "br-head");
  } else {
    body += text(0, headY, "Foundation", "br-head");
    body += text(l.width - l.side, headY, "this library", "br-head");
  }
  let y = headY + 16;
  let bridgeTop = -1;
  let bridgeBottom = -1;
  ROWS.forEach((row) => {
    const top = y;
    if (stacked) {
      const left = 14;
      const w = l.width - left;
      const a = sideBox(ctx, row.foundation, left, y, w, "br-foundation");
      body += a.svg;
      y += a.h;
      const via = viaText(row.via.label, left + 26, y + 20, w - 30, "start");
      const arrowEnd = via.bottom + 14;
      body += line(left + 14, y + 4, left + 14, arrowEnd, "br-arrow", {
        "marker-end": `url(#${marker})`,
      });
      body += row.via.lean ? linkVia(ctx, row.via.lean, row.via.label, via.svg) : via.svg;
      y = arrowEnd + 4;
      const b = sideBox(ctx, row.library, left, y, w, "br-library");
      body += b.svg;
      y += b.h + 20;
    } else {
      const a = sideBox(ctx, row.foundation, 0, y, l.side, "br-foundation");
      const b = sideBox(ctx, row.library, l.width - l.side, y, l.side, "br-library");
      const h = Math.max(a.h, b.h);
      const midX = l.width / 2;
      const gapW = l.width - 2 * l.side - 40;
      const via = viaText(row.via.label, midX, y + 14, gapW, "middle");
      const arrowY = Math.max(y + h / 2, via.bottom + 10);
      body += a.svg + b.svg;
      body += line(l.side + 6, arrowY, l.width - l.side - 6, arrowY, "br-arrow", {
        "marker-end": `url(#${marker})`,
      });
      body += row.via.lean ? linkVia(ctx, row.via.lean, row.via.label, via.svg) : via.svg;
      y += Math.max(h, arrowY - y + 10) + 18;
    }
    if (row.bridge) {
      if (bridgeTop < 0) bridgeTop = top;
      bridgeBottom = y - 18;
    }
  });
  // The bracket of the first-order bridge.
  if (bridgeTop >= 0) {
    const bx = stacked ? 4 : l.width / 2;
    if (stacked) {
      body += path(`M ${bx + 6} ${bridgeTop} H ${bx} V ${bridgeBottom} H ${bx + 6}`, "br-bracket");
    } else {
      const by = bridgeBottom + 8;
      body += path(
        `M ${l.side + 20} ${by - 6} V ${by} H ${l.width - l.side - 20} V ${by - 6}`,
        "br-bracket",
      );
      body += text(bx, by + SMALL * 1.3, "the first-order bridge", "br-bridge", {
        "text-anchor": "middle",
      });
      y = by + SMALL * 1.3 + 6;
    }
  }
  const title = "What the library takes from Foundation, and the first-order bridge";
  const desc = ROWS.map(
    (r) => `${r.foundation.label} (Foundation) to ${r.library.label}: ${r.via.label}.`,
  ).join(" ");
  return svg(
    id,
    l.width,
    y,
    title,
    desc,
    tag("defs", {}, arrowMarker(marker, "br-arrowhead")) + body,
    variant,
  );
}

function linkVia(ctx: FigureContext, lean: string, label: string, inner: string): string {
  const href = docsLink(ctx, lean);
  return href ? link(href, label, inner) : inner;
}

export function bridge(ctx: FigureContext): Drawn {
  return {
    svg: draw(ctx, WIDE, "wide") + draw(ctx, NARROW, "narrow"),
    caption:
      "What the library takes from Foundation. The last two rows are the first-order bridge: Foundation's first-order arithmetic, read in the numbers of every model of RCA₀.",
  };
}
