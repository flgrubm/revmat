/**
 * The `pipeline` figure: what a user types, what Lean's elaborator and the
 * tactic rm_definability make of it, and what Lean's kernel checks
 * (src/data/pipeline.ts), as boxes from top to bottom joined by arrows
 * that name what passes between them. The two middle stages are dashed: a
 * reader need not trust them, since the kernel checks what they produce.
 */
import { STAGES } from "../data/pipeline";
import type { Drawn, FigureContext } from "./index";
import { docsLink, uniqueId } from "./index";
import {
  arrowMarker,
  code,
  codeWidth,
  line,
  link,
  rect,
  svg,
  tag,
  text,
  textWidth,
  wrap,
} from "./svg";

interface Layout {
  width: number;
  /** x of the content, or 0 to set it under the title. */
  contentX: number;
}

const WIDE: Layout = { width: 700, contentX: 210 };
const NARROW: Layout = { width: 336, contentX: 0 };

const TITLE = 17;
const SMALL = 13.5;
const PROSE = 15;
const CODE = 13;
const PAD = 16;
const GAP = 40;

function draw(ctx: FigureContext, l: Layout, variant: string): string {
  const id = uniqueId(ctx, `pipeline-${variant}`);
  const marker = `${id}-arrow`;
  let y = 0;
  let body = "";
  STAGES.forEach((stage, i) => {
    let head = "";
    const ty = y + PAD + TITLE * 0.8;
    const title = /^\S+$/.test(stage.title)
      ? code(PAD, ty, stage.title, "pl-title pl-code-title")
      : text(PAD, ty, stage.title, "pl-title");
    const href = stage.lean ? docsLink(ctx, stage.lean) : undefined;
    head += href ? link(href, `${stage.title} in the API docs`, title) : title;
    head += text(PAD, ty + SMALL * 1.5, stage.trust, "pl-trust");
    const headBottom = ty + SMALL * 1.5 + SMALL * 0.4;

    const cx = l.contentX || PAD;
    const cw = l.width - cx - PAD;
    let cy = l.contentX ? y + PAD + PROSE * 0.8 : headBottom + PROSE * 1.4;
    let content = "";
    for (const ln of stage.lines) {
      if (ln.startsWith("`")) {
        const source = ln.slice(1);
        if (codeWidth(source, CODE) > cw + 1)
          throw new Error(`pipeline: a code line is too wide: ${source}`);
        // Leading spaces as no-break spaces, which SVG text does not collapse.
        const kept = source.replace(/^ +/, (sp) => "\u00a0".repeat(sp.length));
        content += code(cx, cy, kept, "pl-code");
        cy += CODE * 1.5;
      } else {
        for (const t of wrap(ln, cw, (s) => textWidth(s, PROSE))) {
          content += text(cx, cy, t, "pl-text");
          cy += PROSE * 1.4;
        }
      }
    }
    const bottom = Math.max(headBottom, cy - PROSE * 0.9) + PAD;
    const h = bottom - y;
    body += rect(1, y, l.width - 2, h, stage.checked ? "pl-box pl-box-checked" : "pl-box", {
      rx: 6,
    });
    body += head + content;
    y = bottom;
    if (i < STAGES.length - 1) {
      const ax = 48;
      body += line(ax, y + 3, ax, y + GAP - 4, "pl-arrow", { "marker-end": `url(#${marker})` });
      if (stage.passes)
        body += text(ax + 14, y + GAP / 2 + SMALL * 0.35, stage.passes, "pl-passes");
      y += GAP;
    }
  });
  const title = "From what you write to what Lean's kernel checks";
  const desc = STAGES.map(
    (s) => `${s.title} (${s.trust}): ${s.lines.map((x) => x.replace(/^`/, "")).join(" ")}.`,
  ).join(" ");
  return svg(
    id,
    l.width,
    y + 2,
    title,
    desc,
    tag("defs", {}, arrowMarker(marker, "pl-arrowhead")) + body,
    variant,
  );
}

export function pipeline(ctx: FigureContext): Drawn {
  return {
    svg: draw(ctx, WIDE, "wide") + draw(ctx, NARROW, "narrow"),
    caption:
      "The README's first example on its way to the kernel. Only the statement, the definitions it uses and the kernel need trust; the dashed stages produce a proof term that the kernel checks.",
  };
}
