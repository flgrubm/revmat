/**
 * The `layers` figure: the layers of the library's modules
 * (src/data/layers.ts), layer 0 at the bottom, each with its folders, how
 * many modules each holds (counted in the repository when the site is
 * built), and what the layer holds; under them what every layer may use,
 * Foundation and Mathlib. An arrow down the side says the rule: a module
 * imports only from its own layer or below. A folder links to the module to
 * start reading at.
 */
import { readdirSync } from "node:fs";
import { BELOW, LAYERS } from "../data/layers";
import { repoHas, repoPath } from "../lib/repo";
import type { Drawn, FigureContext } from "./index";
import { docsLink, uniqueId } from "./index";
import {
  arrowMarker,
  code,
  codeWidth,
  g,
  line,
  link,
  rect,
  svg,
  tag,
  text,
  textWidth,
  wrap,
} from "./svg";

/** The modules of a folder (or the one module `Theories.Zoo`). */
export function moduleCount(folder: string): number | undefined {
  if (folder.includes("."))
    return repoHas(`ReverseMath/${folder.replace(".", "/")}.lean`) ? 1 : undefined;
  const dir = `ReverseMath/${folder}`;
  if (!repoHas(dir)) return undefined;
  const files = (readdirSync(repoPath(dir), { recursive: true }) as string[]).filter((f) =>
    f.endsWith(".lean"),
  );
  // Theories.Zoo has a layer of its own.
  return files.filter((f) => !(folder === "Theories" && f === "Zoo.lean")).length;
}

interface Layout {
  width: number;
  /** x of the description, or 0 to set it under the folders. */
  descX: number;
}

const WIDE: Layout = { width: 860, descX: 470 };
const NARROW: Layout = { width: 336, descX: 0 };

const CODE = 14;
const SMALL = 13.5;
const DESC = 15;
const BOX_H = 30;
const NUM_X = 52;
const FOLDERS_X = 64;

function folderBox(ctx: FigureContext, name: string, start: string, x: number, y: number) {
  const count = moduleCount(name);
  const countText = count === undefined ? "" : count === 1 ? "1 module" : `${count} modules`;
  const w = codeWidth(name, CODE) + (countText ? textWidth(countText, SMALL) + 12 : 0) + 22;
  const body =
    rect(x, y, w, BOX_H, "ly-box", { rx: 4 }) +
    code(x + 11, y + BOX_H / 2 + CODE * 0.36, name, "ly-folder") +
    (countText
      ? text(
          x + 11 + codeWidth(name, CODE) + 12,
          y + BOX_H / 2 + SMALL * 0.36,
          countText,
          "ly-count",
        )
      : "");
  const href = docsLink(ctx, start);
  return {
    svg: href ? link(href, `${name}: start at ${start.replace(/^ReverseMath\./, "")}`, body) : body,
    w,
  };
}

function draw(ctx: FigureContext, l: Layout, variant: string): string {
  const id = uniqueId(ctx, `layers-${variant}`);
  const marker = `${id}-arrow`;
  const rows: { svg: string; h: number }[] = [];
  for (const layer of [...LAYERS].reverse()) {
    let out = "";
    let x = FOLDERS_X;
    let fy = 10;
    const limit = l.descX ? l.descX - 16 : l.width - 8;
    for (const f of layer.folders) {
      const probe = folderBox(ctx, f.name, f.start, x, fy);
      if (x > FOLDERS_X && x + probe.w > limit) {
        x = FOLDERS_X;
        fy += BOX_H + 8;
      }
      const box = folderBox(ctx, f.name, f.start, x, fy);
      out += box.svg;
      x += box.w + 10;
    }
    const foldersBottom = fy + BOX_H;
    const descW = l.descX ? l.width - l.descX - 8 : l.width - FOLDERS_X - 8;
    const lines = wrap(layer.holds, descW, (t) => textWidth(t, DESC));
    const dx = l.descX || FOLDERS_X;
    // Level with the middle of the first box, but not above its top.
    const dy0 = l.descX
      ? Math.max(
          10 + BOX_H / 2 + DESC * 0.36 - ((lines.length - 1) * DESC * 1.3) / 2,
          10 + DESC * 0.8,
        )
      : foldersBottom + DESC * 1.35;
    lines.forEach((t, i) => {
      out += text(dx, dy0 + i * DESC * 1.3, t, "ly-desc");
    });
    const descBottom = dy0 + (lines.length - 1) * DESC * 1.3 + DESC * 0.4;
    const h = Math.max(foldersBottom, descBottom) + 12;
    out =
      text(NUM_X - 8, 10 + BOX_H / 2 + 7, String(layer.layer), "ly-num", { "text-anchor": "end" }) +
      out;
    rows.push({ svg: out, h });
  }
  let y = 0;
  let body = "";
  for (const [i, r] of rows.entries()) {
    body += g({ transform: `translate(0 ${y})` }, r.svg);
    y += r.h;
    if (i < rows.length - 1) body += line(NUM_X + 4, y, l.width, y, "ly-rule");
  }
  // What every layer may import from outside the library.
  y += 6;
  const baseH = 34;
  body += rect(FOLDERS_X, y, l.width - FOLDERS_X - 4, baseH, "ly-base", { rx: 4 });
  body += text(FOLDERS_X + 11, y + baseH / 2 + DESC * 0.36, BELOW, "ly-base-text");
  const total = y + baseH + 4;
  // The rule: imports go down.
  const arrow =
    tag("defs", {}, arrowMarker(marker, "ly-arrowhead")) +
    line(8, 12, 8, total - 10, "ly-arrow", { "marker-end": `url(#${marker})` }) +
    text(24, total / 2, "imports go down", "ly-arrow-text", {
      transform: `rotate(-90 24 ${total / 2})`,
      "text-anchor": "middle",
    });
  const title =
    "The layers of the library's modules, from layer 0 at the bottom to layer 8 at the top";
  const desc = `${LAYERS.map((ly) => `Layer ${ly.layer}: ${ly.folders.map((f) => f.name).join(" and ")}, ${ly.holds}.`).join(" ")} Every layer builds on ${BELOW}. A module imports only modules of its own layer or of a lower one.`;
  return svg(id, l.width, total, title, desc, arrow + body, variant);
}

export function layers(ctx: FigureContext): Drawn {
  return {
    svg: draw(ctx, WIDE, "wide") + draw(ctx, NARROW, "narrow"),
    caption:
      "The layers of the library. A module imports only modules of its own layer or of a lower one; <code>lake test</code> checks every import.",
  };
}
