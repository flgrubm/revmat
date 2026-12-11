/**
 * The `systems` figure: the subsystems of second-order arithmetic, and the
 * principles about pairs between RCA₀ and ACA₀, as one graph in the manner of
 * the Reverse Mathematics Zoo (src/data/systems.ts). An arrow leads from a
 * node to one it proves:
 *   - heavy: strictly; the label names the countermodel to the converse;
 *   - light: the library does not settle the converse.
 * A dotted line with a stroke through it says that the upper node does not
 * prove the lower. A system has its colour of the strata ramp (site.css,
 * `--stratum-*`), or a mixture of two for one between two levels; a principle
 * is an outline. Nodes link to the section of the guide with their theorems,
 * arrows and labels to the theorem behind them.
 *
 * The same graph is drawn three times, on the same grid, and site.css shows
 * the one that fits: wide, with a few words in each node; medium and narrow,
 * with the names only.
 */
import { ARROWS, type Arrow, NODES, NOT, type Node } from "../data/systems";
import type { Drawn, FigureContext } from "./index";
import { linkFor, uniqueId } from "./index";
import { arrowMarker, esc, g, line, link, path, rect, svg, tag, text, textWidth } from "./svg";

interface Layout {
  /** The grid's pitch, and a node's size. */
  colW: number;
  rowH: number;
  w: number;
  h: number;
  /** Font sizes: the name, the words under it (0: none), the labels. */
  name: number;
  says: number;
  label: number;
  /** The radius of a line's corners. */
  r: number;
}

const WIDE: Layout = { colW: 196, rowH: 88, w: 156, h: 52, name: 19, says: 13.5, label: 14, r: 12 };
const MEDIUM: Layout = {
  colW: 140,
  rowH: 74,
  w: 100,
  h: 36,
  name: 18,
  says: 0,
  label: 13.5,
  r: 10,
};
const NARROW: Layout = { colW: 69, rowH: 62, w: 59, h: 30, name: 13.5, says: 0, label: 13.5, r: 7 };

const COLS = 5;
const TOP = Math.min(...NODES.map((n) => n.row));
const BOTTOM = Math.max(...NODES.map((n) => n.row));
const node = (id: string): Node => {
  const n = NODES.find((x) => x.id === id);
  if (!n) throw new Error(`src/data/systems.ts: no node ${id}`);
  return n;
};

/** A node's centre. */
const cx = (n: Node, l: Layout) => n.col * l.colW + l.w / 2 + 1;
const cy = (n: Node, l: Layout) => (n.row - TOP) * l.rowH + l.h / 2 + 1;

/** What an arrow says, in words. */
function words(a: Arrow, refuted: boolean): string {
  const [p, q] = [node(a.from).name, node(a.to).name];
  if (refuted) return `${p} does not prove ${q} (countermodel: ${a.strict?.countermodel})`;
  return `${p} proves ${q}${a.strict ? `, but not conversely (countermodel: ${a.strict.countermodel})` : ""}`;
}

/** An arrow's course: its path, where its label stands, and where the
 * stroke through it goes if it says "does not prove". */
function course(a: Arrow, l: Layout): { d: string; x: number; y: number; bar: [number, number] } {
  const [p, q] = [node(a.from), node(a.to)];
  const dir = Math.sign(q.col - p.col);
  const gap = 4;
  const out = ((a.out ?? 0) * l.h) / 4;
  const into = a.in ?? 0;
  if (a.route === "down") {
    const x = cx(p, l);
    const [y0, y1] = [cy(p, l) + l.h / 2, cy(q, l) - l.h / 2 - gap];
    const y = (y0 + y1) / 2;
    return { d: `M ${x} ${y0} V ${y1}`, x, y, bar: [x, y] };
  }
  if (a.route === "over") {
    const x0 = cx(p, l) + (dir * l.w) / 2;
    const y0 = cy(p, l) + out;
    const x1 = cx(q, l) + (into * l.w) / 5;
    const y1 = cy(q, l) - l.h / 2 - gap;
    const d = `M ${x0} ${y0} H ${x1 - dir * l.r} Q ${x1} ${y0} ${x1} ${y0 + l.r} V ${y1}`;
    return { d, x: x1, y: (y0 + l.r + y1) / 2, bar: [(x0 + x1) / 2, y0] };
  }
  const x0 = cx(p, l) + ((a.out ?? 0) * l.w) / 5;
  const y0 = cy(p, l) + l.h / 2;
  const x1 = cx(q, l) - dir * (l.w / 2 + gap);
  const y1 = cy(q, l) + (into * l.h) / 4;
  const d = `M ${x0} ${y0} V ${y1 - l.r} Q ${x0} ${y1} ${x0 + dir * l.r} ${y1} H ${x1}`;
  const y = (y0 + y1 - l.r) / 2;
  return { d, x: x0, y, bar: [x0, y] };
}

function drawArrow(ctx: FigureContext, a: Arrow, l: Layout, id: string, refuted = false): string {
  const c = course(a, l);
  const [bx, by] = c.bar;
  const kind = refuted ? "not" : a.strict ? "strict" : "open";
  const tip = words(a, refuted);
  const body =
    tag("title", {}, esc(tip)) +
    path(c.d, "sy-reach") +
    path(c.d, `sy-line sy-${kind}`, { "marker-end": `url(#${id}-${kind})` }) +
    (refuted ? line(bx - 4, by + 6, bx + 4, by - 6, "sy-stroke") : "");
  const lean = refuted ? a.strict?.lean : a.lean;
  const href = lean ? linkFor(ctx, lean) : undefined;
  return href ? link(href, tip, body) : g({}, body);
}

/** The countermodel of a strict arrow, beside its upright part. */
function drawLabel(ctx: FigureContext, a: Arrow, l: Layout, refuted = false): string {
  if (!a.strict || a.label === "none" || (l !== WIDE && a.label === "wide")) return "";
  // On a phone there is no room beside a dotted line; its tooltip says it.
  if (refuted && l === NARROW) return "";
  const c = course(a, l);
  const off = refuted ? 14 : 10;
  const left = a.label === "left";
  const x = left ? c.x - off : c.x + off;
  const t = text(x, c.y + l.label * 0.33, a.strict.countermodel, "sy-label", {
    "font-size": l.label,
    "text-anchor": left ? "end" : undefined,
  });
  const href = linkFor(ctx, a.strict.lean);
  const tip = refuted
    ? words(a, true)
    : `${node(a.to).name} does not prove ${node(a.from).name} (countermodel: ${a.strict.countermodel})`;
  return href ? link(href, tip, t) : t;
}

function drawNode(ctx: FigureContext, n: Node, l: Layout): string {
  const [x, y] = [cx(n, l), cy(n, l)];
  const middle = { "text-anchor": "middle" };
  if (textWidth(n.says, l.says) > l.w - 12)
    throw new Error(`src/data/systems.ts: "${n.says}" is too wide for the box of ${n.name}`);
  const body =
    tag("title", {}, esc(`${n.name}: ${n.says}`)) +
    rect(x - l.w / 2, y - l.h / 2, l.w, l.h, "sy-box", { rx: 3 }) +
    text(x, y + (l.says ? -2 : l.name * 0.33), n.name, "sy-name", {
      "font-size": l.name,
      ...middle,
    }) +
    (l.says ? text(x, y + 17, n.says, "sy-says", { "font-size": l.says, ...middle }) : "");
  return g(
    { class: n.colour ? `sy-node sy-c${n.colour}` : "sy-node sy-principle" },
    link(`${ctx.base}guide/results/#${n.section}`, `${n.name}, ${n.says}: its theorems`, body),
  );
}

const DESC = `An arrow says that one proves the other. ${[
  ...ARROWS.map((a) => words(a, false)),
  ...NOT.map((a) => words(a, true)),
].join(". ")}.`;

function draw(ctx: FigureContext, l: Layout, variant: string): string {
  const id = uniqueId(ctx, `systems-${variant}`);
  const kinds = ["strict", "open", "not"];
  const refuted = NOT.filter((a) => l !== NARROW || !a.short);
  const body =
    tag(
      "defs",
      {},
      ...kinds.map((k) => arrowMarker(`${id}-${k}`, `sy-head-${k}`, k === "strict" ? 5 : 6.5)),
    ) +
    // The nodes first, so that a keyboard reaches them before the arrows.
    NODES.map((n) => drawNode(ctx, n, l)).join("") +
    refuted.map((a) => drawArrow(ctx, a, l, id, true)).join("") +
    ARROWS.filter((a) => !a.strict)
      .map((a) => drawArrow(ctx, a, l, id))
      .join("") +
    ARROWS.filter((a) => a.strict)
      .map((a) => drawArrow(ctx, a, l, id))
      .join("") +
    ARROWS.map((a) => drawLabel(ctx, a, l)).join("") +
    refuted.map((a) => drawLabel(ctx, a, l, true)).join("");
  return svg(
    id,
    (COLS - 1) * l.colW + l.w + 2,
    (BOTTOM - TOP) * l.rowH + l.h + 2,
    "Which subsystem of second-order arithmetic proves which, from Z₂ at the top to RCA₀* at the bottom",
    DESC,
    body,
    variant,
  );
}

const key = (kind: string, says: string) =>
  `<span class="sy-key"><span class="sy-key-line sy-key-${kind}" aria-hidden="true"></span>${says}</span>`;

const CAPTION = [
  key("strict", "proves, but not conversely; the label says which countermodel shows this"),
  key("open", "proves; the library does not settle the converse"),
  key("not", "does not prove"),
  '<span class="sy-note">A filled box is a system. An outlined box is a principle, taken together with RCA₀. Where no path leads down from one box to another, the library proves no implication.</span>',
].join(" ");

export function systems(ctx: FigureContext): Drawn {
  return {
    svg: draw(ctx, WIDE, "wide") + draw(ctx, MEDIUM, "medium") + draw(ctx, NARROW, "narrow"),
    caption: CAPTION,
  };
}
