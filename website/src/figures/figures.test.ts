import { describe, expect, it } from "vitest";
import { LAYERS } from "../data/layers";
import { STRATA } from "../data/strata";
import { ARROWS, NODES, NOT } from "../data/systems";
import { LeanDocs } from "../lib/lean-docs";
import { readRepo, repoHas } from "../lib/repo";
import { FIGURE_NAMES, type FigureContext, renderFigure } from "./index";
import { code, text, textWidth } from "./svg";

const docs = new LeanDocs();
const ctx = (): FigureContext => ({ base: "/revmat/", docs, examples: new Map(), from: "test" });

describe("every figure", () => {
  for (const name of FIGURE_NAMES) {
    it(`${name}: draws without style attributes, with a title and unique ids`, () => {
      const html = renderFigure(name, ctx());
      expect(html).not.toMatch(/\sstyle=/);
      expect(html).toContain("<title");
      const ids = [...html.matchAll(/\sid="([^"]+)"/g)].map((m) => m[1]);
      expect(new Set(ids).size).toBe(ids.length);
    });
  }

  it("gives a figure drawn twice in a page new ids", () => {
    const c = ctx();
    const a = renderFigure("systems", c);
    const b = renderFigure("systems", c);
    const ids = (s: string) => [...s.matchAll(/\sid="([^"]+)"/g)].map((m) => m[1]);
    expect(ids(a).some((id) => ids(b).includes(id))).toBe(false);
  });
});

describe("a label's scripts", () => {
  it("sets a superscript over a subscript, a letter in italic", () => {
    const t = text(0, 0, "Σ¹ₖ-AC₀", "x");
    expect(t.replace(/^<text[^>]*>/, "")).not.toMatch(/[¹ₖ₀]/u);
    expect(t).toMatch(/dy="-0\.514em">1</);
    expect(t).toMatch(/dx="-0\.\d+em"><tspan font-style="italic">k</);
    expect(textWidth("Π¹₁", 20)).toBeLessThan(textWidth("Π¹", 20) + 1);
  });

  it("names a line with scripts by its Unicode text, for screen readers", () => {
    expect(text(0, 0, "every Π¹₁-definable set", "x")).toMatch(
      /^<text [^>]*role="img" aria-label="every Π¹₁-definable set"/,
    );
    expect(text(0, 0, "no scripts", "x")).not.toMatch(/aria-label|role=/);
  });

  it("sets the names of systems as the formulas do, and the star of RCA₀* over the 0", () => {
    const t = text(0, 0, "RCA₀* ⊬ RCA₀", "x");
    expect(t).toContain("𝖱𝖢𝖠");
    expect(t).not.toContain("*<");
    expect(textWidth("RCA₀*", 20)).toBeLessThan(textWidth("RCA₀", 20) + 2);
    expect(text(0, 0, "Cauchy completeness", "x")).toContain(">Cauchy completeness<");
  });

  it("draws the line under a linked label with scripts itself", () => {
    expect(text(0, 0, "Σ¹₁ separation", "x", { "font-size": 17 })).toMatch(
      /<line [^>]*class="under"/,
    );
    expect(text(0, 0, "separation", "x", { "font-size": 17 })).not.toContain("<line");
  });

  it("leaves code as it is written", () => {
    expect(code(0, 0, "RCA₀.wkl", "x")).toContain(">RCA₀.wkl<");
  });
});

describe("the strata's data", () => {
  it("names only declarations of the API docs (when they are built)", () => {
    if (!docs.available) return;
    const names = [...STRATA.flatMap((s) => [s.lean, ...s.theorems.map((t) => t.lean)])];
    expect(names.filter((n) => !docs.exact(n))).toEqual([]);
  });

  it("marks comparability of well-orderings as a reversal", () => {
    const atr = STRATA.find((s) => s.name === "ATR₀");
    expect(atr?.theorems.find((t) => t.lean.endsWith("_iff_cwo"))?.kind).toBe("equivalent");
  });
});

describe("the systems' graph", () => {
  const row = new Map(NODES.map((n) => [n.id, n.row]));

  it("names only declarations of the API docs (when they are built)", () => {
    if (!docs.available) return;
    const names = [
      ...NODES.map((n) => n.lean),
      ...[...ARROWS, ...NOT].flatMap((a) => [a.lean, a.strict?.lean]),
    ].filter((n) => n !== undefined);
    expect(names.filter((n) => !docs.exact(n))).toEqual([]);
  });

  it("has every arrow lead down, between two of its nodes", () => {
    for (const a of [...ARROWS, ...NOT])
      expect(row.get(a.from), `${a.from} to ${a.to}`).toBeLessThan(row.get(a.to) ?? -Infinity);
  });

  it("leaves a proof out only where RCA₀ is part of the principle", () => {
    expect(ARROWS.filter((a) => !a.lean).every((a) => a.to === "rca")).toBe(true);
  });

  it("names a theorem for each thing that is not proved", () => {
    expect(NOT.every((a) => a.strict)).toBe(true);
  });
});

describe("the layers' data", () => {
  it("agrees with layerOf in ReverseMathTest.lean", () => {
    const test = readRepo("ReverseMathTest.lean");
    const zoo = /m == `ReverseMath\.Theories\.Zoo then some (\d+)/.exec(test)?.[1];
    const arms = [...test.matchAll(/\| ((?:"\w+"(?: \| )?)+) => some (\d+)/g)].flatMap((m) =>
      [...(m[1] ?? "").matchAll(/"(\w+)"/g)].map((f) => [f[1], Number(m[2])] as const),
    );
    const expected = new Map<string, number>([
      ...arms.map(([f, n]) => [f ?? "", n] as [string, number]),
      ["Theories.Zoo", Number(zoo)],
    ]);
    const drawn = new Map(
      LAYERS.flatMap((l) => l.folders.map((f) => [f.name, l.layer] as [string, number])),
    );
    expect(drawn).toEqual(expected);
  });

  it("names folders that exist", () => {
    for (const l of LAYERS)
      for (const f of l.folders)
        expect(
          repoHas(`ReverseMath/${f.name.replace(".", "/")}${f.name.includes(".") ? ".lean" : ""}`),
        ).toBe(true);
  });
});
