/**
 * The subset fonts cover what the site sets: JuliaMono every character of
 * the library's Lean sources (quoted in code blocks), and the three fonts
 * together every character of the pages. A failure means a new character:
 * run `nix run .#website-fonts` (website/README.md, "Fonts").
 */
import { readdirSync, readFileSync } from "node:fs";
import { join } from "node:path";
import { describe, expect, it } from "vitest";
import { readRepo, repoPath } from "../lib/repo";
import metrics from "./metrics.json" with { type: "json" };

type Ranges = [number, number][];

const covers = (ranges: Ranges, cp: number) => ranges.some(([a, b]) => cp >= a && cp <= b);
const MONO = metrics.mono.covers as Ranges;
const TEXT = metrics.textCovers as Ranges;
const MATH = metrics.math as Ranges;

/** Characters that need no glyph: controls and spaces, variation selectors. */
const ignorable = (cp: number) =>
  cp < 0x20 || cp === 0x7f || (cp >= 0xfe00 && cp <= 0xfe0f) || cp === 0x200b;

function leanFiles(dir: string): string[] {
  return (readdirSync(repoPath(dir), { recursive: true }) as string[])
    .filter((f) => f.endsWith(".lean"))
    .map((f) => join(dir, f));
}

function missing(text: string, ok: (cp: number) => boolean): string[] {
  const out = new Set<string>();
  for (const ch of text) {
    const cp = ch.codePointAt(0) ?? 0;
    if (!ignorable(cp) && !ok(cp))
      out.add(`${ch} U+${cp.toString(16).toUpperCase().padStart(4, "0")}`);
  }
  return [...out];
}

describe("the fonts' coverage", () => {
  it("JuliaMono has every character of the Lean sources", () => {
    const text = ["ReverseMath.lean", "ReverseMathTest.lean", ...leanFiles("ReverseMath")]
      .map(readRepo)
      .join("");
    expect(missing(text, (cp) => covers(MONO, cp))).toEqual([]);
  });

  it("the fonts together have every character of the pages", () => {
    const dir = join(process.cwd(), "src", "content");
    const pages = (readdirSync(dir, { recursive: true }) as string[])
      .filter((f) => f.endsWith(".md"))
      .map((f) => readFileSync(join(dir, f), "utf8"))
      .join("");
    expect(
      missing(pages, (cp) => covers(TEXT, cp) || covers(MATH, cp) || covers(MONO, cp)),
    ).toEqual([]);
  });
});
