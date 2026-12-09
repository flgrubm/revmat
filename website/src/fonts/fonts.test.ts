/**
 * The subset fonts cover what the site sets: JuliaMono every character of
 * the library's Lean sources (quoted in code blocks) and of the code in the
 * pages and the README (whose "A taste" the landing page shows), so that no
 * character of code falls back to another face; and the three fonts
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
    expect(
      missing(pages().join(""), (cp) => covers(TEXT, cp) || covers(MATH, cp) || covers(MONO, cp)),
    ).toEqual([]);
  });

  it("JuliaMono has every character of the pages' code and the README's", () => {
    const code = [...pages(), readRepo("README.md")]
      .flatMap((md) => [
        ...md.matchAll(/^ *(`{3,})[^\n]*\n([\s\S]*?)^ *\1/gm).map((m) => m[2] ?? ""),
        ...md
          .replace(/^ *(`{3,})[^\n]*\n[\s\S]*?^ *\1/gm, "")
          .matchAll(/(`+)([^`]+?)\1/g)
          .map((m) => m[2] ?? ""),
      ])
      .join("");
    expect(code).toContain("⊨ₛ");
    expect(missing(code, (cp) => covers(MONO, cp))).toEqual([]);
  });
});

/** The text of the guide's and the examples' pages. */
function pages(): string[] {
  const dir = join(process.cwd(), "src", "content");
  return (readdirSync(dir, { recursive: true }) as string[])
    .filter((f) => f.endsWith(".md"))
    .map((f) => readFileSync(join(dir, f), "utf8"));
}
