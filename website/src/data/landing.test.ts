import { describe, expect, it } from "vitest";
import { LEVELS, placeOf, THEOREMS } from "./landing";
import { STRATA } from "./strata";

describe("the landing page's column", () => {
  it("has the systems of the strata figure, in its order", () => {
    expect(LEVELS.map((l) => l.system)).toEqual(STRATA.map((s) => s.name));
  });

  it("takes each theorem's level from the figure", () => {
    const system = (name: string) => {
      const t = THEOREMS.find((x) => x.name === name);
      return t && STRATA[placeOf(t).level]?.name;
    };
    expect(system("Bolzano–Weierstrass")).toBe("ACA₀");
    expect(system("Heine–Borel")).toBe("WKL₀");
    expect(system("Least upper bound principle")).toBe("Z₂");
  });

  it("says why fewer axioms do not suffice, wherever the library separates", () => {
    for (const [i, l] of LEVELS.entries()) {
      expect(l.fails !== undefined, l.system).toBe(STRATA[i]?.separation !== undefined);
    }
  });

  it("has a rule in site.css for each theorem's answer", () => {
    // `.answer:nth-child(n)` is shown for the n-th theorem, up to 10.
    expect(THEOREMS.length).toBeLessThanOrEqual(10);
  });
});
