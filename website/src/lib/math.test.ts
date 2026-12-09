import { describe, expect, it } from "vitest";
import { mathml, plainText, texReading } from "./math";

describe("texReading", () => {
  it("reads the systems' names as Unicode", () => {
    expect(texReading("\\Pi^1_1\\text{-}\\mathsf{CA}_0")).toBe("Π¹₁-CA₀");
    expect(texReading("\\mathsf{RCA}_0")).toBe("RCA₀");
    expect(texReading("\\Sigma^0_1")).toBe("Σ⁰₁");
    expect(texReading("\\mathsf{RT}^1_{<\\infty}")).toBe("RT¹_<∞");
  });

  it("replaces the formulas of a text", () => {
    expect(plainText("Working in $\\mathsf{WKL}_0$")).toBe("Working in WKL₀");
  });
});

describe("mathml", () => {
  it("has no style attribute", () => {
    for (const tex of [
      "\\Pi^1_1\\text{-}\\mathsf{CA}_0",
      "\\forall X \\, \\exists Y",
      "\\mathsf{RCA}_0 \\nvdash \\mathsf{WKL}_0",
    ]) {
      expect(mathml(tex, false)).not.toMatch(/\sstyle=/);
      expect(mathml(tex, true)).not.toMatch(/\sstyle=/);
    }
  });

  it("keeps the classes of Temml's that site.css styles", () => {
    expect(mathml("s'", false)).toMatch(/class="tml-prime/);
    expect(mathml("\\underline{n}", false)).toMatch(/class="tml-underline"/);
  });

  it("builds accents, cases and aligned, with classes site.css has", () => {
    for (const tex of [
      "\\bar{x}",
      "\\hat{f}",
      "\\tilde{A}",
      "\\vec{v}",
      "\\dot{x}",
      "\\bar{\\varphi}",
      "f(x) = \\begin{cases} 0 & x < 1 \\\\ 1 & \\text{otherwise} \\end{cases}",
      "\\begin{aligned} a &= b \\\\ c &= d \\end{aligned}",
      "\\begin{pmatrix} a & b \\\\ c & d \\end{pmatrix}",
      "\\begin{array}{lr} a & b \\end{array}",
    ]) {
      for (const display of [false, true]) {
        expect(mathml(tex, display)).not.toMatch(/\sstyle=/);
      }
    }
    expect(mathml("\\begin{aligned} a &= b \\end{aligned}", true)).toMatch(/tml-jot/);
  });

  it("fails on a class of Temml's that site.css lacks", () => {
    expect(() => mathml("\\mathscr{A}", false)).toThrow(/mathscr/);
  });
});
