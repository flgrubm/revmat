import { fileURLToPath } from "node:url";
import { describe, expect, it } from "vitest";
import {
  checkSource,
  LeanDocs,
  SourceError,
  signatureOf,
  sourceRanges,
  statementOf,
} from "./lean-docs";

const FIXTURE = fileURLToPath(new URL("./__fixtures__/docs", import.meta.url));

describe("sourceRanges", () => {
  it("reads the lines of each declaration of a module page", () => {
    const html =
      '<div class="decl" id="ReverseMath.RCA₀.kl_iff_aca"><div class="theorem"><div class="gh_link">' +
      '<a href="https://github.com/flgrubm/revmat/blob/abc/ReverseMath/Principles/KL.lean#L254-L259">source</a></div></div></div>' +
      '<div class="decl" id="ReverseMath.a&amp;b"><div class="def"><div class="gh_link">' +
      '<a href="https://github.com/x/y/blob/abc/A.lean#L3-L4">source</a></div></div></div>';
    const ranges = sourceRanges(html);
    expect(ranges.get("ReverseMath.RCA₀.kl_iff_aca")).toEqual({ start: 254, end: 259 });
    expect(ranges.get("ReverseMath.a&b")).toEqual({ start: 3, end: 4 });
  });
});

describe("checkSource", () => {
  it("accepts the declaration's header, after its docstring", () => {
    const code =
      "/-- König's lemma.\ntheorem foo is not here -/\ntheorem kl_iff_aca : KL 𝔐 ↔ ACA 𝔐 := by\n  sorry";
    expect(() => checkSource("ReverseMath.RCA₀.kl_iff_aca", code, "t")).not.toThrow();
  });

  it("rejects lines that declare something else, asking for the docs to be rebuilt", () => {
    expect(() =>
      checkSource("ReverseMath.RCA₀.kl_iff_aca", "theorem other : True := trivial", "t"),
    ).toThrow(/rebuild the docs \(`docs`\)/);
    expect(() => checkSource("ReverseMath.RCA₀.kl_iff_aca", "-- nothing", "t")).toThrow(
      SourceError,
    );
  });
});

describe("statementOf", () => {
  it("cuts at the top-level :=", () => {
    const code =
      "/-- A docstring with := inside. -/\ntheorem setOf_mem {P : 𝔐.N → Prop} (hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) :\n    {x | P x} ∈ 𝔐.sets :=\n  proof";
    const s = statementOf(code);
    expect(s).toContain("(hσ : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)");
    expect(s.trimEnd().endsWith("{x | P x} ∈ 𝔐.sets")).toBe(true);
    expect(s).not.toContain("proof");
  });

  it("cuts at `where` and at the first pattern-matching arm", () => {
    expect(statementOf("structure S where\n  x : Nat").trim()).toBe("structure S");
    expect(statementOf("def f : Nat → Nat\n  | 0 => 1\n  | n + 1 => n").trim()).toBe(
      "def f : Nat → Nat",
    );
  });
});

describe("signatureOf", () => {
  it("drops the docstring and the attributes", () => {
    expect(
      signatureOf("/-- The theorem\nsays so. -/\n@[simp]\ntheorem a :\n    P := by\n  trivial"),
    ).toBe("theorem a :\n    P");
  });
});

describe("LeanDocs", () => {
  const docs = new LeanDocs(FIXTURE);

  it("finds a declaration by its full name or without ReverseMath.", () => {
    expect(docs.find("RCA₀.kl_iff_aca")?.link).toBe(
      "ReverseMath/Principles/KL.html#ReverseMath.RCA₀.kl_iff_aca",
    );
    expect(docs.find("ReverseMath.RCA₀.kl_iff_aca")?.kind).toBe("declaration");
    expect(docs.exact("RCA₀.kl_iff_aca")).toBeUndefined();
  });

  it("finds constructors and Foundation's names", () => {
    expect(docs.find("IsArithHier.and")?.declKind).toBe("ctor");
    expect(docs.exact("FFL.FirstOrder.Arithmetic.Seq")?.link).toMatch(/^Foundation\//);
  });

  it("prefers the declaration where a name is also a module; module() picks the module", () => {
    expect(docs.exact("ReverseMath.Model.Definable")?.kind).toBe("declaration");
    expect(docs.module("ReverseMath.Model.Definable")?.link).toBe(
      "ReverseMath/Model/Definable.html",
    );
    expect(docs.module("ReverseMath")?.link).toBe("ReverseMath.html");
    expect(docs.module("ReverseMath.RCA₀.kl_iff_aca")).toBeUndefined();
  });

  it("is unavailable without the docs, and finds nothing", () => {
    const none = new LeanDocs("/nonexistent");
    expect(none.available).toBe(false);
    expect(none.find("RCA₀")).toBeUndefined();
  });
});
