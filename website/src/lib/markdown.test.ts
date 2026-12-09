import { fileURLToPath } from "node:url";
import { describe, expect, it } from "vitest";
import { LeanDocs } from "./lean-docs";
import { type RenderContext, renderInline, renderMarkdown, slug } from "./markdown";

const docs = new LeanDocs(fileURLToPath(new URL("./__fixtures__/docs", import.meta.url)));
const ctx: RenderContext = {
  base: "/revmat/",
  from: "test.md",
  docs,
  citations: new Set(["Simpson2009"]),
  strict: true,
};
const html = async (md: string, more: Partial<RenderContext> = {}) =>
  (await renderMarkdown(md, { ...ctx, ...more })).html;

describe("links into the API docs", () => {
  it("links lean:NAME to the declaration and lean:module:NAME to the module", async () => {
    const out = await html(
      "[the class](lean:ReverseMath.Model.Definable) and [its module](lean:module:ReverseMath.Model.Definable)",
    );
    expect(out).toContain(
      'href="/revmat/docs/ReverseMath/Model/Definable.html#ReverseMath.Model.Definable"',
    );
    expect(out).toContain('href="/revmat/docs/ReverseMath/Model/Definable.html"');
  });

  it("links Foundation's names", async () => {
    expect(await html("[sequences](lean:FFL.FirstOrder.Arithmetic.Seq)")).toContain(
      'href="/revmat/docs/Foundation/FirstOrder/Arithmetic/HFS/Seq.html#FFL.FirstOrder.Arithmetic.Seq"',
    );
  });

  it("fails on an unknown lean: name when strict", async () => {
    await expect(html("[x](lean:ReverseMath.nothing)")).rejects.toThrow(/lean:ReverseMath.nothing/);
    await expect(html("[x](lean:module:ReverseMath.RCA₀.kl_iff_aca)")).rejects.toThrow(/no module/);
  });

  it("keeps the words of a lean: link when not strict", async () => {
    const out = await html("[kept](lean:ReverseMath.nothing)", { strict: false });
    expect(out).toContain('<span class="unlinked">kept</span>');
  });

  it("links inline code that names a declaration or a constructor, once a section", async () => {
    const out = await html(
      "`RCA₀.kl_iff_aca` and `RCA₀.kl_iff_aca`, `IsArithHier.and`\n\n## B\n\n`RCA₀.kl_iff_aca`",
    );
    expect(out.match(/class="lean-link"/g)).toHaveLength(3);
  });

  it("leaves unknown inline code alone, even when strict", async () => {
    const out = await html("`𝗥𝗖𝗔₀` and `lake build`");
    expect(out).not.toContain("lean-link");
    expect(out).toContain("<code>𝗥𝗖𝗔₀</code>");
  });

  it("writes placeholders for quoted declarations without the docs", async () => {
    const out = await html("```lean decl=ReverseMath.RCA₀.kl_iff_aca\n```", {
      docs: new LeanDocs("/nonexistent"),
    });
    expect(out).toContain("decl-missing");
  });
});

describe("other links and citations", () => {
  it("puts the base path in front of links from the root", async () => {
    expect(await html("[the systems](/guide/systems/)")).toContain('href="/revmat/guide/systems/"');
  });

  it("links a citation and fails on an unknown key", async () => {
    expect(await html("[Simpson2009], Theorem III.7.2")).toContain(
      'href="/revmat/references/#Simpson2009"',
    );
    await expect(html("[Nobody2001]")).rejects.toThrow(/Nobody2001/);
  });
});

describe("tables", () => {
  it("renders an escaped pipe in a code span as |", async () => {
    const out = await html("| set | x |\n|---|---|\n| `{x \\| x ∈ X}` | 1 |");
    expect(out).toContain("<code>{x | x ∈ X}</code>");
    expect(out).toContain('class="table-wrap"');
  });
});

describe("structure", () => {
  it("gives headings ids and fails on a first-level heading", async () => {
    const r = await renderMarkdown("## König's lemma\n\ntext", ctx);
    expect(r.headings[0]?.id).toBe(slug("König's lemma"));
    await expect(html("# Title")).rejects.toThrow();
  });

  it("sets formulas as MathML", async () => {
    expect(await html("in $\\mathsf{RCA}_0$")).toContain("<math");
    expect(await renderInline("A *title* with $\\Sigma^0_1$", ctx)).toMatch(
      /^A <em>title<\/em> with/,
    );
  });

  it("fails on an unknown figure", async () => {
    await expect(html("```figure nothing\n```")).rejects.toThrow(/no figure named/);
  });
});
