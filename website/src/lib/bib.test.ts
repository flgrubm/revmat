import { describe, expect, it } from "vitest";
import { authors, bibliography, bibText, parseBib } from "./bib";

describe("parseBib", () => {
  it("reads braced and quoted values", () => {
    const [e] = parseBib(
      '@book{Key2000,\n  author = {Doe, Jane},\n  title = "A {Title}",\n  year = {2000}\n}',
    );
    expect(e?.key).toBe("Key2000");
    expect(e?.type).toBe("book");
    expect(e?.fields["title"]).toBe("A {Title}");
  });
});

describe("bibText and authors", () => {
  it("turns accents, dashes and braces into text", () => {
    expect(bibText("H{\\'a}jek")).toBe("Hájek");
    expect(bibText("289--306")).toBe("289–306");
  });

  it("writes names first name first", () => {
    expect(authors("Simpson, Stephen G. and Smith, Rick L.")).toContain("Stephen G. Simpson");
    expect(authors("Jockusch, Jr., Carl G.")).toBe("Carl G. Jockusch, Jr.");
  });
});

describe("the repository's bibliography", () => {
  it("has Simpson's book", () => {
    expect(bibliography().map((e) => e.key)).toContain("Simpson2009");
  });
});
