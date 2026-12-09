import { describe, expect, it } from "vitest";
import { fillHeaders, inlineCode, rebase, sha256, withPolicy } from "./csp-hashes";

describe("inlineCode", () => {
  it("hashes executable inline scripts and inline styles, not data blocks or external scripts", () => {
    const html =
      '<script>a()</script><script type="application/json">{}</script><script src="x.js"></script><style>p{}</style>';
    expect(inlineCode(html)).toEqual({ scripts: [sha256("a()")], styles: [sha256("p{}")] });
  });
});

describe("withPolicy", () => {
  it("puts the page's policy right after <meta charset>", () => {
    const page = '<html><head><meta charset="utf-8"><style>p{}</style></head></html>';
    const out = withPolicy(page, "p.html");
    expect(out).toMatch(
      /^<html><head><meta charset="utf-8"><meta http-equiv="Content-Security-Policy" content="default-src 'none'; /,
    );
    expect(out).toContain(`style-src 'self' '${sha256("p{}")}'`);
    expect(out).not.toContain("frame-ancestors");
  });

  it("fails on a page without <meta charset> or with a policy already", () => {
    expect(() => withPolicy("<html></html>", "p.html")).toThrow(/charset/);
    expect(() =>
      withPolicy(
        '<meta charset="utf-8"><meta http-equiv="Content-Security-Policy" content="">',
        "p",
      ),
    ).toThrow();
  });
});

describe("_headers", () => {
  it("fills the placeholders and rebases the paths", () => {
    const headers =
      "/*\n  Content-Security-Policy: script-src 'self' $INLINE_SCRIPT_HASHES; style-src 'self' $INLINE_STYLE_HASHES";
    const out = rebase(fillHeaders(headers, ["sha256-b", "sha256-a"], []), "/revmat/");
    expect(out).toBe(
      "/revmat/*\n  Content-Security-Policy: script-src 'self' 'sha256-a' 'sha256-b'; style-src 'self'",
    );
  });

  it("fails without the placeholders", () => {
    expect(() =>
      fillHeaders("/*\n  Content-Security-Policy: default-src 'none'", [], []),
    ).toThrow();
  });
});
