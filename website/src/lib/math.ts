/**
 * Formulas: TeX as MathML, written by Temml at build time, so that a page
 * needs no script and no stylesheet of a maths library to show them; the
 * browser lays MathML out (MathML Core, in every engine since 2023) with
 * STIX Two Math (src/styles/site.css).
 *
 * Temml writes a few inline styles, which the site's Content-Security-Policy
 * would make browsers ignore: each becomes a class of site.css that does
 * the same, and a declaration without a class fails the build, naming the
 * formula. Temml also marks some elements with classes of its own
 * stylesheet (a prime's glyph, the italic correction of a superscript, an
 * underline), which the site does not load: site.css styles those the
 * pages use, and any other fails the build. A formula Temml cannot read
 * fails the build too.
 */
import temml from "temml";

/** Temml's inline styles, declaration by declaration, as site.css's
 * classes; `display: block math` is what the browser gives
 * `<math display="block">` anyway. */
const STYLE_CLASSES: Record<string, string> = {
  "display:block math": "",
  "padding-left:0em": "tml-pl-0",
  "padding-right:0em": "tml-pr-0",
  "padding-left:0pt": "tml-pl-0",
  "padding-right:0pt": "tml-pr-0",
  "padding-left:1em": "tml-pl-1",
  // An array's column separation (\arraycolsep).
  "padding-left:5.9776pt": "tml-pl-col",
  "padding-right:5.9776pt": "tml-pr-col",
  // An accent's base keeps its size.
  "math-depth:0": "tml-md-0",
};

/** Temml's own classes that site.css styles, as Temml-STIX2.css does
 * (`tml-display` by `.math-display math`; `mathcal` needs no style, being
 * STIX Two Math's own script letters): primes, italic correction, lines over
 * and under, accents (`\bar`, `\hat`, `\tilde`, `\vec`, `\dot`), and the
 * alignment and row spacing of arrays (`cases`, `aligned`, `array`). */
const TEMML_CLASSES = new Set([
  "mathcal",
  "tml-display",
  "tml-prime",
  "tml-sml-pad",
  "tml-med-pad",
  "tml-lrg-pad",
  "tml-overline",
  "tml-underline",
  "tml-vec",
  "chr-sml",
  "chr-med",
  "chr-lrg",
  "chr-sml-vec",
  "chr-med-vec",
  "chr-lrg-vec",
  "wbk-acc",
  "wbk-sml",
  "wbk-med",
  "wbk-lrg",
  "wbk-sml-acc",
  "wbk-med-acc",
  "wbk-lrg-acc",
  "wbk-sml-vec",
  "wbk-med-vec",
  "wbk-lrg-vec",
  "tml-left",
  "tml-right",
  "tml-jot",
  "tml-small",
]);

/** A run of sans-serif letters (`\mathsf{RCA}`): Temml writes one <mi> a
 * letter, which reads as a product of variables; one <mi> holds the word. */
const SANS_RUN = /(?:<mi>[\u{1D5A0}-\u{1D5D3}\u{1D7E2}-\u{1D7EB}]<\/mi>){2,}/gu;

/** Temml's output with its inline styles turned into classes; a class of
 * Temml's that site.css lacks fails. */
export function tidy(out: string, tex: string): string {
  return out
    .replace(SANS_RUN, (run) => `<mi>${run.replace(/<\/?mi>/g, "")}</mi>`)
    .replace(/<([a-z]+)([^>]*)>/g, (tag, name: string, attrs: string) => {
      for (const c of /\sclass="([^"]*)"/.exec(attrs)?.[1]?.split(" ") ?? []) {
        if (c !== "" && !TEMML_CLASSES.has(c)) {
          throw new Error(`the formula needs Temml's class ${c}, which site.css lacks: ${tex}`);
        }
      }
      const style = /\sstyle="([^"]*)"/.exec(attrs);
      if (!style) return tag;
      const added = (style[1] ?? "")
        .split(";")
        .map((d) => d.trim().replace(/:\s+/, ":"))
        .filter((d) => d !== "")
        .map((d) => {
          const cls = STYLE_CLASSES[d];
          if (cls === undefined) {
            throw new Error(`the formula needs the inline style ${d}, which has no class: ${tex}`);
          }
          return cls;
        })
        .filter((c) => c !== "");
      let rest = attrs.replace(style[0], "");
      const cls = /\sclass="([^"]*)"/.exec(rest);
      const classes = [...(cls?.[1] ? cls[1].split(" ") : []), ...added];
      if (cls) rest = rest.replace(cls[0], "");
      return `<${name}${classes.length > 0 ? ` class="${classes.join(" ")}"` : ""}${rest}>`;
    });
}

/** A formula in TeX as MathML, with the TeX as an annotation. */
export function mathml(tex: string, display: boolean): string {
  const out = temml.renderToString(tex, {
    displayMode: display,
    annotate: true,
    throwOnError: true,
  });
  return tidy(out, tex);
}

/** The characters a formula shows, without its annotation: its plain
 * reading, for a page's description or a heading's entry in a list. */
export function readingOf(mathml: string): string {
  return mathml
    .replace(/<annotation[^>]*>[\s\S]*?<\/annotation>/g, "")
    .replace(/<[^>]+>/g, "")
    .replace(/&lt;/g, "<")
    .replace(/&gt;/g, ">")
    .replace(/&amp;/g, "&")
    .replace(/\s+/g, "")
    .replace(/[\u{1D400}-\u{1D7FF}]/gu, (c) => c.normalize("NFKC"));
}

const GREEK: Record<string, string> = {
  alpha: "α",
  beta: "β",
  gamma: "γ",
  delta: "δ",
  varepsilon: "ε",
  epsilon: "ε",
  theta: "θ",
  lambda: "λ",
  mu: "μ",
  pi: "π",
  sigma: "σ",
  tau: "τ",
  varphi: "φ",
  phi: "φ",
  psi: "ψ",
  omega: "ω",
  Gamma: "Γ",
  Delta: "Δ",
  Theta: "Θ",
  Pi: "Π",
  Sigma: "Σ",
  Phi: "Φ",
  Omega: "Ω",
};

const SYMBOLS: Record<string, string> = {
  to: "→",
  rightarrow: "→",
  leftrightarrow: "↔",
  iff: "↔",
  vdash: "⊢",
  nvdash: "⊬",
  models: "⊨",
  forall: "∀",
  exists: "∃",
  in: "∈",
  notin: "∉",
  subseteq: "⊆",
  neg: "¬",
  land: "∧",
  lor: "∨",
  le: "≤",
  leq: "≤",
  ge: "≥",
  geq: "≥",
  neq: "≠",
  mid: "∣",
  ldots: "…",
  dots: "…",
  cdot: "·",
  infty: "∞",
  omega: "ω",
  mathbb: "",
};

const SUP: Record<string, string> = {
  "0": "⁰",
  "1": "¹",
  "2": "²",
  "3": "³",
  "4": "⁴",
  "5": "⁵",
  "6": "⁶",
  "7": "⁷",
  "8": "⁸",
  "9": "⁹",
  n: "ⁿ",
  i: "ⁱ",
  "+": "⁺",
  "-": "⁻",
};

const SUB: Record<string, string> = {
  "0": "₀",
  "1": "₁",
  "2": "₂",
  "3": "₃",
  "4": "₄",
  "5": "₅",
  "6": "₆",
  "7": "₇",
  "8": "₈",
  "9": "₉",
  k: "ₖ",
  n: "ₙ",
  i: "ᵢ",
  j: "ⱼ",
  m: "ₘ",
  "+": "₊",
  "-": "₋",
};

/** TeX as plain Unicode text, for places that cannot hold MathML (a page's
 * <title>, its description): `\Pi^1_1\text{-}\mathsf{CA}_0` → `Π¹₁-CA₀`.
 * A script that has no Unicode form keeps `^` or `_`. */
export function texReading(tex: string): string {
  const script = (map: Record<string, string>, mark: string) => (_: string, body: string) => {
    const chars = [...body];
    return chars.every((c) => map[c] !== undefined)
      ? chars.map((c) => map[c]).join("")
      : `${mark}${body}`;
  };
  return tex
    .replace(/\\(?:mathsf|mathrm|text|mathbf|mathit|operatorname|mathbb)\s*\{([^{}]*)\}/g, "$1")
    .replace(/\\([A-Za-z]+)/g, (all, name: string) => GREEK[name] ?? SYMBOLS[name] ?? all)
    .replace(/\^\{([^{}]*)\}/g, script(SUP, "^"))
    .replace(/\^(.)/gu, script(SUP, "^"))
    .replace(/_\{([^{}]*)\}/g, script(SUB, "_"))
    .replace(/_(.)/gu, script(SUB, "_"))
    .replace(/\\[,;!: ]/g, " ")
    .replace(/[{}]/g, "")
    .replace(/\s+/g, " ")
    .trim();
}

/** A line of text with `$…$` formulas, as plain text. */
export function plainText(text: string): string {
  return text.replace(/\$([^$]+)\$/g, (_, tex: string) => texReading(tex));
}
