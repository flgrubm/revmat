"""Subset the website's faces into src/fonts/ as WOFF2, and write their
advance widths to src/fonts/metrics.json.

Run by `nix run .#website-fonts` (modules/website/fonts.nix), which passes
the font directories of nixpkgs' `stix-two` and `julia-mono`, the
repository's root and the output directory. The output is committed, so
neither the site build nor the shell needs fontTools.

- STIX Two Text (The STIX Fonts Project, SIL OFL 1.1), prose and headings:
  its variable fonts, roman and italic, keeping the weight axis.
- STIX Two Math (the same), the formulas, rendered as MathML: a font with a
  MATH table, which the browser needs to lay out scripts, fractions and
  stretched brackets. Also the fallback for the symbols of prose that STIX
  Two Text lacks (∀, ⊢, ⟨ ⟩).
- JuliaMono (cormullion, SIL OFL 1.1), the Lean
  code: Regular only; it covers every symbol of the Lean sources.

The characters kept: Latin with its first extension, Greek, punctuation,
super- and subscripts, arrows and mathematical operators, and every
character of the repository's Lean sources, its README and DESIGN, and the
site's pages and sources (website/src). A face keeps those it has. The unit
tests (src/fonts/fonts.test.ts) fail when the Lean sources or the pages use a
character no face covers; run this again then.

metrics.json holds, per face and weight, the advance width of each kept
character in thousandths of an em, which the figures use to measure their
labels (src/figures/svg.ts), and the code points the faces cover. Of STIX Two
Math it holds the widths of what the figures take from it: the sans-serif
capitals, for the names of systems, and the signs FIGURE_SIGNS.
"""

import json
import sys
from pathlib import Path

from fontTools import subset
from fontTools.ttLib import TTFont
from fontTools.varLib import instancer

RANGES = [
    (0x0020, 0x007E),
    (0x00A0, 0x017F),
    (0x0300, 0x036F),
    (0x0370, 0x03FF),
    (0x2010, 0x205E),
    (0x2070, 0x209F),
    (0x2100, 0x214F),
    (0x2190, 0x21FF),
    (0x2200, 0x22FF),
    (0x27E8, 0x27EF),
]

# The math face keeps, beyond these, what formulas use: long and
# supplemental arrows, brackets, supplemental operators, and the letters of
# the mathematical alphanumerics that MathML takes its letters from for
# \mathit, \mathbf, \mathcal, \mathfrak, \mathbb, \mathsf and \mathtt, Latin
# and Greek, and its digits (and, through the characters of the sources,
# the bold sans-serif letters Foundation names theories with, 𝗜𝚺₁).
MATH_RANGES = RANGES + [
    (0x2300, 0x23FF),
    (0x27C0, 0x27FF),
    (0x2980, 0x2998),
    (0x2A00, 0x2A0C),
    (0x1D400, 0x1D4CF),
    (0x1D504, 0x1D56B),
    (0x1D5A0, 0x1D607),
    (0x1D670, 0x1D6A5),
    (0x1D6E2, 0x1D71B),
    (0x1D7CE, 0x1D7FF),
]

# The code face: the text ranges, box drawing and geometric shapes (▸),
# and every character of the sources.
MONO_RANGES = RANGES + [(0x2500, 0x25FF), (0x27C0, 0x27FF), (0x2980, 0x29FF)]

# The signs of the figures' labels that STIX Two Text lacks.
FIGURE_SIGNS = {ord(c) for c in "∗⊬⇒"}

TEXT_FEATURES = [
    "kern",
    "liga",
    "calt",
    "ccmp",
    "locl",
    "mark",
    "mkmk",
    "onum",
    "lnum",
    "pnum",
    "tnum",
    "smcp",
    "c2sc",
    "sups",
    "subs",
]


def characters(root: Path) -> set[int]:
    """Every character of the Lean sources, the README, DESIGN and the
    site's own sources and pages."""
    files = [root / "README.md", root / "DESIGN.md", root / "ReverseMath.lean"]
    files += sorted((root / "ReverseMath").rglob("*.lean"))
    files += [root / "ReverseMathTest.lean"]
    site = root / "website" / "src"
    files += sorted(
        p
        for p in site.rglob("*")
        if p.suffix in (".md", ".ts", ".astro", ".css") and "__fixtures__" not in p.parts
    )
    out: set[int] = set()
    for f in files:
        if f.is_file():
            out |= {ord(c) for c in f.read_text(encoding="utf-8") if ord(c) >= 0x20}
    return out


def expand(ranges: list[tuple[int, int]]) -> set[int]:
    return {cp for lo, hi in ranges for cp in range(lo, hi + 1)}


def write(font: TTFont, out: Path, features: list[str], unicodes: set[int]) -> set[int]:
    """Subsets `font` to `unicodes` (those it has) into `out`; returns the
    code points kept."""
    kept = set(font.getBestCmap()) & unicodes
    options = subset.Options()
    options.flavor = "woff2"
    options.layout_features = features
    options.name_IDs = ["*"]
    options.notdef_outline = True
    subsetter = subset.Subsetter(options)
    subsetter.populate(unicodes=sorted(kept))
    subsetter.subset(font)
    font.flavor = "woff2"
    font.save(out)
    print(f"{out.name}: {len(kept)} characters, {out.stat().st_size // 1024} KiB")
    return kept


def advances(path: Path, unicodes: set[int], weight: int | None) -> dict[str, int]:
    """Advance widths in thousandths of an em, at `weight` for a variable
    font."""
    font = TTFont(path)
    if weight is not None and "fvar" in font:
        font = instancer.instantiateVariableFont(font, {"wght": weight})
    cmap = font.getBestCmap()
    upem = font["head"].unitsPerEm
    hmtx = font["hmtx"]
    return {
        str(cp): round(hmtx[cmap[cp]][0] * 1000 / upem)
        for cp in sorted(unicodes)
        if cp in cmap
    }


def ranges_of(cps: set[int]) -> list[list[int]]:
    out: list[list[int]] = []
    for cp in sorted(cps):
        if out and out[-1][1] == cp - 1:
            out[-1][1] = cp
        else:
            out.append([cp, cp])
    return out


def main() -> None:
    stix, julia, root, out = (Path(a) for a in sys.argv[1:5])
    out.mkdir(parents=True, exist_ok=True)
    used = characters(root)

    roman = stix / "STIXTwoText[wght].ttf"
    italic = stix / "STIXTwoText-Italic[wght].ttf"
    text_set = expand(RANGES) | used
    kept_text = write(TTFont(roman), out / "stix-two-text.woff2", TEXT_FEATURES, text_set)
    write(TTFont(italic), out / "stix-two-text-italic.woff2", TEXT_FEATURES, text_set)

    # ssty: the script forms; ss04: the prime drawn for a superscript, which
    # Temml's primes ask for (site.css, `mo.tml-prime`).
    math_features = ["kern", "ccmp", "locl", "mark", "mkmk", "ssty", "dtls", "flac", "ss04"]
    kept_math = write(
        TTFont(stix / "STIXTwoMath-Regular.ttf"),
        out / "stix-two-math.woff2",
        math_features,
        expand(MATH_RANGES) | used,
    )

    mono = julia / "JuliaMono-Regular.ttf"
    kept_mono = write(
        TTFont(mono),
        out / "julia-mono.woff2",
        ["kern", "ccmp", "locl", "mark", "mkmk"],
        expand(MONO_RANGES) | used,
    )

    metrics = {
        "comment": "Written by scripts/fonts.py: advance widths in thousandths of an em.",
        "text": {
            "400": advances(roman, kept_text, 400),
            "600": advances(roman, kept_text, 600),
        },
        "figures": advances(
            stix / "STIXTwoMath-Regular.ttf",
            expand([(0x1D5A0, 0x1D5B9)]) | FIGURE_SIGNS,
            None,
        ),
        "math": ranges_of(kept_math),
        "mono": {"advance": advances(mono, {ord("M")}, None)[str(ord("M"))], "covers": ranges_of(kept_mono)},
        "textCovers": ranges_of(kept_text),
    }
    (out / "metrics.json").write_text(json.dumps(metrics, separators=(",", ":")) + "\n")
    print(f"metrics.json: {(out / 'metrics.json').stat().st_size // 1024} KiB")


if __name__ == "__main__":
    main()
