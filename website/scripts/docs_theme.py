"""Give the API documentation the website's look.

    python3 docs_theme.py DOCS OUT

DOCS is doc-gen4's output (.lake/build/doc); OUT is the directory the API
docs are served from, which may be DOCS itself or a copy of it. Writes

- OUT/style.css: doc-gen4's stylesheet without its `@import`s of fonts from
  a CDN, followed by the website's theme (docs-theme/theme.css);
- OUT/fonts/: the website's faces (src/fonts/), which the theme loads.

Every page of the docs, and the navigation frame, loads the one `style.css`
at their root, so no page is rewritten. doc-gen4 has no setting for a theme:
the theme styles doc-gen4's markup, and fails here, before it is deployed,
when it names a class or id that doc-gen4 no longer writes. The names are
looked up in the selectors of doc-gen4's stylesheet, in the `class` and `id`
attributes of its general pages and of the library's own pages
(DOCS/ReverseMath/), and in the strings of its scripts. It also fails when
doc-gen4's stylesheet imports something it does not know to remove.
"""

import re
import shutil
import sys
from pathlib import Path

SITE = Path(__file__).resolve().parent.parent
THEME = SITE / "docs-theme" / "theme.css"
FONTS = SITE / "src" / "fonts"

REMOTE_IMPORT = re.compile(r"""^@import\s+url\(\s*['"]?https?://[^)]*\)\s*;\s*\n""", re.M)


def selector_names(css: str) -> set[str]:
    """The class and id names in the selectors of `css`."""
    css = re.sub(r"/\*.*?\*/", "", css, flags=re.S)
    css = re.sub(r"""(['"]).*?\1""", "", css)
    names = set()
    # The text before each `{` is a selector or an at-rule's prelude.
    for prelude in re.findall(r"([^{};]*)\{", css):
        if prelude.lstrip().startswith("@"):
            continue
        names.update(re.findall(r"[.#](-?[A-Za-z_][\w-]*)", prelude))
    return names


def doc_gen4_names(docs: Path) -> set[str]:
    """The classes and ids doc-gen4 uses: those in its stylesheet's
    selectors, in the `class` and `id` attributes of its general pages and
    the library's pages, and in the strings of its scripts."""
    names = selector_names((docs / "style.css").read_text(encoding="utf-8"))
    pages = [docs / "navbar.html", docs / "search.html", docs / "index.html"]
    pages += [docs / "ReverseMath.html", *sorted((docs / "ReverseMath").rglob("*.html"))]
    for page in (p for p in pages if p.exists()):
        for value in re.findall(r'\b(?:class|id)="([^"]*)"', page.read_text(encoding="utf-8")):
            names.update(value.split())
    for script in sorted(docs.glob("*.js")):
        for _, string in re.findall(r"""(['"`])((?:(?!\1).)*)\1""", script.read_text(encoding="utf-8")):
            names.update(re.findall(r"-?[A-Za-z_][\w-]*", string))
    return names


def main(docs: Path, out: Path) -> None:
    upstream = (docs / "style.css").read_text(encoding="utf-8")
    theme = THEME.read_text(encoding="utf-8")
    if "docs-theme/theme.css" in upstream:
        sys.exit(f"{docs / 'style.css'} is already themed; give doc-gen4's own output as DOCS")

    missing = sorted(selector_names(theme) - doc_gen4_names(docs))
    if missing:
        sys.exit(
            "docs-theme/theme.css names classes or ids that doc-gen4 no longer writes: "
            + ", ".join(missing)
            + ". Update the theme to doc-gen4's markup."
        )

    stripped = REMOTE_IMPORT.sub("", upstream)
    if "@import" in stripped:
        sys.exit(f"{docs / 'style.css'} imports something docs_theme.py does not remove")

    banner = (
        "/* doc-gen4's stylesheet, then the website's theme (website/docs-theme/theme.css),\n"
        "   joined by website/scripts/docs_theme.py. */\n"
    )
    (out / "style.css").write_text(banner + stripped + "\n" + theme, encoding="utf-8")
    (out / "fonts").mkdir(exist_ok=True)
    for font in sorted(FONTS.glob("*.woff2")) + sorted(FONTS.glob("*-OFL.txt")):
        shutil.copyfile(font, out / "fonts" / font.name)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: docs_theme.py DOCS OUT")
    main(Path(sys.argv[1]), Path(sys.argv[2]))
