"""Give the API documentation the website's look and its navigation.

    python3 docs_theme.py DOCS OUT

DOCS is doc-gen4's output (.lake/build/doc); OUT is the directory the API
docs are served from, a copy of DOCS, or DOCS itself. Writes

- OUT/style.css: doc-gen4's stylesheet without its `@import`s of fonts from
  a CDN, followed by the website's theme (docs-theme/theme.css);
- OUT/fonts/: the website's faces (src/fonts/), which the theme loads;
- every page of OUT, with the website's wordmark and sections
  (src/data/sections.json) added to the page's header, so that a reader can
  go back to the website, and a name for the search field, which doc-gen4
  leaves without one. Fails when a page's header is not doc-gen4's.

Every page of the docs, and the navigation frame, loads the one `style.css`
at their root. doc-gen4 has no setting for a theme: the theme styles doc-gen4's markup, and fails here, before it is deployed,
when it names a class or id that doc-gen4 no longer writes. The names are
looked up in the selectors of doc-gen4's stylesheet, in the `class` and `id`
attributes of its general pages and of the library's own pages
(DOCS/ReverseMath/), and in the strings of its scripts. It also fails when
doc-gen4's stylesheet imports something it does not know to remove.
"""

import html
import json
import re
import shutil
import sys
from pathlib import Path

SITE = Path(__file__).resolve().parent.parent
THEME = SITE / "docs-theme" / "theme.css"
FONTS = SITE / "src" / "fonts"
SECTIONS = SITE / "src" / "data" / "sections.json"
MARK = SITE / "src" / "components" / "Mark.astro"

# The start of a page's header, and the path from the page to the docs' root,
# which doc-gen4 writes before the name of every file it links.
HEADER = "<header>"
# The header's search field.
SEARCH = '<input type="text" name="q" autocomplete="off"/>'
NAMED_SEARCH = SEARCH.replace("/>", ' placeholder="Search" aria-label="Search the API docs"/>')
ROOT = re.compile(r'<link rel="stylesheet" href="([./]*)style\.css"/>')
# The pages without a header: the list of modules, which the others show in a
# frame, and the redirect from a name to its page.
NO_HEADER = {"navbar.html", "find/index.html"}
# The classes that `site_bar` adds, which the theme styles too.
OWN_NAMES = {"site-bar", "wordmark", "site-sections", "mark-0", "mark-1", "mark-2"}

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


def site_bar(root: str) -> str:
    """The website's wordmark and sections, as the website's header has them
    (src/layouts/Base.astro), for a page `root` away from the docs' root. Not
    a <nav>, which doc-gen4's stylesheet makes a side column."""
    site = f"{root}../"
    mark = MARK.read_text(encoding="utf-8").split("---")[-1].strip()
    links = "".join(
        f'<li><a href="{html.escape(site + s["path"])}"'
        + (' aria-current="true"' if s["id"] == "docs" else "")
        + f">{html.escape(s['label'])}</a></li>"
        for s in json.loads(SECTIONS.read_text(encoding="utf-8"))
    )
    return (
        f'<div class="site-bar"><a class="wordmark" href="{html.escape(site)}" '
        f'aria-label="revmat, the home page">{mark}<span>revmat</span></a>'
        f'<div class="site-sections" role="navigation" aria-label="Sections of the website">'
        f"<ul>{links}</ul></div></div>"
    )


def add_navigation(out: Path) -> None:
    """Adds the website's navigation to the header of every page under `out`."""
    bars: dict[str, str] = {}
    for page in out.rglob("*.html"):
        text = page.read_text(encoding="utf-8")
        if page.relative_to(out).as_posix() in NO_HEADER or 'class="site-bar"' in text:
            continue
        root = ROOT.search(text)
        if root is None or text.count(HEADER) != 1 or SEARCH not in text:
            sys.exit(f"{page}: not a page with doc-gen4's header; update docs_theme.py")
        prefix = root[1]
        if prefix not in bars:
            bars[prefix] = site_bar(prefix)
        text = text.replace(HEADER, HEADER + bars[prefix]).replace(SEARCH, NAMED_SEARCH)
        page.write_text(text, encoding="utf-8")


def main(docs: Path, out: Path) -> None:
    upstream = (docs / "style.css").read_text(encoding="utf-8")
    theme = THEME.read_text(encoding="utf-8")
    if "docs-theme/theme.css" in upstream:
        sys.exit(f"{docs / 'style.css'} is already themed; give doc-gen4's own output as DOCS")

    missing = sorted(selector_names(theme) - doc_gen4_names(docs) - OWN_NAMES)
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
    add_navigation(out)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        sys.exit("usage: docs_theme.py DOCS OUT")
    main(Path(sys.argv[1]), Path(sys.argv[2]))
