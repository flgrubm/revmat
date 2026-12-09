"""The `website-csp' check, on the built site.

GitHub Pages sends no headers of a site's choosing, so each page carries its
Content-Security-Policy in a <meta http-equiv> (website/README.md §5.2),
written by the build (website/src/integrations/csp-hashes.ts). This checks,
recomputing every hash independently:

- every HTML page has exactly one such <meta>, in its <head>, before any
  <script>, <style> or <link> (a policy applies only to what follows it);
- the policy is strict (stack specification §4): default-src 'none',
  base-uri 'none', form-action 'none', no 'unsafe-*', no data: or *, no
  directive a <meta> cannot carry (frame-ancestors, report-uri, sandbox);
- every executable inline <script> and every inline <style> of the page is
  allowed by its hash in that page's policy;
- no element of any page or SVG file has a `style' attribute, which the
  policy would make browsers ignore;
- `_headers', for hosts that read it, gives the whole site one policy with
  the same sources, every page's hashes, and frame-ancestors 'none'.

Usage: python3 csp.py SITE
"""

import base64
import hashlib
import html.parser
import pathlib
import re
import sys

site = pathlib.Path(sys.argv[1])
problems: list[str] = []

EXECUTABLE = ("", "module", "text/javascript", "application/javascript")
UNSAFE = ("'unsafe-inline'", "'unsafe-eval'", "'unsafe-hashes'", "data:", "*")
NOT_IN_META = ("frame-ancestors", "report-uri", "sandbox")


def sha256(code: str) -> str:
    return "sha256-" + base64.b64encode(hashlib.sha256(code.encode()).digest()).decode()


def directives(policy: str) -> dict[str, list[str]]:
    out: dict[str, list[str]] = {}
    for part in policy.split(";"):
        words = part.split()
        if words:
            if words[0] in out:
                problems.append(f"a policy names {words[0]} twice: {policy[:80]}…")
            out[words[0]] = words[1:]
    return out


def strict(where: str, d: dict[str, list[str]]) -> None:
    for needed in ("default-src", "base-uri", "form-action"):
        if d.get(needed) != ["'none'"]:
            problems.append(f"{where}: {needed} should be 'none', is {d.get(needed)}")
    for name, sources in d.items():
        for bad in UNSAFE:
            if bad in sources:
                problems.append(f"{where}: {name} allows {bad}")
        if any("$" in s for s in sources):
            problems.append(f"{where}: a placeholder was left in {name}")


def hashes(sources: list[str]) -> set[str]:
    return {s.strip("'") for s in sources if s.startswith("'sha256-")}


class Page(html.parser.HTMLParser):
    def __init__(self) -> None:
        super().__init__(convert_charrefs=False)
        self.inline: list[tuple[str, str]] = []
        self.styled: list[str] = []
        self.policies: list[str] = []
        self.in_head = False
        self.before_policy: list[str] = []
        self._open: str | None = None
        self._buffer: list[str] = []

    def handle_starttag(self, tag: str, attrs: list[tuple[str, str | None]]) -> None:
        a = dict(attrs)
        if "style" in a:
            self.styled.append(f"<{tag} style={a['style']!r}>")
        if tag == "head":
            self.in_head = True
        if tag == "meta" and (a.get("http-equiv") or "").lower() == "content-security-policy":
            if not self.in_head:
                problems.append("a policy <meta> outside <head>")
            self.policies.append(a.get("content") or "")
        if tag in ("script", "style", "link") and not self.policies:
            self.before_policy.append(tag)
        if tag in ("script", "style") and "src" not in a:
            kind = (a.get("type") or "").lower() if tag == "script" else ""
            self._open = tag if tag == "style" or kind in EXECUTABLE else None
            self._buffer = []

    handle_startendtag = handle_starttag

    def handle_endtag(self, tag: str) -> None:
        if tag == "head":
            self.in_head = False
        if self._open == tag:
            code = "".join(self._buffer)
            if code:
                self.inline.append((tag, code))
            self._open = None

    def handle_data(self, data: str) -> None:
        if self._open:
            self._buffer.append(data)


pages = sorted(site.rglob("*.html"))
svgs = sorted(site.rglob("*.svg"))
if not pages:
    problems.append("no HTML page in the site")

all_scripts: set[str] = set()
all_styles: set[str] = set()
sources: dict[str, list[str]] | None = None
for path in [*pages, *svgs]:
    rel = path.relative_to(site)
    page = Page()
    page.feed(path.read_text())
    problems += [f"{rel}: {s}" for s in page.styled]
    if path.suffix != ".html":
        continue
    if len(page.policies) != 1:
        problems.append(f"{rel}: {len(page.policies)} policy <meta> elements, should be 1")
        continue
    if page.before_policy:
        problems.append(f"{rel}: <{page.before_policy[0]}> before the policy <meta>")
    d = directives(page.policies[0])
    strict(str(rel), d)
    for name in NOT_IN_META:
        if name in d:
            problems.append(f"{rel}: {name} in a <meta> policy, where browsers ignore it")
    for tag, code in page.inline:
        allowed = hashes(d.get("script-src" if tag == "script" else "style-src", []))
        h = sha256(code)
        if h not in allowed:
            problems.append(f"{rel}: an inline <{tag}> its policy does not allow by hash")
        (all_scripts if tag == "script" else all_styles).add(h)
    # The pages share every source but the hashes.
    shape = {k: [s for s in v if not s.startswith("'sha256-")] for k, v in d.items()}
    if sources is None:
        sources = shape
    elif shape != sources:
        problems.append(f"{rel}: a policy other than the other pages'")

headers = site / "_headers"
if not headers.is_file():
    problems.append("_headers is missing")
else:
    policies = re.findall(r"^\s+Content-Security-Policy:\s*(.*)$", headers.read_text(), re.M)
    if len(policies) != 1:
        problems.append(f"_headers: {len(policies)} policies, should be 1")
    else:
        d = directives(policies[0])
        strict("_headers", d)
        if d.get("frame-ancestors") != ["'none'"]:
            problems.append("_headers: frame-ancestors should be 'none'")
        if not all_scripts <= hashes(d.get("script-src", [])):
            problems.append("_headers: misses the hash of a page's inline script")
        if not all_styles <= hashes(d.get("style-src", [])):
            problems.append("_headers: misses the hash of a page's inline style")

if problems:
    sys.exit("\n".join(problems))
print(
    f"{len(pages)} pages, each with a strict policy <meta> covering its inline code"
    f" ({len(all_scripts)} scripts, {len(all_styles)} styles by hash); {len(svgs)} SVG files;"
    " no style attribute; _headers agrees"
)
