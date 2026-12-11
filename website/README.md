# The website

The library's website: a landing page, a guide, worked examples and the references, with the
doc-gen4 API documentation beside them. Served by GitHub Pages at
<https://flgrubm.github.io/revmat/>, the API docs at <https://flgrubm.github.io/revmat/docs/>.
Static pages built by Astro, with no script; the pages are Markdown in `src/content/`, whose
syntax [CONTENT.md](CONTENT.md) describes for authors.

The stack is the author's shared specification (`~/Projects/own/website-stack/stack-spec.md`,
cited as "spec §n"), with the departures in [§5](#5-departures-from-the-stack-specification).

## Pages

| address | page | source |
|---|---|---|
| `/` | landing: some theorems and the systems they are equivalent to, statements in Lean, topics, what to check | `src/pages/index.astro`, `src/data/landing.ts`, `src/data/strata.ts` |
| `/guide/`, `/guide/<slug>/` | the guide | `src/content/guide/<slug>.md` |
| `/examples/`, `/examples/<slug>/` | worked examples | `src/content/examples/<slug>.md` |
| `/references/` | the bibliography, each entry at the anchor of its key | `docs/references.bib` |
| `/docs/` | the API documentation, in the site's look | `.lake/build/doc`, copied in by the workflow; `scripts/docs_theme.py` adds the site's header and the stylesheet `docs-theme/theme.css` |
| `/fixtures/<slug>/` | a test page of every feature, only with `SITE_FIXTURES=1` | `src/lib/__fixtures__/guide/` |

## Commands

In the `website` dev shell: `cd website` with direnv (`direnv allow` once), or
`nix develop .#website`. Entering it links `node_modules` (built by Nix) and the repository at
`.cache/repo`.

| command | does |
|---|---|
| `dev` | Astro's dev server |
| `build` | `astro build` into `dist/`, with the API docs if `docs` has built them (`.cache/lean-docs` → `../.lake/build/doc`) |
| `preview [PORT]` | serves `dist/` under `/revmat/`, with the API docs in the site's look at `/revmat/docs/`, as GitHub Pages will; build with `BASE_PATH=/revmat/` first |
| `tests` | Vitest |
| `lint` | Biome, then `astro check` |
| `check-site` | Vitest, Biome, `astro check`, then the CSP check on `dist/` |

Environment of `build`: `BASE_PATH` (default `/`; CI sets `/revmat/`), `REQUIRE_LEAN_DOCS=1`
(fail when the API docs are missing or a name is unknown; CI sets it), `SITE_FIXTURES=1` (build
the fixture page).

From the repository root: `nix flake check` runs the checks `website-site` (builds without the
API docs), `website-unit`, `website-typecheck`, `website-lint` and `website-csp`;
`nix run .#website-fonts` remakes the subset fonts.

## How it works

- **Collections.** `src/content.config.ts` loads both directories with Astro's `glob` loader and
  checks the frontmatter (`title`, `summary`, `order`, and optionally `group`, a heading of the
  section's index). Astro does not render the Markdown
  (`deferRender`); `src/lib/markdown.ts` does, from the entry's body.
- **The pipeline** (`src/lib/markdown.ts`): remark-parse, remark-gfm, remark-math, remark-rehype,
  then steps on the HTML tree, then rehype-stringify.

| CONTENT.md feature | implementation |
|---|---|
| frontmatter | `src/content.config.ts`; titles and summaries may hold `$…$` and are rendered inline |
| `$…$`, `$$…$$` | Temml to MathML (`src/lib/math.ts`); Temml's few inline styles become `tml-*` classes, and an unknown one fails the build; so does a class of Temml's own stylesheet that `site.css` does not style (it styles those for primes, italic correction and `\underline`) |
| ` ```lean ` | Shiki's `lean` grammar, tokens as classes `tk-<role>` (`src/lib/highlight.ts`); also `sh`, `nix`, `toml`, `json` |
| ` ```lean decl=NAME ` | `src/lib/lean-docs.ts`: the declaration's module page in the API docs gives its lines (`#L<start>-L<end>` of its source link); the lines are read from the working tree, and the first declaration in them must have the name's last component, else the build fails with "rebuild the docs (`docs`)". The header links the entry in the API docs and `github.com/flgrubm/revmat/blob/main/<path>#L<start>-L<end>` |
| `decl=NAME statement` | cut at the first `:=` outside brackets, comments and strings (or at `where`, or a line starting with `\|`) |
| `decl=NAME signature` | the statement without the docstring and the attributes above it |
| `[text](lean:NAME)` | the declaration's entry; if no declaration has the name, the module's page |
| `[text](lean:module:NAME)` | the module's page. For the names that are both a module and a declaration (`ReverseMath.Model.Definable`, `ReverseMath.Model.DefinableFn`), `lean:NAME` is the declaration |
| inline code equal to a name | links the declaration (constructors included) or module, full or without `ReverseMath.`; Foundation, Mathlib and Lean core names too |
| `[Simpson2009]` | links `/references/#Simpson2009`; a bracketed key not in `docs/references.bib` fails the build |
| `/`-links | get the base path |
| ` ```figure NAME ` | `src/figures/`, data in `src/data/` (below); an unknown name fails the build |

- **Unknown names.** Without the API docs the build succeeds: links keep their words, quoted
  declarations are placeholders. With the docs, an unknown `lean:` or `decl=` name is a warning,
  and an error with `REQUIRE_LEAN_DOCS=1`. Inline code that names nothing (a scoped notation such
  as `𝗥𝗖𝗔₀`) stays plain code, never an error.
- **Choices beyond CONTENT.md.**
  - Inline code links the first time a name appears in each `##` section, not every time.
  - `decl=` quotes only the library's own declarations (modules under `ReverseMath`); Foundation's
    sources are not in the repository.
  - A first-level heading in a page's body fails the build: the title is the only one.
  - An arrow of the graph of systems links to the example that quotes its declaration (a ` ```lean decl=NAME `
    block, the first example in reading order), otherwise to the API docs.
- **Typesetting** (`src/lib/typeset.ts`): curly quotes and dashes, a no-break space after
  "Theorem", "Section", "§" and between initials, and a formula of one or two symbols kept on the
  line of the word before it.
- **Figures.** Drawn at build time as inline SVG, coloured by classes of `src/styles/site.css` (so
  they follow the dark scheme and the CSP), measured with the fonts' advance widths
  (`src/fonts/metrics.json`). A figure too wide for a phone is drawn twice, wide and narrow (the
  systems three times, with a medium width between), and a container query in CSS shows the one
  that fits the width the figure gets. A drawing is never scaled up past its own size, and scaled
  down by at most 0.85, so its text stays near the size it was set at. Labels are Unicode
  (`Π¹₁-CA₀`): `text` in `src/figures/svg.ts` sets their scripts and the sans-serif names of systems
  as the formulas of the pages do. Each figure's data file names its sources:

| figure | data | from |
|---|---|---|
| `strata` | `src/data/strata.ts` | ReverseMath.lean ("The systems", "Headline results"), `Theories/Zoo.lean` (implications, separations, what is not covered), the README |
| `layers` | `src/data/layers.ts` | CLAUDE.md ("Architecture"), `layerOf` in ReverseMathTest.lean (a unit test compares them); module counts read from the repository at build time |
| `pipeline` | `src/data/pipeline.ts` | `RCA₀.setOf_mem`, `Meta/Definability.lean`, `Model/Definable.lean`, ReverseMathTest.lean's axioms |
| `bridge` | `src/data/bridge.ts` | DESIGN.md §3–4, `Model/FirstOrder.lean`, `RCA₀.models_ISigma1`, `Model.toStruc` |

- **CSP** (`src/integrations/csp-hashes.ts`, §5.2): after the build, each page gets a
  `<meta http-equiv="Content-Security-Policy">` right after `<meta charset>`, with the hashes of
  its own inline scripts and styles (there are none today); `public/_headers` is filled with the
  union. `modules/website/_checks/csp.py` checks all of it again, and that no element has a
  `style` attribute.
- **The API docs' look** (`docs-theme/theme.css`, `scripts/docs_theme.py`). doc-gen4 has no
  setting for a theme, but every page it writes, and the list of modules it shows in a frame,
  loads one stylesheet: `style.css` at the root of the docs. `python3 scripts/docs_theme.py DOCS
  OUT` writes `OUT/style.css`, which is doc-gen4's stylesheet without its `@import`s of fonts from a
  CDN, followed by the theme, and copies the site's fonts to `OUT/fonts/`. It also puts the site's
  name and its sections at the top of the header of every page in `OUT`, so that a reader can go back
  to the guide and the examples; `src/data/sections.json` lists the sections for both headers. The
  workflow and `preview` run it on a copy of the docs, so `.lake/build/doc` stays as Lake wrote
  it.
  - *What the theme sets*: the site's colours in both schemes, and in the scheme a reader picks
    in the docs' settings; its fonts, type scale, measure and links; no motion. A declaration
    has a bar beside it in the colour of its kind: ink for a theorem, the blue of names for a
    structure, inductive type or class, the red of constants for an axiom, grey for a
    definition. Names in a signature are coloured as in the site's Lean and break where they
    must on a phone.
  - *What stays doc-gen4's*: the layout (a fixed header, the modules on the left, the page's
    declarations on the right), the module's name and the search in the header, and the formulas of
    docstrings, typeset by MathJax from a CDN; the library's own docstrings have none.
  - *When doc-gen4 changes*: the script fails if a page lacks the header it extends, or if a class
    or id that the theme styles no longer occurs in doc-gen4's stylesheet, its scripts or the
    library's pages. So a doc-gen4 update that renames a class stops the workflow instead of
    deploying half-styled docs.
  - The theme copies the site's tokens (colours, scale, spacing) from `src/styles/site.css`;
    change them in both. The site's fonts are subset to this repository's characters, so a page
    of Mathlib or Lean's core may take a symbol from the reader's own fonts.
- **Fonts.** `scripts/fonts.py` (run by `nix run .#website-fonts`) subsets nixpkgs' STIX Two
  Text (roman, italic), STIX Two Math and JuliaMono to the ranges the site needs plus every
  character of the repository's Lean sources, README, DESIGN and pages, and writes their metrics.
  A unit test fails when the Lean sources or the pages gain a character the fonts lack.

## Design

- **Colours.** Paper `#F1F4F2`, ink `#13202A`, muted `#4F5E66`, rule `#C9D3D0`, links violet
  `#5A3E9E` (dark scheme: `#10181D`, `#E3EAE7`, `#A3B1AE`, `#2E3D42`, `#B8A4F2`). The strata ramp,
  weakest first: RCA₀* `#F0EBC5`, RCA₀ `#CEDEAB`, WKL₀ `#9ECCA0`, ACA₀ `#70B39E`, ATR₀ `#4D969E`,
  Π¹₁-CA₀ `#286180`, Z₂ `#1D3459`, from straw over green to navy. The lightness falls at every step,
  so the order shows without the hues too, and the hue stops short of the links' violet. Ink on the
  five pale bands, paper on the two dark ones. In the dark scheme the same hues run from dark,
  `#302F1A`, to light, `#A8CDE8`, with light text on the five dark bands and dark text on the two
  light ones.
  - *A colour of the ramp means its system, and nothing else*: in the landing page's column, in the
    graph of systems, and in the bands and chips of the examples. The system's name stands in every
    band, so the colour is never the only sign. A system between two levels, which only the graph
    shows, has a mixture of their colours; a principle is an outline. Only the wordmark and the favicon use three of the
    colours, as a picture of the whole.
  - *Examples* (`place` in the frontmatter, `src/components/Place.astro`, `Chips.astro`): a page has
    under its summary a band for each system it is about, the strongest on top. A band is filled for
    what the page's system or model has and open for what it lacks; a disc marks an equivalence.
    The index shows the same systems as chips beside the titles. Pages without a system have no
    band.
- **Contrast** (WCAG AA, 4.5:1 for text): ink on paper 15.0 (dark 14.7), muted 6.1 (8.1), links
  7.2 (8.2); the weakest text on a band is ink on ATR₀, 4.87 (dark: light text on ATR₀, 5.19);
  code colours on the code background at least 5.3; borders that must be seen 3.2 (3.8). Links
  inside a band are underlined in the band's text colour, since violet fails on the darker bands.
- **Type.** STIX Two Text for prose, STIX Two Math for formulas and for symbols STIX Two Text
  lacks, JuliaMono for code; all self-hosted, subset `woff2`.
  - *Scale*: a body of 19px (18px on a phone), line-height 1.55, and steps of 1.2 from it
    (`--step-*` in `site.css`): small text 15.8px (side columns, captions, tables, footer), lede
    and summary 20.8px (a half step), h3 22.8px, h2 27.4px, a page's title 32.8–39.4px. Weights
    400 and 600 only.
  - *x-heights*: STIX Two Text and STIX Two Math both 0.473 em, JuliaMono 0.55 em. Formulas are
    set at 1em, inline code at 0.86em (the same x-height); blocks of code at 0.82rem, so that
    100 columns fit 52rem. In bold text a formula is drawn with a 0.03em outline, the
    difference in stem between STIX Two Text's 600 and 400 (STIX Two Math has one weight).
  - *Text*: lining figures (proportional in text, tabular in tables and counters), since the
    numbers stand among capitals and formulas; kerning and the standard ligatures in text, no
    ligatures and no synthesized italic in code; `text-wrap: pretty` for prose and `balance`
    for headings; hyphenation in prose (`lang="en"`); hanging punctuation where supported.
  - *Figures*: their text at least 13.5px at their natural size (code 12.5px, whose x-height is
    larger), which a figure is scaled down from by at most 0.85: the container queries switch at
    0.85 of the wider drawing's width or more, and the narrow drawings (320 and 336px) fit the
    288px a figure gets on a 320px screen at 0.857 or more.
  - *Links*: underlined. A browser breaks the underline at a formula, so a link with a formula has
    its line as a background; a linked label with scripts in a figure has a drawn line.
- **Layout.** One left-aligned frame.
  - *Widths*: a page's summary, headings and prose have one measure, about 70 characters
    (`--measure`); code, formulas and figures take up to 52rem, tables and the graph of systems the
    whole column.
  - *Reading pages*: from 64rem the section's pages stand beside the text, numbered in reading
    order, with the sections of the open page under its entry; from 100rem those sections stand in
    the right margin. On smaller screens both lists are folded above the text.
  - *One left edge*: the side column is 18rem from 80rem, on the reading pages, the indexes of the
    guide and the examples, and the landing page, so that their text starts at the same edge.
  - *Tables*: on a phone the cells of a row are stacked. In a table of three or more columns each
    cell names its column, except in the columns "Lean" and "place", which need no name
    (`tableCells` in `src/lib/markdown.ts`).
  - *Phones*: usable from 320px; the header's sections fit on one line, and blocks of code take the
    whole width.
- **Spacing.** One scale, `--space-3xs` to `--space-2xl` (0.25rem to 4rem) in `site.css`, for
  every margin, padding and gap of the layout; prose spaces its own blocks in em. The frame's
  margin (`--gutter`) and the gap between columns grow with the screen.
- **Touch and focus.** The links of the header and footer are 2.75rem tall to the touch, the
  entries of the reading order and of the page's sections at least 24px (WCAG 2.2, 2.5.8). The
  focus ring is 3px of violet.
- **The landing page** is for readers who know the basics of reverse mathematics but not
  necessarily Lean. Its tone is that of a paper's abstract: it explains the Lean notation, not the
  systems or what a reversal is.
  - *Content*: a page title like every other, two sentences, then a list of theorems beside a column
    of the systems. The column colours the systems that prove the theorem picked, from Z₂ down to the
    weakest; a disc there marks an equivalence, a ring a theorem that is only proved there. A panel
    gives the statement, its strength and the Lean name. Which step of the column is strict, and by
    which countermodel, is left to the graph in the guide. Below 64rem the panel stands above the
    column, so that a click in the list and its answer are seen together.
  - *Mechanism*: the theorems are radio buttons, so the column works with the keyboard and without
    scripts (`:has()` in `site.css` reads which one is checked). A theorem's level is
    where `src/data/strata.ts` lists it.
- **Motion.** Only the column moves: it fills once when the page opens, in under a second, and again
  when the reader picks a theorem. It is CSS, and with `prefers-reduced-motion` nothing moves. The
  other pages and the API docs have no motion.

## Versions

Taken 2026-12-09: the latest release of each package before 2027 (under the waiver, §5.7), read
against its current documentation.

| package | version | notes |
|---|---|---|
| astro | 7.4.14 | content layer: `src/content.config.ts`, `glob` loader with `deferRender`; `z` from `astro/zod` (Zod 4.6) |
| vite | 8.4.2 | Astro's |
| @tailwindcss/vite, tailwindcss | 4.3.5 | CSS-first: `@import "tailwindcss"` and `@theme` in `site.css`, no config file |
| shiki | 4.6.1 | used only to tokenize |
| temml | 0.14.1 | MathML (§5.5) |
| unified, remark-parse, remark-gfm, remark-math, remark-rehype, rehype-stringify | 11.0.5, 11.0.0, 4.0.1, 6.0.0, 11.1.2, 10.0.1 | |
| typescript | 6.0.3 | not 7.0.2: `@astrojs/check` 0.9.12 requires `^5 \|\| ^6` (spec §3.7) |
| @astrojs/check | 0.9.12 | |
| vitest | 5.1.2 | |
| @types/node, @types/hast | 24.19.4, 3.0.5 | Node 24 |
| Node.js, npm | 24.22.3, 11.19.1 | nixpkgs' `nodejs_24` |
| Biome | 2.6.8 | nixpkgs' (npm has 2.6.10), not an npm package |

`npm audit` (2026-12-09): three low-severity advisories, all for KaTeX
(GHSA-238p-pmpm-9mq7), which remark-math's parser depends on. The site never runs KaTeX:
remark-math only parses, and Temml renders.

## 5. Departures from the stack specification

### 5.1 Hosting: GitHub Pages, built by GitHub Actions

Spec §1.5, §3.10 (Cloudflare, no CI). The library's API docs were already on GitHub Pages, built
by GitHub Actions, because the docs need the Lean toolchain, Mathlib's cache and about 16 GB of
memory with swap. The site joins them: `.github/workflows/site.yml` builds the docs, then the
site in the flake's `website` shell with `BASE_PATH=/revmat/` and `REQUIRE_LEAN_DOCS=1`, checks
its CSP, puts the docs at `docs/` with the site's stylesheet (§How it works), and deploys with `actions/upload-pages-artifact` and
`actions/deploy-pages`. The Pages source must be "GitHub Actions".

### 5.2 The CSP in a `<meta>` on each page

Spec §1.4, §4.1 (an HTTP header). GitHub Pages sends no headers of the site's choosing, so the
policy goes into each page, generated at build time with that page's hashes (§How it works).
A `<meta>` policy cannot carry `frame-ancestors` (nor `report-uri` or `sandbox`), so the site can
be framed; nothing on it needs protecting from that. `public/_headers` is still written, with
`frame-ancestors 'none'` and the other headers of spec §4.6, for a host that reads it.

### 5.3 No islands, no scripts

Spec §3.4. Nothing on the site is interactive beyond links and a `<details>`; the reading-order
list is in the page twice, beside the text and folded above it, and CSS shows one. No Solid, no
script, so the CSP allows no inline code.

### 5.4 The API docs are built by Lake, not Nix

Spec §1.1. doc-gen4 runs through `lake build ReverseMath:docs` (the dev shell's `docs`, and CI).
The site reads them at build time from `.cache/lean-docs`; Nix builds the site without them
(`website-site`), which checks everything but the names.

### 5.5 Maths as MathML, by Temml

Spec §3.2, §3.3 (KaTeX, HTML and MathML). MathML Core is in every engine, and Temml's output
needs only a maths font, almost no inline styles and a few rules of its stylesheet; the styles it
writes become classes, and `site.css` has the rules for the classes the pages use. KaTeX's HTML output would need its CSS, its fonts and the styles-to-classes plugin.

### 5.6 Markdown by the site's own pipeline

Spec §3.2. Astro's Markdown rendering is off (`deferRender`, `syntaxHighlight: false`): the
pages need steps Astro's has no place for (quoted declarations, links into the API docs, figures,
citations). Shiki only tokenizes, so its output has no `style` attributes to move.

### 5.7 The release-age gate, waived until 2027-01-15 (2026-12-09)

A temporary departure from spec §3.8 (`min-release-age=14`), by the author's decision, as in
website-labs. It ends on 2027-01-15; it is not a standing rule.

- **The waiver:** until 2027-01-15, any npm version released before 1 January 2027 may be taken
  at once, whatever its age. A version released in 2027 stays behind the 14 days.
- **How:** `.npmrc` keeps `min-release-age=14` and adds `before=2027-01-01T00:00:00Z`, with a
  comment; when both are set in the same file, `before` wins. From 2027-01-15 the `website` shell
  warns on entry while that line is still there (`modules/website/shell.nix`,
  `age-gate-waiver`).
- **What stays:** exact pins, `ignore-scripts`, `allow-git=none`, the lock file changed only
  through npm, and every pin held for another reason than age (TypeScript 6, §Versions). Majors
  are taken only after their changelogs and upgrade guides are read.
- **Why the date:** 2027-01-15 is the first day the 14 days let in a 2027 release, so the
  regular gate takes over without a gap and without re-gating anything from 2026.
- **Ending it:** on or after 2027-01-15, delete the `before=` line and its comment from
  `.npmrc`, the shell's warning, and this section, committed as restoring the regular gate.

### 5.8 No Playwright

Spec §3.7. With no script on the site, there is no behaviour for a browser test to check beyond
what the unit tests, the build and the CSP check cover. The layout was checked by hand in
Chromium at 1700, 1440, 1024, 768, 390 and 320 pixels, light and dark, with no page scrolling
sideways at any width from 320 to 1700.

### 5.9 Biome from nixpkgs, lint only

Spec §3.7. Biome comes from nixpkgs, not npm, and runs as the `website-lint` check and in the
shell's `lint`; it is not part of the repository's treefmt, which formats only Nix and TOML.
