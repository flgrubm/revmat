# Writing the website's pages

The guide and the examples are Markdown files, turned into pages when the site is built. This
file says where they live and what their Markdown may contain beyond plain CommonMark.

## Where pages live

| page | file | address |
|---|---|---|
| a page of the guide | `website/src/content/guide/<slug>.md` | `/guide/<slug>/` |
| an example | `website/src/content/examples/<slug>.md` | `/examples/<slug>/` |

Each file starts with frontmatter:

```yaml
---
title: König's lemma is arithmetical comprehension
summary: One sentence that says what the page shows; it appears in lists of pages.
order: 2
group: Equivalences
---
```

`order` sets the place in the guide's or the examples' reading order. `group`, which a page may leave
out, is the heading the page stands under in the section's index; the pages of a group follow each
other in the reading order. An example also says which systems it is about (below).
The page's title is the only first-level heading; the text uses `##` and `###`.

### The systems of an example

`place` in the frontmatter of an example lists the systems it is about, the strongest first. Each
becomes a band under the summary, in the system's colour, and a chip in the index:

```yaml
place:
  - system: ACA₀
    says: fails in the model
    open: true
  - system: WKL₀
    says: holds in the model
```

- `system` is a name of `src/data/strata.ts`, from `RCA₀*` to `Z₂`; the build fails on another.
  An axiom that is none of them is written `axiom: '$\mathsf{B}\Sigma^0_2$'`, and is open.
- `says` is a few words on the system's part in the page; it may hold formulas.
- `equivalent: true` marks an equivalence with the page's theorem, shown as a disc.
- `open: true` marks what the page's system or model lacks, shown as an outline without a colour.

## Mathematics

TeX between `$…$` in a line and `$$…$$` on lines of its own, set as MathML when the site is
built. The names of systems and formula classes in running text are TeX: `$\mathsf{RCA}_0$`,
`$\Sigma^0_1$`, `$\Pi^1_1\text{-}\mathsf{CA}_0$`. Lean names stay code: `` `RCA₀` ``.

## Lean code

- **Code of the library** is quoted, never copied, so that it cannot fall behind the source:

  ````
  ```lean decl=ReverseMath.RCA₀.kl_iff_aca
  ```
  ````

  inserts the declaration's source as it is in the repository, with links to its entry in the
  API documentation and to its lines on GitHub. `decl=NAME statement` shows only the statement,
  up to its `:=`, and `decl=NAME signature` the statement without its docstring. The name is the full name; the build fails on a name the library does not
  declare.
- **Other code** (a `variable` line, an `example` to illustrate) is an ordinary ` ```lean `
  block. Take it from `ReverseMathTest.lean` or the tutorial (`ReverseMath.Examples.Tutorial`)
  where it is checked, and keep it short.

## Links into the API documentation

- `[text](lean:ReverseMath.RCA₀.kl_iff_aca)` links to a declaration's entry,
  `[text](lean:ReverseMath.Principles.KL)` to a module's page. A name that is both a module and
  a declaration (`ReverseMath.Model.Definable`) means the declaration; write
  `lean:module:ReverseMath.Model.Definable` for the module. The build fails on a name the
  library does not declare.
- Inline code that is exactly a declaration's name, in full or without the leading
  `ReverseMath.`, links there by itself: `` `RCA₀.kl_iff_aca` ``, `` `Model.Definable` ``.
- Names of Foundation and Mathlib link to their own documentation the same way:
  `[text](lean:FFL.FirstOrder.Arithmetic.Seq)`.

## Other links and citations

- Between pages: `[the systems](/guide/systems/)`, from the site's root; the build adds the
  path the site is served under.
- Citations use the keys of `docs/references.bib` in brackets, as the docstrings do:
  `[Simpson2009], Theorem III.7.2`. They link to the references page. Cite a theorem number only
  when it is certain; otherwise the section.

## Figures

A figure of the site is a fenced block with its name:

````
```figure systems
```
````

| name | shows |
|---|---|
| `systems` | a graph of the subsystems and of the principles about pairs: which proves which, which step is strict, and by which countermodel |
| `layers` | the layers of the library's modules and which may import which |
| `pipeline` | what a user types, what the elaborator makes of it, and what the kernel checks |
| `bridge` | what the library takes from Foundation, and the first-order bridge between them |

A figure that is missing from the table is requested from the site's maintainers, not drawn in
the page.
