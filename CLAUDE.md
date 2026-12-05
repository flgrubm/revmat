# Writing style

Applies to all text in this repository: docstrings, module docs, comments, README, DESIGN,
the tutorial, and commit messages.

Readers include reverse mathematicians who may not know Lean and Lean users who may not know
reverse mathematics. The repository and its docs should show the reverse mathematics community
that formalizing reverse mathematics on a computer is feasible.

- **Plain language.** Use the standard names from the literature (Simpson, *Subsystems of
  Second Order Arithmetic*). Say what a Lean name means the first time it appears.
- **Concise.** Cut words that carry no information.
- **Structured.** Lead with the result or purpose, then the details. Use headings, lists and
  tables where they make a text easier to scan.
- **Self-contained.** Each docstring, module doc and document makes sense on its own. No
  references to conversations, sessions, earlier versions or "as discussed".
- **No narration.** State facts ("Proves X.", "X holds when …"), not process ("We now prove",
  "Here we", "Let us", "Note that we tried").

# Docstrings

- Every public declaration (`def`, `abbrev`, `structure`, `class`, `instance`, `theorem`,
  `lemma`) has a `/-- … -/` docstring. `lake lint` checks definitions; `lake test` checks
  theorems and lemmas (`#lint only docBlameThm` in `ReverseMathTest.lean`).
- Every file starts with a `/-! … -/` module docstring: what the file contains, its main
  results, and the literature reference where there is one.
- A theorem that formalizes a textbook result names it, e.g. "Simpson, Lemma III.1.3".
- The API docs are built with doc-gen4: `docs` in the dev shell builds them locally; CI
  publishes them to GitHub Pages.
