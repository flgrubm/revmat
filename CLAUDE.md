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
- Module docstrings follow Mathlib's outline: title and summary, `## Main definitions`,
  `## Main results`, `## Implementation notes`, `## See also`, `## References` (omit empty ones).
- Cite with the keys of `docs/references.bib`: "[Simpson2009], Lemma III.1.3". doc-gen4 links
  them to the References page. Cite a theorem number only when it is certain; otherwise the
  section.
- doc-gen4 links a code span only if it is a full name, a module name, or a name from the same
  module. Link other names explicitly: [`RCA₀`](##ReverseMath.RCA₀); modules likewise. Do not
  write file paths (`Model/Uniform.lean`) in docstrings; link the module.
- The API docs are built with doc-gen4: `docs` in the dev shell builds them locally; CI
  publishes them to GitHub Pages.

# Code

The definitions and the statements of the main results are what a reader must trust; the proofs
are checked by Lean. Design the definitions and statements by hand, keep them readable on their
own, and change them only deliberately.

## Architecture

- **Layers.** A module imports only modules of its own or a lower layer:
  `Syntax` → `Model` (with the tactic in `Meta`) → `Theories` → `RCA0` → `Numbers`, `Metric`,
  `Algebra`, `Principles` → `OmegaModel`, `NonstandardModel` → `Deduction`. `Theories.Zoo`, which
  collects all implications and separations, and `Examples` sit on top. `lake test` checks this; a new
  top-level folder needs a layer in `layerOf` (`ReverseMathTest.lean`).
- **One theme per file.** A file states its main results and holds the lemmas they need. A
  general lemma goes to the lowest file where it makes sense, not into the results file that
  first needed it. Split files beyond about 800 lines along mathematical themes.
- **No duplicates.** Before adding a lemma, search this repository, Foundation and Mathlib.
  Generalize an existing lemma rather than proving a variant beside it.
- **Visibility.** Files open `@[expose] public section` when they contain definitions that
  other files unfold, `public section` otherwise. Helpers used in one file only are `private`.
  Every other declaration is API: it has a docstring, and the module docstring lists it if it
  is a main result. Delete a declaration nobody uses unless it is listed as API.

## Proofs

- A proof longer than about 15 lines has its idea in the docstring or a leading comment, in the
  words of the paper proof.
- A proof longer than about 40 lines is split into named lemmas, one per step of the paper
  proof.
- Intermediate facts are `have name : statement := …` with the statement written out. Chains of
  equalities and inequalities use `calc`.
- Automation (`simp`, `omega`, `grind`, `positivity`, `rm_definability`) discharges routine side
  conditions; the key step of an argument stays visible in the proof text.
- A `simp` that does not close the goal is `simp only [...]`; a closing `simp` stays unsqueezed.
- No `sorry`, `native_decide`, leftover `exact?`/`simp?`/`aesop?`, or `set_option maxHeartbeats`.

## Names

- Mathlib conventions: `snake_case` theorems named after their conclusion, `_of_` before
  hypotheses, `UpperCamelCase` types, structures and `Prop`-valued definitions; no primes to
  dodge a clash (use `protected` or a namespace).
- A theorem that holds over a system lives in the system's namespace: `RCA₀.kl_iff_aca` (an
  equivalence over `RCA₀`), `ACA₀.wkl` (`ACA₀` proves `WKL`). The form with `⊨ₛ` is
  `<system>_entails_<principle>`; a separation is `not_<system>_entails_<principle>`.

## Checks

`lake build` (no warnings), `lake test` and `lake lint` pass. Each main result has an example in
`ReverseMathTest.lean`, and its axioms are checked there (`propext`, `Classical.choice` and
`Quot.sound` only).

# Sessions and models

- Every `Agent` call names `model` and `effort`; an unnamed one runs on Sonnet 5.5.
- Coding and long sessions: Opus 5.5 at `high`. The hardest reasoning in a small context (a
  design decision about the definitions, a delicate proof idea): Fable 5.2 at `high`. Reading
  and searching: Sonnet 5.5 at `medium`, `high` for research a decision rests on. Never `max`.
- The panel's two roles (below) are both Opus 5.5 at `high`; only the hardest reasoning inside
  the researcher's role goes to Fable 5.2 at `high`.

# The panel: how every change is made

Every change passes through two roles, a researcher and a communicator, before it is
committed. Each role is a session or an `Agent` with the brief below; a session that already
holds one role does that part itself and gives the other to a fresh agent.

- **Researcher**: Opus 5.5 at `high`, briefed as "a critical, diligent and inventive researcher
  in mathematical logic, reverse mathematics and interactive theorem proving". Owns what a
  change says: the mathematics, the Lean code and proofs, and the correctness of every claim
  about them.
- **Communicator**: Opus 5.5 at `high`, briefed as "a great educator in mathematics and
  theoretical computer science". Owns how the change reads: makes what people read easy to
  understand and well structured, following "Writing style" and "Docstrings" above. Before
  writing or revising text that explains something (module docs, docstrings that explain,
  README, DESIGN, the tutorial, the website's pages), it loads the `eliah` skill; a communicator
  agent's brief says so. Text that explains nothing (a typesetting fix, a commit message, a
  reference table) does not need it. Where `eliah` and this file differ, this file wins.

A change to content (the mathematics, the Lean code, a proof):

1. The researcher makes it.
2. If it changes no explanatory text, it is done.
3. Otherwise the communicator revises that text.
4. The researcher comments on the communicator's changes; a short "looks good to me" is enough.
5. Valid criticism goes back to the communicator.
6. The change is committed.

A change only to presentation:

1. The communicator makes it.
2. The researcher comments briefly.
3. Valid criticism goes back to the communicator.
4. The change is committed.

The researcher's comment step is never skipped, however short. The session running the panel
judges which criticism is valid; after the communicator's fixes the change is committed,
without another round. Nothing is pushed unless the author asks.

A session runs the panel by hand for everyday changes. For a large, self-contained piece of
writing (website pages, a rewrite of the tutorial), the author may ask for the saved workflow
`panel` (`.claude/workflows/panel.js`), which runs the same steps with each role's model set by
the script, and runs pieces with disjoint paths in parallel. Its header says what to pass. It
commits nothing and stops after the researcher's comment: the session makes the edits a piece
needs outside its paths, judges the criticism, runs it again with the valid criticisms for the
communicator to fix, and commits.
