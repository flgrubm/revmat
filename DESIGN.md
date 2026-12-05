# Design decisions

This records the decisions taken while setting up `reverse-math`, with the research behind
them, so that they can be reviewed and revised. Section 8 is the current status; section 9 the
roadmap.

## 1. Goal

A lean Lean 4 library in which a classical reverse mathematician can

- prove that a theorem holds at a given axiom level (`RCA₀`, `WKL₀`, `ACA₀`, `ATR₀`,
  `Π¹₁-CA₀`, …), writing the proof the way it is written on paper ("work in `RCA₀`; by `Δ⁰₁`
  comprehension let `X = {n | …}`"), and
- prove non-implications by exhibiting countermodels, typically ω-models such as `REC`,

with the formula-class bookkeeping (is this formula `Σ⁰₁`?) automated as far as possible.

## 2. Prior art (December 2026)

| project | approach | relation to us |
|---|---|---|
| [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) | deep embedding of logic in Lean 4; mature first-order arithmetic (`𝗜𝚺₁` inside arbitrary models, pairing, sequences, exponentiation, a `definability` tactic, representability of computable functions, completeness); a young (Feb–Nov 2026, ~1.9k lines) monadic second-order layer: syntax, substitution, Henkin-style Tarski semantics, a one-sided LK with restricted comprehension, `𝗭₂`, `𝗔𝗖𝗔₀` as definitions | we build on it (§4) |
| [cameronfreer/reverse-mathlib](https://github.com/cameronfreer/reverse-mathlib) | "proof-carrying atlas": shallow statements about ω-models (`Ω : Set (Set ℕ)`, Turing ideals), no formal language; dependency mining of Mathlib proofs; ~28k lines, frozen since Sep 2026 | complementary: ω-models only, cannot express induction strength or nonstandard models |
| [cameronfreer/reverse-mathlib-foundation](https://github.com/cameronfreer/reverse-mathlib-foundation) | external bridge from the above to Foundation's semantics: `REC ⊭ WKL` as a statement about a formal `RCA₀`, plus non-derivability in a Henkin-safe calculus | its README names the lesson we adopt: keep the formal language and the shallow statements in **one** project with **one** coding, or every statement needs an expensive adapter |
| [cameronfreer/computable-analysis](https://github.com/cameronfreer/computable-analysis) | represented spaces, Weihrauch reducibility | possible source for a Weihrauch layer |
| [alok/sanders-computable-nsa](https://github.com/alok/sanders-computable-nsa) | higher-order RM (Gödel's T, Dialectica) | different regime (`RCA₀^ω`) |
| Coq: [library of undecidable problems](https://github.com/uds-psl/coq-library-undecidability), Forster–Kirst–Smolka synthetic computability | synthetic (constructive) reverse mathematics via axioms such as CT | different regime (CRM) |

No existing Lean library lets one reason inside *arbitrary* (possibly nonstandard) models of a
subsystem with the side conditions automated. That gap is this library's reason to exist.

## 3. Strategy: semantic core over a deep language

Strategies considered:

1. **Deep embedding, syntactic proofs.** `T ⊢ φ` as derivations in a calculus. Faithful, but
   proofs inside the calculus are unusable for mathematics without a large tactic layer.
2. **Shallow axioms-as-hypotheses with no formal language** (reverse-mathlib). Ergonomic, but
   "Σ⁰₁ comprehension" cannot even be stated without formulas, and only ω-models are reachable.
3. **Semantic consequence over Henkin models of a deep language** (chosen). `T ⊨ φ` means:
   every model `(M, 𝓢)` of `T` satisfies `φ`. For `φ` an `L₂` sentence, Gödel's completeness
   theorem for (two-sorted) first-order logic makes this provability (not formalized; nothing
   stops a user from stating a `φ` without `L₂` meaning, such as Lean's `Set.Finite`). Positive results are ordinary Lean proofs about an
   arbitrary model; countermodels are explicit structures. Formula classes are real syntax
   (Foundation's `SecondOrder.Semiformula`), but users rarely touch it: a semantic
   definability predicate with closure lemmas and a tactic does the bookkeeping.

The pieces:

- `Model`: a bundled Henkin structure, numbers `𝔐.N` with `0 1 + · <` and sets
  `𝔐.sets : Set (Set 𝔐.N)`. Sets are Lean sets, so membership and extensionality are free.
- `Model.Definable c P`: `P : (Fin k → 𝔐) → Prop` is defined by a formula of class `c` with
  parameters from `𝔐`. Parameters are the *free variables* of the formula (free set variables
  of type `𝔐.sets`, free number variables of type `𝔐.N`), so closure under connectives and
  quantifiers needs no variable shifting.
- Schemes and theories as typeclasses on models: `RCA₀ 𝔐` bundles the basic axioms,
  `Σ⁰₁` induction and `Δ⁰₁` comprehension, each stated with `Definable`; `ACA₀`, `Pi11CA₀`, `Z₂`
  extend it; `WKL₀` is defined with its coding of trees.
- `T ⊨ₛ P` (`Entails`): `P` holds in every model of `T`. Separations are `¬(RCA₀ ⊨ₛ ACA)`.
- `rm_definability`: an Aesop rule set over the closure lemmas; the toolkit theorems take their
  definability hypotheses as `autoParam`s, so `RCA₀.setOf_mem : {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets`
  needs no visible side-condition proof.
- The first-order bridge: Foundation's first-order formulas embed into `L₂` preserving truth
  and level, so (a) anything Foundation's `definability` tactic proves definable (pairing,
  sequences, exponentiation, …) is definable in our sense, and (b) the first-order part of
  every model of `RCA₀` is a model of `𝗜𝚺₁`, giving all of Foundation's `𝗜𝚺₁` library inside
  `𝔐.N` for free (coding of finite sequences in particular).
- ω-models: `Model.omega 𝓢`; full induction holds automatically, so `RCA₀`/`ACA₀` reduce to
  closure properties of `𝓢`; `REC` is a model of `RCA₀` but not `ACA₀`.

What this does *not* give yet: a formal link between `⊨ₛ` and Foundation's derivability
`⊢` for second-order theories. Foundation has no soundness or completeness theorem for its
second-order calculus (§9).

## 4. Build on Foundation, or develop inside it?

**Decision: a separate library depending on Foundation (pinned commit), organised so that its
logic-level pieces can be upstreamed piecemeal; open a discussion with the Foundation
maintainers before upstreaming anything.**

For depending on Foundation:
- Its second-order syntax and semantics are exactly the deep language we need, and reusing
  them means statements written here can be read by Foundation's tools.
- Its first-order arithmetic is the hard part of any reverse-mathematics library (coding of
  sequences and finite sets inside nonstandard models, `BΣ₁`, least number principles,
  representability of computable functions). With the first-order bridge it is reused, not
  reimplemented.
- It publishes a build cache (`cache.formalizedformallogic.org`), so depending on it costs a
  download, not hours of compilation.

Against doing *everything* inside Foundation now:
- Its second-order layer is under three months old and moving (namespace rename `LO → FFL`,
  first-order redesign, open PRs reshaping the bounded hierarchy). A reverse-mathematics
  layer needs to iterate on its own API quickly.
- Different product: Foundation is a library *about* logics; the mathematics developed
  *inside* subsystems (codings of reals and countable structures, the catalogue of principles,
  Ramsey-type theorems, ω-model constructions, Weihrauch reductions) is a library of its own
  with a different audience and pace.
- Foundation's process (squash-merged PRs, `--wfail`, strict style, AI-disclosure template) is
  good for a stable core and slow for exploratory design.

Why not a fork of Foundation with the library inside it? So far every piece is additive: no
Foundation file had to change, and the proof agents found nothing missing upstream. A fork
would carry all of Foundation (318 files, ~79k lines, of which second-order logic is ~1.9k)
and make this project responsible for merging a fast-moving repository. Anyone using the
library would have to use the fork in place of Foundation rather than next to it, and its
layout would bet on Foundation accepting reverse mathematics before anyone has asked them.
What a fork is good for is a *change to Foundation itself*: when one is needed (the first
likely one is soundness of second-order LK, roadmap item 2), it goes on a branch of a fork,
`lakefile.toml` points at that branch until the pull request is merged, and then moves back to
upstream. If the maintainers want reverse mathematics in Foundation, the modules move there
and this repository becomes the fork.

What should go upstream once stable (each is generic second-order logic, not reverse
mathematics): the formula classes of `ReverseMath/Syntax/Hierarchy.lean`; the semantics of
substitution for second-order formulas and the first-order/second-order truth agreement
(`ReverseMath/Model/FirstOrder.lean`); soundness of second-order LK for Henkin structures
closed under the comprehension class; the theories `RCA₀`, `WKL₀`, `ATR₀`, `Π¹₁-CA₀` next to
their `𝗔𝗖𝗔₀`. Their issue #483 ("Add Z₂ and ACA₀", closed March 2026) shows interest; no plan
for reverse mathematics is stated, so this needs a conversation first (not opened: that is
the owner's call).

## 5. Specific decisions

| decision | rationale |
|---|---|
| Bundled `Model` with `sets : Set (Set N)` | Typeclass instances (`𝔐.N ⊧* 𝗣𝗔⁻`, `⊧* 𝗜𝚺₁`) can be derived from `[RCA₀ 𝔐]` because `𝔐` occurs in the goal; ω-models on the same `ℕ` are different values, not clashing instances. Matches Foundation's `Tarski.Struc` (`𝔐.toStruc`). |
| Parameters as free variables | Connectives and quantifiers need no de Bruijn shifting; only scheme instances and substitution touch `Rew`. |
| Generalized arithmetical hierarchy (bounded quantifiers anywhere, as Foundation and Hájek–Pudlák) | `rm_definability` handles `∀ x < t` at every level syntactically; at level 1, `RCA₀` has the same models as with Simpson's strict classes, because strict `RCA₀ ⊢ BΣ⁰₁` (argument in `Syntax/Hierarchy.lean`, proof on the roadmap). At level ≥ 2 the generalized classes are larger over `RCA₀` (they need `BΣ⁰ₛ`); no definition uses them below `ACA₀`. |
| Strict analytical hierarchy, cumulative | standard; closure lemmas for `Σ¹ₙ` are roadmap. |
| Basic axioms = Foundation's `𝗣𝗔⁻` | equivalent to Simpson's basic axioms over `Σ⁰₁` induction; brings Foundation's algebra. |
| `ACA₀ extends RCA₀`, etc. | same models as Simpson's (set induction + stronger comprehension), simpler hierarchy of instances. |
| `Δ⁰ₛ` definability = `Σ⁰ₛ`- and `Π⁰ₛ`-definable | semantic, as in the comprehension scheme. |
| `sets` may be empty | standard two-sorted semantics has nonempty sorts; harmless for every theory containing `Δ⁰₁` comprehension (`∅` is then a set), documented on `Model`. |
| `Entails` over `Model.{0}` | countable models suffice (downward Löwenheim–Skolem); avoids universe parameters in every separation. |
| Definability side conditions as trailing `autoParam`s | positional arguments still work (`RCA₀.induction h0 hs x`), the side condition disappears. |
| Quantifier closure lemmas in curried form `P' x v` with premise `fun w ↦ P' (w 0) fun i ↦ w i.succ` | the obvious form `P' (x :> v)` defeats higher-order unification, so Aesop could not apply it. |
| Offsets as side conditions (`0 < s`, `s - 1`) in Aesop-facing lemmas | Aesop's index does not match the literal `1` against `s + 1`. |
| Class notations `𝚺⁰ s` built from Foundation's `𝚺`/`𝚷` symbols | Foundation's simp set rewrites `Polarity.pi` to `𝚷`; Aesop normalises goals with simp, after which lemmas stated with `Polarity.pi` no longer match. |
| Trees and paths coded with Foundation's `Seq`/`lh`/`znth` | one coding shared by the deep and the semantic layer (the reverse-mathlib-foundation lesson); available in every model of `RCA₀` via the `𝗜𝚺₁` instance. |

## 6. Tooling

- Flake: the author's `templates#lean-mathlib` (dendritic flake-parts, devshell, treefmt,
  `check`/`up` commands), renamed with its `rename-project` command. Not `templates#lean`:
  Foundation requires Mathlib, whose oleans only come from `lake exe cache get`.
- Toolchain and Mathlib follow Foundation's pin (Lean and Mathlib `v4.36.0`); Foundation is
  pinned to a commit in `lakefile.toml` (it has no release tags). Moving it:
  edit `rev`, `lake update Foundation`, `cache`.
- `cache` fetches Mathlib's oleans and Foundation's artifacts (`lake-cache.toml` names
  Foundation's read-only cache service).
- Lean options: Mathlib's standard linter set (as `lake new … math`), `autoImplicit` off, the
  copyright-header linter off (as in Foundation).

## 7. How the work was organised (agents, models, effort)

Guidance followed:
- Anthropic, [Choosing a Claude model and effort level in Claude Code](https://www.claude.com/blog/claude-model-and-effort-level-in-claude-code)
  (July 2026): smaller models for routine, precisely specified work, larger ones for complex or
  ambiguous work; default effort for most tasks; if a model "clearly tried, and still got it
  wrong", move up a model rather than up in effort.
- Anthropic, [Claude Fable 5.2](https://anthropic.com/claude/fable): the most capable model,
  recommended for long, open-ended technical work including formalizing mathematical proofs,
  and as a lead agent; most expensive per token; Opus 5.5 recommended for everyday coding.
- Foundation's own agent setup (`AGENTS.md`, `.claude/agents/`): a planning agent decides the
  mathematical strategy; Sonnet proof-writer and refactorer agents turn decided plan steps into
  compiling Lean.

Applied (the lead session ran on Opus 5.5):
- Research: three Sonnet agents in parallel (Foundation's API, prior art, Mathlib
  computability); page fetching on Haiku.
- Design and the statement-level skeleton: the lead, by hand, including testing the tactic
  design before any proof was written.
- Proofs: one agent per file on disjoint files, Sonnet for routine files (syntax lemmas,
  `Realize` simp lemmas, the `RCA₀` toolkit, ω-model basics) and Opus for the hard ones
  (definability closure with substitution, the first-order bridge, `REC ⊨ RCA₀`, `WKL`), all at
  default effort; Fable held back for files where Opus failed (staged escalation), then an
  independent review agent that is shown the code, not the lead's conclusions.

Outcome: all eight proof agents finished their files without a `sorry`, so Fable was not
needed. The Opus agents also finished the stretch goal `ACA₀ ⊢ WKL`. The skeleton's statements
survived unchanged, except `wkl₀_iff`: it became a dependent conjunction, because `WKL` needs
the `𝗜𝚺₁` instance that `RCA₀` provides. A Sonnet agent wrote the tutorial in parallel and
reported friction, which led to two fixes: ω-models made reducible, and Foundation's `𝗜𝚺₁`
coding library imported together with the bridge. The run took eight agents and ~1.07M
subagent tokens, in about 13 minutes of wall-clock time.

The independent review (Opus, read-only, given the code and Simpson as the standard, not the
lead's conclusions) found no definition that means something unintended. It did find:
- unproved bridging claims: the strict and generalized hierarchies, and the codings;
- the level ≥ 2 divergence of the hierarchies, which had been documented as harmless
  everywhere;
- docstrings reading `⊨ₛ` as provability without the proviso that `P` must have an `L₂`
  meaning;
- the empty second-order sort;
- a tutorial example that used Lean's `Set.Finite`.

All of these are now documented or fixed.

## 8. Status

See the "Status" section of `README.md`, updated with each milestone.

## 9. Roadmap

1. **Faithfulness bridge**: deep theories `𝗥𝗖𝗔₀`, `𝗪𝗞𝗟₀`, … as sets of `L₂` sentences and
   `RCA₀ 𝔐 ↔ 𝔐.toStruc ⊧* 𝗥𝗖𝗔₀`.
2. **Soundness** of Foundation's second-order LK (with restricted comprehension) for Henkin
   structures, turning countermodels into non-derivability; then **completeness** (via
   Foundation's first-order completeness for a one-sorted translation), turning `⊨ₛ` into `⊢`.
3. Strict versus generalized hierarchy: `Σ⁰₁` bounding is proved (`RCA₀.bounding`). Still to
   do: the equivalence of the two definitions of the theories, i.e. every generalized `Σ⁰₁`
   formula is equivalent in `RCA₀` to a strict one.
4. Codings: finite sets (bounded `Σ⁰₁` comprehension via Foundation's HFS), integers,
   rationals, reals, countable structures; primitive recursion in `RCA₀`; equivalence of the
   tree and path coding with Simpson's (`IsPath T X ↔ ∀ n, X ↾ n ∈ T`).
5. The Big Five completed: `ATR₀` (countable well-orderings, arithmetical hierarchies),
   analytical closure lemmas for `Π¹₁-CA₀`; classic equivalences (`ACA ↔` ranges of injections,
   `WKL ↔ Σ⁰₁` separation, `WKL ↔` Heine–Borel).
6. ω-model toolkit: Turing ideals (Mathlib's `Nat.RecursiveIn`) are exactly the ω-models of
   `RCA₀`; `ARITH` as the least ω-model of `ACA₀`; the Kleene tree (`REC ⊭ WKL`).
7. Problems and reductions (computable, Weihrauch) for the Ramsey-type catalogue
   (`RT²₂`, `SRT²₂`, `COH`, `ADS`, `CAC`, …).
8. Lean's module system (`module`, `public import`), as Foundation and Mathlib use it, for
   faster rebuilds and an explicit public API (Lake currently warns that Mathlib is designed
   for it).
9. Analytical definability automation and a `#rm_level`-style command reporting the classes
   a proof used.
