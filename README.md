# reverse-math

A Lean 4 library for reverse mathematics in second-order arithmetic, following Simpson,
*Subsystems of Second Order Arithmetic* (2009), on top of
[Foundation](https://github.com/FormalizedFormalLogic/Foundation). It proves theorems over
subsystems such as `RCA₀`, `WKL₀`, `ACA₀`, `ATR₀` and `Π¹₁-CA₀`, proves reversals, and proves
non-implications by countermodels, in the way these arguments are written on paper. Its point is
that formalizing reverse mathematics is feasible: the results below are checked by Lean, with no
`sorry`.

The [website](https://flgrubm.github.io/revmat/) introduces the library, with a guide to how it
is built and worked examples that set paper proofs beside their Lean versions.

## Reverse mathematics in a minute

*For readers who know Lean but not reverse mathematics.* Reverse mathematics asks which axioms a
theorem of ordinary mathematics needs. The axioms are subsystems of second-order arithmetic,
which has variables for numbers and for sets of numbers. A subsystem says which sets exist.
The standard ones form a chain of strictly increasing strength:

| system | sets that exist |
|---|---|
| `RCA₀` | the computable ones (`Δ⁰₁` comprehension), with `Σ⁰₁` induction |
| `WKL₀` | plus a path through every infinite binary tree (weak König's lemma) |
| `ACA₀` | every arithmetically definable set |
| `ATR₀` | plus iterates of arithmetical operators along well-orderings |
| `Π¹₁-CA₀` | every `Π¹₁`-definable set |
| `Z₂` | every definable set (full second-order arithmetic) |

A *reversal* shows that a theorem is not only provable from an axiom but equivalent to it, over
`RCA₀`. Example: König's lemma (every infinite, finitely branching tree has a path) is provable
in `ACA₀`, and conversely `RCA₀` plus König's lemma proves arithmetical comprehension
(Simpson, Theorem III.7.2). A *separation* `T ⊬ P` is shown by a *countermodel*, a model of `T`
in which `P` fails; for example the computable sets satisfy `RCA₀` but not `ACA₀`.

## Lean in a minute

*For readers who know reverse mathematics but not Lean.* `theorem name : statement := proof`
states and proves a result; if the file compiles, the proof is correct, so a reader needs only
the statements. `∀ x, P x` and `∃ x, P x` are the quantifiers, `x ∈ X` is membership, `fun x ↦ t`
is the function `x ↦ t`, and `[RCA₀ 𝔐]` says that `𝔐` is a model of `RCA₀`. A proof in `RCA₀`
is a proof about an arbitrary such `𝔐`, possibly with nonstandard numbers. The
[tutorial](https://flgrubm.github.io/revmat/docs/ReverseMath/Examples/Tutorial.html) explains the
notation and shows proofs next to their paper versions.

## A taste

```lean
import ReverseMath

open ReverseMath FFL FFL.FirstOrder.Arithmetic

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

-- Δ⁰₁ comprehension in an arbitrary model of RCA₀. That the defining formula is Σ⁰₁ and Π⁰₁
-- is found by the tactic `rm_definability`.
example (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

-- The least number principle for sets, from Σ⁰₁ least number.
example (hX : X ∈ 𝔐.sets) (hne : ∃ a, a ∈ X) : ∃ x ∈ X, ∀ y < x, y ∉ X := by
  obtain ⟨a, ha⟩ := hne
  exact RCA₀.least_number (P := (· ∈ X)) ha

-- Primitive recursion: a factorial in every model of RCA₀.
example : ∃ f ∈ 𝔐.funs, f 0 = 1 ∧ ∀ n, f (n + 1) = (n + 1) * f n :=
  RCA₀.primrec 1 (g := fun n y ↦ (n + 1) * y)

-- A reversal (Simpson, Theorem III.7.2): over RCA₀, König's lemma is equivalent to ACA.
example : KL 𝔐 ↔ ACA 𝔐 := RCA₀.kl_iff_aca

-- Separations by countermodels.
example : ¬(RCA₀ ⊨ₛ ACA) := not_rca₀_entails_aca
example : ¬(WKL₀ ⊨ₛ ACA) := not_wkl₀_entails_aca
```

`T ⊨ₛ P` says that every model of `T` satisfies `P`, and `¬(T ⊨ₛ P)` that some model of `T`
fails it. These snippets are compiled in `ReverseMathTest.lean`.

## What is proved

- **`RCA₀`:** the toolkit (comprehension, induction, least number, bounding, primitive
  recursion), `RCA₀*`, the integers, rationals and reals as ordered rings and fields, complete
  separable metric spaces, continuous functions, the intermediate value theorem, the Baire category
  theorem, the uncountability of the reals, paracompactness, Urysohn's lemma and the Tietze
  extension theorem; countable abelian groups, commutative rings, fields and vector spaces, and the
  existence of divisible closures of countable abelian groups (Simpson, Chapters II and III).
- **Reversals over `RCA₀`** (Chapters III–V):
  - Equivalent to `ACA`: `Σ⁰₁` comprehension; the existence of the ranges of injections; the
    existence of the Turing jump of every set; König's lemma; monotone convergence, Cauchy
    completeness, least upper bounds and Bolzano–Weierstrass; sequential compactness of compact
    metric spaces; the existence of bases of countable vector spaces, of maximal ideals in
    countable commutative rings, and of torsion subgroups of countable abelian groups; the
    uniqueness of divisible closures, the existence of divisible closures in which the copy of the
    group is a set, and the statement that countable divisible abelian groups are injective;
    Ramsey's theorem for any standard exponent `n ≥ 3`; the statement that the ordinal power `ω^X`
    is a well-ordering for every well-ordering `X`.
  - Implies `ACA`: the statement that every *weak well-ordering*, that is, every linear ordering in
    which no initial segment embeds in a proper initial segment of itself, is a well-ordering. The
    proof shows that a linear ordering `X` is a well-ordering iff `ω^X` is a weak well-ordering.
  - Equivalent to `ACA₀′` (the first `n` Turing jumps of every set exist, for every number `n` of
    the model): Ramsey's theorem for all exponents of the model, nonstandard ones included.
    Also equivalent: if `X` is a well-ordering, then so is the iterated power `ω_n^X` for every
    number `n` of the model, where `ω_0^X = X` and `ω_{n+1}^X = ω^(ω_n^X)`.
  - Implies `ACA`: *Higman's lemma*, which says that if `Q` is a well quasi-ordering (every infinite
    sequence in `Q` has an element that is `≤` a later one), then so is the ordering of the finite
    sequences in `Q`.
  - Implies `ACA₀′`: the *generalized Higman lemma*, which says that if `Q` is a better
    quasi-ordering (a strengthening of well quasi-orderings due to Nash-Williams), then so is the
    ordering of the finite sequences in `Q`.
  - Equivalent to `ATR` (arithmetical transfinite recursion): the comparability of countable
    well-orderings (of any two, one is isomorphic to an initial segment of the other); `Σ¹₁`
    separation (disjoint `Σ¹₁` predicates of numbers are separated by a set); `Σ¹₁` bounding (every
    `Σ¹₁` class of countable well-orderings has an upper bound); `Σ⁰₁` and `Δ⁰₁` determinacy (in
    every infinite game of two players with a `Σ⁰₁`, or a `Δ⁰₁`, winning condition, one of the
    players has a winning strategy).
  - Equivalent to `Π¹₁` comprehension: for every sequence of trees `T₀, T₁, …`, the set of all `n`
    for which `Tₙ` has a path exists; every tree has a perfect kernel (a largest subtree that
    branches above each of its nodes). Equivalent over `ACA₀`: strong `Σ¹₁` dependent choice (sets
    `Z₀, Z₁, …` are chosen one after the other, and each meets a `Σ¹₁` demand if any set does);
    every set belongs to a coded *β-model*, a family of sets, coded by one set, in which the same
    `Σ¹₁` sentences with parameters in the family are true as in the whole model.
  - Equivalent to `Z₂`: every nonempty class of reals that is bounded above and defined by a formula
    of second-order arithmetic has a least upper bound.
  - Equivalent to `WKL`: `Σ⁰₁` separation; bounded König's lemma; the Heine–Borel theorem, for
    `[0, 1]` or for compact metric spaces; each of the statements that every continuous function
    `[0, 1] → ℝ` is uniformly continuous, is bounded, or has a maximum; the existence of prime
    ideals in countable commutative rings, and of orderings of countable, formally real fields.
- **Between systems:** `Π¹₁-CA₀ ⊢ ATR₀ ⊢ ACA₀⁺ ⊢ ACA₀′ ⊢ ACA₀`, where `ACA₀′` iterates the Turing
  jump up to any number `n` of the model and `ACA₀⁺` along all numbers; `ATR₀ ⊢ Σ¹₁-AC₀` and
  `Σ¹₂-AC₀ ⊢ Π¹₁-CA₀`, where `Σ¹ₖ-AC₀` is `ACA₀` with `Σ¹ₖ` choice (if every number `n` has a set
  `X` with `θ(n, X)`, then one set collects such sets for all `n`); `Π¹ₖ-CA ↔ Σ¹ₖ-CA`.
- **`Σ¹₁` formulas in `ACA₀`** (Chapter V): every `Σ¹₁` formula says that a tree has a path (the
  normal form); a tree has no path iff its Kleene–Brouwer ordering is a well-ordering; "`X` is a
  well-ordering" is not `Σ¹₁`; the existence of pseudohierarchies, which are hierarchies along
  linear orderings that are not well-orderings.
- **Separations:** `RCA₀ ⊬ WKL₀`, `WKL₀ ⊬ ACA₀`, `ACA₀′ ⊬ ACA₀⁺`, `Σ¹₁-AC₀ ⊬ Σ¹₂-AC₀`; `ACA₀⁺`, and
  hence `ACA₀`, proves neither `ATR₀` nor `Σ¹ₖ-AC₀`; `ATR₀ ⊬ Π¹₁-CA₀`; `Π¹₁-CA₀` proves none of
  `Δ¹₂` comprehension, `Σ¹₂-AC₀` and `Z₂`. The countermodels are the computable sets, an ω-model
  omitting the halting set (cone avoidance), the arithmetical sets, the sets computable from some
  iterated `ω`-jump of `∅` (the `ω`-jump of `X` is the sequence of all Turing jumps of `X`), the
  sets computable from some iterated hyperjump of `∅` (the hyperjump is to `Σ¹₁` definitions what
  the Turing jump is to `Σ⁰₁` definitions), and, for `ATR₀ ⊬ Π¹₁-CA₀`, a β-model coded by a set
  computable from an iterated hyperjump. Also the low basis theorem and an ω-model of `WKL₀` of low
  sets; a set is computable iff it lies in every ω-model of `WKL₀`, so `WKL₀` has no minimum
  ω-model.
- **Nonstandard models:** `RCA₀* ⊬ RCA₀`, where `RCA₀*` is `RCA₀` with `Σ⁰₁` induction weakened to
  induction for bounded formulas and the totality of `2ˣ`. `RCA₀*` proves that there are infinitely
  many primes, but over it the statement that every infinite set is the range of a strictly
  increasing function is equivalent to `RCA₀`. Also `RCA₀ ⊬ Con(𝗜𝚺₁)` and `ACA₀ ⊬ Con(𝗣𝗔)`;
  `ACA₀ ⊬ ACA₀′`, hence `ACA₀` does not prove Ramsey's theorem for all exponents of the model or
  the generalized Higman lemma. No ω-model can show any of these.
- **Ramsey-type principles:** `RCA₀ ⊢ RT¹ₖ`, Hirst's theorem `RT¹<∞ ↔ BΣ⁰₂`, `ACA₀ ⊢ RTⁿₖ`
  for every standard exponent `n`, `RTⁿ₂ ↔ ACA` for every standard `n ≥ 3`,
  `RT²₂ → CAC → ADS → COH`, the decomposition `RT²₂ ↔ SRT²₂ + COH` into a stable and a cohesive
  part, the corresponding decompositions of `ADS` and `CAC`, `D²₂ → BΣ⁰₂` and `SRT²₂ ↔ D²₂`, and
  `WKL₀ ⊬ COH`, hence `WKL₀ ⊬ RT²₂`. `SRT²₂` is Ramsey's theorem for *stable* colorings `c` of
  pairs, in which every `x` has a limit color `lim_y c(x, y)`; `D²₂` asks only for an infinite set
  whose elements all have the same limit color.
- **Reals without a rate:** Simpson's reals, used above, are Cauchy sequences of rationals with a
  rate of convergence: the `k`-th rational is within `2⁻ᵏ` of all later ones. Without a rate, every
  Cauchy sequence of rationals is a real. `RCA₀` proves that these reals, too, are an ordered field,
  but theorems about them can have a different strength. Some need weaker axioms than before, others
  need axioms that they did not need before. Over `RCA₀`:

  | theorem | with a rate | without a rate |
  |---|---|---|
  | Cauchy sequences converge; bounded monotone sequences converge; bounded sequences have suprema | each `↔ ACA` | provable |
  | Bolzano–Weierstrass | `↔ ACA` | `↔ COH + BΣ⁰₂` |
  | Heine–Borel; continuous functions on `[0, 1]` are uniformly continuous; are bounded; have a maximum and a minimum | each `↔ WKL` | each `↔ COH + BΣ⁰₂` |
  | the intermediate value theorem | provable | `↔ BΣ⁰₂` |

  `WKL₀` does not prove `COH`, so the theorems of the third row do not become weaker. Also over
  `RCA₀`, every real without a rate is equal to one with a rate iff `ACA` holds, and finite sets of
  reals without a rate are bounded iff `BΣ⁰₂` holds.
- **Deduction:** the axiom systems as sets of sentences, soundness of a proof calculus for
  them, and `𝗥𝗖𝗔₀ ⊬` `Σ⁰₁` comprehension for the halting set.

The [landing page](https://flgrubm.github.io/revmat/docs/ReverseMath.html) of the API docs
lists every headline result with its Lean name and its place in Simpson's book; the
[`Theories.Zoo`](https://flgrubm.github.io/revmat/docs/ReverseMath/Theories/Zoo.html) page has
the complete tables of implications and separations.

## What you can trust

- **No `sorry`, standard axioms only.** `lake test` checks with `#print axioms` that each
  headline result depends only on `propext`, `Classical.choice` and `Quot.sound`.
- **Statements are for humans to check.** Lean verifies proofs, not that a statement means what
  it should. Read the definitions of the systems (`Theories/Basic`, `Principles/WKL`,
  `Principles/ATR`) and of the formula classes (`Syntax/Hierarchy`) once; each docstring cites
  the result it formalizes, in Simpson's book or elsewhere in the literature.
- **`⊨ₛ` is semantic consequence.** It agrees with provability by Gödel's completeness theorem
  for Henkin semantics, which is not formalized (see `Theories/Basic`).

## Not yet

- Completeness of the second-order proof calculus, so that `⊨ₛ` coincides with `⊢`.
- Algebraic and real closures of countable fields, and the uniqueness of the algebraic closure.
- In analysis, the Ascoli lemma, fixed point theorems and the Hahn–Banach theorem.

The roadmap in [DESIGN.md](DESIGN.md) has the complete list.

## Documentation

- [Website](https://flgrubm.github.io/revmat/): the subsystems and what the library proves in
  each.
  - [Guide](https://flgrubm.github.io/revmat/guide/): how the library is set up, how a Lean
    proof becomes a checked proof about formulas of second-order arithmetic, what the results
    guarantee, what Foundation supplies, and how the subsystems are stated in Lean.
  - [Worked examples](https://flgrubm.github.io/revmat/examples/): working in `RCA₀`, König's
    lemma (equivalent to `ACA₀`), Heine–Borel (equivalent to `WKL₀`), cone avoidance
    (`WKL₀ ⊬ ACA₀`), nonstandard models (`RCA₀ ⊬ Con(𝗜𝚺₁)`) and Hirst's theorem
    (`RT¹<∞ ↔ BΣ⁰₂`), each with the paper proof beside the Lean proof.
- [API documentation](https://flgrubm.github.io/revmat/docs/), starting at the
  [landing page](https://flgrubm.github.io/revmat/docs/ReverseMath.html): headline results, how
  to read a statement, a map of all modules.
- [Tutorial](https://flgrubm.github.io/revmat/docs/ReverseMath/Examples/Tutorial.html), for
  readers who know Simpson's book but not Lean.
- [DESIGN.md](DESIGN.md): rationale, alternatives, prior art, development setup, roadmap.
- [References](https://flgrubm.github.io/revmat/references/).

## Building

Enter the dev shell, automatically through [`direnv`](https://direnv.net/) (`direnv allow`
once) or with `nix develop`. Then:

```sh
cache        # download Mathlib's and Foundation's build artifacts (first thing after cloning)
lake build   # the library
lake test    # ReverseMathTest.lean: examples elaborate, axioms are standard, theorems documented
lake lint    # every definition has a docstring, plus Mathlib's linters
check        # lake build, test, lint, then nix flake check
docs         # build the API docs locally into .lake/build/doc
```

`menu` lists the shell's commands. The local docs build is about 370 MB, because doc-gen4 also
documents Foundation, Mathlib and Lean core. Serve it over HTTP, since `file://` breaks search:

```sh
python3 -m http.server -d .lake/build/doc
```

[DESIGN.md](DESIGN.md) describes the development setup: the flake, the toolchain, version
control. Licensed under the Apache License 2.0 (`LICENSE`), like Foundation.
