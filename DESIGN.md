# Design decisions

Why `reverse-math` looks the way it does: the goal, the alternatives considered, the decisions
taken, the development setup, and the roadmap (what is not formalized). The results themselves
are listed on the API docs' [landing page](https://flgrubm.github.io/revmat/docs/ReverseMath.html).

## 1. Goal

A Lean 4 library in which a classical reverse mathematician can

- prove that a theorem holds at a given axiom level (`RCA₀`, `WKL₀`, `ACA₀`, `ATR₀`,
  `Π¹₁-CA₀`, `Σ¹ₖ-AC₀`, …), writing the proof the way it is written on paper ("work in `RCA₀`; by
  `Δ⁰₁` comprehension let `X = {n | …}`"), and
- prove non-implications by exhibiting countermodels: ω-models such as `REC` and `ARITH`, and
  nonstandard models,

with the formula-class bookkeeping (is this formula `Σ⁰₁`?) automated as far as possible. The
library should also show that formalizing reverse mathematics on a computer is feasible.

## 2. Prior art

| project | approach | relation to us |
|---|---|---|
| [FormalizedFormalLogic/Foundation](https://github.com/FormalizedFormalLogic/Foundation) | deep embedding of logic in Lean 4; mature first-order arithmetic (`𝗜𝚺₁` inside arbitrary models, pairing, sequences, exponentiation, a `definability` tactic, representability of computable functions, completeness); a young monadic second-order layer: syntax, substitution, Henkin-style Tarski semantics, a one-sided LK with restricted comprehension, `𝗭₂`, `𝗔𝗖𝗔₀` as definitions | we build on it (§4) |
| [cameronfreer/reverse-mathlib](https://github.com/cameronfreer/reverse-mathlib) | "proof-carrying atlas": shallow statements about ω-models (`Ω : Set (Set ℕ)`, Turing ideals), no formal language; dependency mining of Mathlib proofs; inactive | complementary: ω-models only, cannot express induction strength or nonstandard models |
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
   theorem for (two-sorted) first-order logic makes this provability (completeness is not
   formalized; nothing stops a user from stating a `φ` without `L₂` meaning, such as Lean's
   `Set.Finite`). Positive results are ordinary Lean proofs about an arbitrary model;
   countermodels are explicit structures. Formula classes are real syntax (Foundation's
   `SecondOrder.Semiformula`), but users rarely touch it: a semantic definability predicate with
   closure lemmas and a tactic does the bookkeeping.

The deep language is still present: the axiom systems also exist as sets of sentences, proved to
have the same models as the semantic definitions, with a sound proof calculus (§5).
Strategy 1 is thus recovered as a layer under the semantic core, not as the interface.

The pieces:

- `Model`: a bundled Henkin structure, numbers `𝔐.N` with `0 1 + · <` and sets
  `𝔐.sets : Set (Set 𝔐.N)`. Sets are Lean sets, so membership and extensionality are free.
- `Model.Definable c P`: `P : (Fin k → 𝔐) → Prop` is defined by a formula of class `c` with
  parameters from `𝔐`. Parameters are the *free variables* of the formula (free set variables
  of type `𝔐.sets`, free number variables of type `𝔐.N`), so closure under connectives and
  quantifiers needs no variable shifting.
- Schemes and theories as typeclasses on models: `RCA₀ 𝔐` bundles the basic axioms,
  `Σ⁰₁` induction and `Δ⁰₁` comprehension, each stated with `Definable`; `ACA₀`, `Pi11CA₀`, `Z₂`,
  `Sigma1AC₀`, `Sigma1DC₀` extend `ACA₀` or `RCA₀`; `WKL₀` and `ATR₀` are defined with their
  codings of trees and well-orderings.
- `T ⊨ₛ P` (`Entails`): `P` holds in every model of `T`. Separations are `¬(RCA₀ ⊨ₛ ACA)`.
- `rm_definability`: a tactic that reads the formula from the outside in and applies the
  closure lemma for each connective, quantifier and atom, in the style of `fun_prop`; the
  toolkit theorems take their definability hypotheses as `autoParam`s, so
  `RCA₀.setOf_mem : {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets` needs no visible side-condition proof.
- The first-order bridge: Foundation's first-order formulas embed into `L₂` preserving truth
  and level, so (a) anything Foundation's `definability` tactic proves definable (pairing,
  sequences, exponentiation, …) is definable in our sense, and (b) the first-order part of
  every model of `RCA₀` is a model of `𝗜𝚺₁`, giving all of Foundation's `𝗜𝚺₁` library inside
  `𝔐.N` for free (coding of finite sequences in particular).
- ω-models: `Model.omega 𝓢`; full induction holds automatically, so `RCA₀`/`ACA₀` reduce to
  closure properties of `𝓢`. `REC` is a model of `RCA₀` but not `ACA₀`; `ARITH` is the minimal
  ω-model of `ACA₀` and not a model of `ATR₀`.
- Non-ω models: `Model.ofFirstOrder M` (sets: the `Δ₁`-definable subsets of a model `M` of `𝗜𝚺₁`)
  satisfies `RCA₀`; `Model.ofFirstOrderArith M` (all first-order definable subsets of a model of
  `𝗣𝗔`) satisfies `ACA₀`. With Gödel's second theorem they separate `RCA₀` from `Con(𝗜𝚺₁)` and
  `ACA₀` from `Con(𝗣𝗔)`, which no ω-model can do.

What this does *not* give: completeness of the second-order calculus, which would make `⊨ₛ`
coincide with derivability `⊢` (§8).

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

Against developing *everything* inside Foundation:
- Its second-order layer is young and moving (namespace rename `LO → FFL`, first-order
  redesign, open PRs reshaping the bounded hierarchy). A reverse-mathematics layer needs to
  iterate on its own API quickly.
- Different product: Foundation is a library *about* logics; the mathematics developed
  *inside* subsystems (codings of reals and countable structures, the catalogue of principles,
  Ramsey-type theorems, ω-model constructions, Weihrauch reductions) is a library of its own
  with a different audience and pace.
- Foundation's process (squash-merged PRs, `--wfail`, strict style, AI-disclosure template) is
  good for a stable core and slow for exploratory design.

Why not a fork of Foundation with the library inside it? Every piece is additive: no
Foundation file had to change. A fork would carry all of Foundation, of which second-order logic
is a small part, and make this project responsible for merging a fast-moving repository. Anyone
using the library would have to use the fork in place of Foundation rather than next to it, and
its layout would bet on Foundation accepting reverse mathematics before anyone has asked them.
What a fork is good for is a *change to Foundation itself*: when one is needed (the likely one is
completeness of the second-order calculus, §8), it goes on a branch of a fork, `lakefile.toml`
points at that branch until the pull request is merged, and then moves back to upstream. If the
maintainers want reverse mathematics in Foundation, the modules move there and this repository
becomes the fork.

What should go upstream once stable (each is generic second-order logic, not reverse
mathematics): the formula classes of `ReverseMath/Syntax/Hierarchy.lean`; the semantics of
substitution for second-order formulas and the first-order/second-order truth agreement
(`ReverseMath/Model/Substitution.lean`, `ReverseMath/Model/FirstOrder.lean`); soundness of
second-order LK with restricted comprehension for Henkin structures
(`ReverseMath/Deduction/Soundness.lean`); the theories `RCA₀`, `WKL₀`, `ATR₀`, `Π¹₁-CA₀` next to
their `𝗔𝗖𝗔₀`. Their issue #483 ("Add Z₂ and ACA₀") shows interest; no plan for reverse
mathematics is stated, so upstreaming needs a conversation with the maintainers first.

## 5. Specific decisions

| decision | rationale |
|---|---|
| Bundled `Model` with `sets : Set (Set N)` | Typeclass instances (`𝔐.N ⊧* 𝗣𝗔⁻`, `⊧* 𝗜𝚺₁`) can be derived from `[RCA₀ 𝔐]` because `𝔐` occurs in the goal; ω-models on the same `ℕ` are different values, not clashing instances. Matches Foundation's `Tarski.Struc` (`𝔐.toStruc`). |
| Parameters as free variables | Connectives and quantifiers need no de Bruijn shifting; only scheme instances and substitution touch `Rew`. |
| Generalized arithmetical hierarchy (bounded quantifiers anywhere, as Foundation and Hájek–Pudlák) | `rm_definability` handles `∀ x < t` at every level syntactically; at level 1, `RCA₀` has the same models as with Simpson's strict classes, because strict `RCA₀ ⊢ BΣ⁰₁` (`rca₀_iff_strictRCA₀`, through the `Σ⁰₁` normal form). At level `s ≥ 2` the generalized classes are larger over `RCA₀`: the first step towards strict form, from `∀ x < a, ∃ y, ψ` (`ψ` in `Π⁰ₛ₋₁`) to `∃ b, ∀ x < a, ∃ y < b, ψ`, needs an instance of bounding `BΣ⁰ₛ`, which `RCA₀` does not prove. The induction, least number and bounding fragments `ISigma0 n`, `BSigma0 n`, … (`Theories/Induction.lean`) use the generalized classes over `RCA₀` (Hirst's theorem `RCA₀.rt1_all_iff_bSigma0_two`), and there this is harmless: each fragment at level `n ≥ 1`, even in strict form, proves `BΣ⁰ₙ`, which brings its own `Σ⁰ₙ` formulas into strict form (the outermost level is `Model.SigmaNormalForm.of_definable`, `Theories/Collection.lean`). So over `RCA₀` the generalized and the strict version of each fragment are equivalent (Hájek–Pudlák, Chapter I; not formalized for `n ≥ 2`). |
| Strict analytical hierarchy, cumulative | standard; closure lemmas exist for what the proofs use (set quantifiers at the head, `Σ¹ₖ` under `∧`, `∨`, substitution of arithmetical families of sets), the rest is roadmap. |
| Basic axioms = Foundation's `𝗣𝗔⁻` | equivalent to Simpson's basic axioms over `Σ⁰₁` induction; brings Foundation's algebra. |
| `ACA₀ extends RCA₀`, etc. | same models as Simpson's (set induction + stronger comprehension), simpler hierarchy of instances. |
| `Δ⁰ₛ` definability = `Σ⁰ₛ`- and `Π⁰ₛ`-definable | semantic, as in the comprehension scheme. |
| `sets` may be empty | standard two-sorted semantics has nonempty sorts; harmless for every theory containing `Δ⁰₁` comprehension (`∅` is then a set), documented on `Model`. |
| `Entails` over `Model.{0}` | countable models suffice (downward Löwenheim–Skolem); avoids universe parameters in every separation. |
| Definability side conditions as trailing `autoParam`s | positional arguments still work (`RCA₀.induction h0 hs x`), the side condition disappears. |
| Quantifier closure lemmas in curried form `P' x v` with premise `fun w ↦ P' (w 0) fun i ↦ w i.succ` | the obvious form `P' (x :> v)` defeats higher-order unification, so neither `apply` nor Aesop could use it; `rm_definability` passes `P'` explicitly. |
| Offsets as side conditions (`0 < s`, `s - 1`) in the quantifier lemmas | chosen for Aesop, whose index did not match the literal `1` against `s + 1`; `rm_definability` proves `0 < s` by evaluating `s`. |
| Class notations `𝚺⁰ s` built from Foundation's `𝚺`/`𝚷` symbols | Foundation's simp set rewrites `Polarity.pi` to `𝚷`, so after `simp` a lemma stated with `Polarity.pi` would no longer match syntactically. `rm_definability` reads both forms. |
| Lean's module system (`module`, `public import`, `@[expose] public section`) | as Mathlib and Foundation use it: an explicit public interface, and rebuilds that skip importers when only proofs change. Everything is exposed, because definitions such as `Model.Definable` and `RCA₀` are unfolded by users and by `rm_definability`. The test file is a plain (non-module) file: as a module, the docstring linter would also report the equation lemmas that Lean generates for definitions. |
| Functions of a model as Lean functions with a set graph (`f ∈ 𝔐.funs`), not sets of pairs | proofs apply, compose and rewrite them as in Lean; `rm_definability` treats `f x` as a `Σ⁰₁`-definable function term (`Model.DefinableFn`), so atoms mentioning `f` are `Δ⁰₁`. Every set coding a total function in Simpson's sense is `graph f` for a unique `f` (`exists_mem_funs_of_isFunction`). |
| `rm_definability` as a procedure that dispatches on the head symbol of the formula (`Meta/Definability.lean`), not an Aesop rule set | Aesop's index cannot see inside `fun v ↦ …`, so every rule was unified with every goal (747 goals for the `KL → ACA` tree), and its `simp at *` normalisation made the cost grow with the hypotheses in context. The dispatcher visits each subformula once: a connective or quantifier has one lemma per class (a bounded quantifier two: for a term bound and for a function bound); an atom tries the lemmas registered for its head symbol (`@[rm_definability]`, `Meta/Rules.lean`), then the hypotheses about it, then unfolds it. Hypotheses are read, never rewritten. 20–300 times fewer heartbeats on the library's goals (below). |
| Definability facts in context are composed, not matched | a hypothesis `𝔐.DefinableRel c θ` proves `θ (π₁ p) (π₂ p)` and `θ y x` by `Definable.comp` or `Definable.compFn` with the argument vector read off the goal, and converts its class (`Σ⁰₀ ⊆ Δ⁰₁`, `Σ⁰₁ ⊆ Π⁰₂`, …). |
| Sequence lemmas (`Model/Seq.lean`) in Foundation's namespace `FFL.FirstOrder.Arithmetic.Seq` | dot notation works as for Foundation's own lemmas (`hs.subset_iff ht`); they state facts about Foundation's coding only, and are the first candidates for a contribution upstream. |
| `WKL₀ ⊬ ACA` by cone avoidance (Jockusch–Soare), with "computable from `𝓐`" read as "`Δ⁰₁` with parameters from `𝓐`" (`Model.deltaClosure`) | the usual route is the low basis theorem, whose textbook proof uses oracle machines, their use and the jump; Mathlib has `Nat.RecursiveIn` but no codes for oracle machines. Cone avoidance needs only definability: forcing a `Σ⁰₁` formula with a finite sequence is `Σ⁰₁`, uniformly in the sequence (`Model.definable_evalPN`), and the use principle is the compactness of `Σ⁰₁` evaluation (`EvalPN.exists_of_iUnion`). Mathlib supplies only the non-computability of the halting set. The low basis theorem is also proved by definability (`Model.exists_isPath_low`, `OmegaModel/LowBasis.lean`), with lowness `Model.Low` stated without the jump: `P` is low over `A` if every set `Σ⁰₁` in `A` and `P` is `Δ⁰₂` in `A`. It gives the ω-model `Model.lowSets` of `WKL₀` whose sets are all low (`OmegaModel/LowModel.lean`), and with `Model.not_aca₀_of_low` (`OmegaModel/LowCompose.lean`) a second proof of `WKL₀ ⊬ ACA₀`. |
| Formulas with free set variables as families `Θ : (Fin m → Set N) → (Fin k → N) → Prop` defined uniformly (`DefinableFamily c Θ`: one formula of class `c` with `m` bound set variables defines `Θ V` for every `V`, `Model/Definable.lean`); `Definable` is the case `m = 0`, kept as its own definition for readers of the axiom schemes, and `UDefinable` the case `m = 1` | the library models a formula by the predicate it defines, so a formula with set variables becomes a family of predicates; uniformity says that it is one formula, as in Simpson's schemes, and users write `θ` as a Lean `fun Z n ↦ …`. The agreement is required for every assignment of subsets of `N`, not only for sets of the model: for the family of a formula this costs nothing, and it lets the family be evaluated at sets defined from other sets, such as the parts `Yʲ` of a hierarchy, without proving them sets first. The set variables are bound variables of Foundation's formulas (`Semiformula … m k`), since the free set variables are the parameters; bound, they can be quantified, so a set quantifier takes a family with `m + 1` set variables to one with `m` (`DefinableFamily.exs_sets`, `all_sets`) and alternating set quantifiers need no coding. With one notion for every `m`, each closure lemma is proved once. |
| `rm_definability` works on families | a `Definable` goal becomes a family goal without set variables (`Definable.to_family`), so there is one pass and one set of rules; the new atoms are `t ∈ Xᵢ` for the set variables. A hypothesis about a family is used by renaming its set variables, at sets that do not depend on the numbers (`analHier_comp_sets`), and, in the arithmetical class, at any set expression by substituting the family of sets (`comp_family`), whose membership the tactic proves arithmetical in turn. `comp_family` is proved semantically, by induction on arithmetical formulas, rather than with Foundation's syntactic substitution of formulas for set variables. |
| Countable orderings as sets of pairs, `i <_X j` as `i ≤_X j ∧ i ≠ j`, `WF(X)` over `𝔐.funs` | Simpson's definitions (§V.1); `OrdLT` and `field` are definitions that `rm_definability` unfolds to bounded formulas. Least elements follow from `WF(X)` in `RCA₀` by primitive recursion. The converse holds in `ACA₀`, where the range of a descending sequence is a set, and in `RCA₀` for linear `X`: a bounded range is a set by bounded `Σ⁰₁` comprehension, and an unbounded one contains the `Δ⁰₁` set of record values. |
| Hierarchies with the column index first, `⟪j, n⟫ ∈ Y`, and `Yʲ = {p ∣ π₁ p <_X j ∧ p ∈ Y}` (`Model.colsBelow`) | every number is a pair in Foundation's coding (`pair_unpair`), so this is Simpson's `Yʲ`, and two hierarchies are equal once their columns are. The operator of `ATR` is a uniformly arithmetical family, so `ATR` quantifies over Lean functions with a definability hypothesis, like the comprehension schemes. |
| Trees and paths coded with Foundation's `Seq`/`lh`/`znth` | one coding shared by the deep and the semantic layer (the reverse-mathlib-foundation lesson); available in every model of `RCA₀` via the `𝗜𝚺₁` instance. |
| Complete separable metric spaces as codes `MetricCode 𝔐`: a nonempty set `A` of the model, the dense set, with one sequence of reals for the distances (`Metric/Space.lean`) | Simpson's Definition II.5.1. The space `ℝ` has the rational codes as `A`. The interval `[p, q]` is a space of its own, with the codes of the rationals in `[p, q]` as `A`, so a theorem about compact metric spaces applies to `[0, 1]` directly. Points are the fast Cauchy sequences in `A`, with their own equality `≈`, and not classes of a quotient. Estimates of distances use the quotient field `RealQuot`, where `linarith` applies. |
| Continuous functions as codes: sets of facts `(a, r) Φ (b, s)`, "the ball `B(a, r)` is mapped into the closed ball of radius `s` around `b`"; partial (`ContCode`) or total (`ContFun`) (`Metric/Function.lean`) | Simpson's Definition II.6.1. The theorems of his §IV.2 are formalized for functions defined on the whole space; his Theorem IV.2.2 also covers functions defined on a closed subset. The value `F x` is chosen with `Classical.choose` among the points that satisfy the definition of a value at `x`; they are all equal (`≈`). A function is constructed from a `Σ⁰₁` relation with the three properties (`MetricCode.exists_contCode`), as in Simpson's Lemma II.6.2, so no proof builds a set of quintuples by hand. |
| The counterexample of the reversals on `[0, 1]`: a supremum of bumps (`Principles/BumpFunction.lean`) | The reversals to `WKL` turn an infinite binary tree without a path into a continuous function on `[0, 1]` that is, for example, unbounded. Simpson's function interpolates linearly between intervals given by the minimal sequences outside the tree; a direct construction of a code for it has to find the intervals next to a point. The supremum of piecewise linear bumps, one for each sequence in the tree, serves the same purpose, and its code speaks only about the finitely many bumps near a point. |
| Countable algebraic structures as codes (`AbGroupCode`, `RingCode`, `FieldCode`, `VectorSpaceCode`): a set of the model with operations in `𝔐.funs`; the elements form a Lean type with Mathlib's `AddCommGroup`, `CommRing`, `Field` or `Module` instance (`Algebra/`) | Simpson's §§II.9, III.4–III.6. With the instances, `ring`, `field_simp` and Mathlib's ideals and localizations apply to a coded structure. Sums are defined by primitive recursion in the model, because their length may be nonstandard. For the same reason `FieldCode.FormallyReal` ("`-1` is not a sum of squares") is not Mathlib's `IsFormallyReal`, which is about sums of standard length. |
| Structures for reversals as Lean types with a presentation (`Algebra/Presentation.lean`) | A reversal applies a theorem to a structure built for the purpose, usually a quotient or a ring of fractions. This structure is defined with Mathlib's constructions, which prove the axioms of a ring or a field, and then transferred to a code. For the transfer, a presentation gives every element one or more numbers as names, such that the pairs of names of the same element form a set of the model; the least name of an element is its code. So only the definability of equality and of the operations has to be proved. |
| Polynomials in the variables `x₀, x₁, …` with positive numbers as monomials and primes as variables (`Algebra/Monomial.lean`) | The product of two monomials is the product of two numbers, so the cancellation laws are those of numbers, and divisibility by a variable is divisibility by a prime. Monomials need not be coded as finite sequences of exponents. |
| The reversal for formally real fields with polynomials over the Gaussian integers (`Principles/RealFieldReversal.lean`) | Simpson adjoins roots of primes to the rational numbers inside an algebraically closed field, which needs the real closure of §II.9. The polynomials need no closure: to show that the field is formally real, it is enough to look at the greatest monomial that occurs in a sum of squares. |
| Choice schemes `Σ¹ₖ-AC`, `Σ¹ₖ-DC` with `θ` uniformly `Σ¹ₖ`, and the relation `η(n, X, Y)` of `DC` uniformly `Σ¹ₖ` in its two set variables | Simpson's Definition VII.6.1, with `DC` in his indexed form `∀n ∀X ∃Y η(n, X, Y) → ∃Z ∀n η(n, Zⁿ, Z_n)` (`Principles/Choice.lean`); the systems take the level first, `Sigma1AC₀ k 𝔐`, like `ISigma0 n 𝔐`. |
| `RCA₀*` with Foundation's `Exponential x y` for totality of `2ˣ` | `Σ⁰₀` formula with the library of Foundation's `𝗜𝚺₀ + exp`; the first-order part of a model of `RCA₀*` is a model of `𝗜𝚺₀`, so that library applies without a choice of coding. |
| Induction and bounding fragments for the generalized classes, over `𝗣𝗔⁻` | the proofs use only closure of the classes under `∧`, `∨`, bounded quantifiers and duality; for `n ≥ 2` the classes differ from Simpson's strict ones unless `BΣ⁰ₙ` holds (`Collection.lean` shows that over `BΠ⁰ₙ` the generalized `Σ⁰ₙ₊₁` predicates are `∃ m, θ` with `θ` in `Π⁰ₙ`). |
| The countermodel for `RCA₀* ⊬ RCA₀` as a cut of a model of `RCA₀` (`NonstandardModel/ExponentialCut.lean`) | The two systems have the same ω-models, so the countermodel needs nonstandard numbers. Every proper initial segment `I` closed under `2ˣ` of a model of `RCA₀`, with the sets `X ∩ I`, satisfies `RCA₀*` (Simpson–Smith). Bounded formulas mean the same in `I` and in the larger model, which is one induction on `L₂` formulas. The larger model only has to be a nonstandard model of `RCA₀`, which the incompleteness theorem already provides. For a nonstandard number `a` of it, the numbers below one of `a, 2^a, 2^(2^a), …` form such an `I` without `Σ⁰₁` induction. |
| Non-ω models as `Model.ofFirstOrder M`: sets are the `Δ₁`-definable subsets of `M` | Simpson, §IX.1. The key lemma is an induction over the generalized arithmetical hierarchy, which Foundation's first-order hierarchy matches (bounded quantifiers anywhere), so no substitution of formulas for set parameters is needed. Models are in `Type`, as `⊨ₛ` requires; Foundation's completeness theorem is used at universe `0`. |
| Deep axiom systems as closures of scheme instances: a formula with `M` bound set and `K` bound number variables, `∀² … ∀¹ …` | sentences have no parameters; faithfulness (`rca₀_iff_models_rca₀`, `aca₀_iff_models_aca₀`) abstracts the free variables of a formula with parameters (`exists_support`) and plugs parameters into a closure (`eval_app`). |
| Proof calculus with comprehension restricted to bounded formulas, not Foundation's `Theory.Proof` | the rule `exs₂` instantiates a set quantifier by any formula; with full comprehension in the logic the calculus is only sound for models of full second-order arithmetic. Bounded comprehension holds in every model of `RCA₀`, and is enough to instantiate set quantifiers by sets (`x ∈ X` is bounded). Comprehension of the theory stays as axioms. |
| `ARITH ⊭ ATR` by iterating satisfaction of prenex formulas along `(ℕ, ≤)` | Foundation's `PrenexSatisfied` makes the operator arithmetical; the diagonal argument for the strictness of the arithmetical hierarchy then shows the hierarchy is not arithmetical. No oracle machines or jumps are needed. |
| The universal `Σ⁰₁` formula from coded first-order truth and the use principle (`Model.Sigma01Satisfied`) | Foundation has a truth predicate inside the model for coded `Σ₁` formulas of first-order arithmetic, but these have no set variable, and adding atoms `t ∈ X` to the coding would mean redoing it. Instead, a `Σ⁰₁` fact about `X` is expressed as a `Σ₁` fact about a finite initial segment of `X`, which is coded by a number (the use principle). Number parameters are part of the index. So the formula is universal also for nonstandard parameters, and the index of a family is an explicit function of its parameters (the s-m-n theorem). |
| `ACA₀′` and `ACA₀⁺` by the columns of one set (`Model.IsJumpSeq`, `Model.IsOmegaJump`) | Iterating `Model.jump` by recursion in Lean defines the `n`-th jump only for standard `n`, but in `ACA₀′` the number `n` may be nonstandard. So "the first `n` jumps of `X` exist" says that some set of the model has the columns `X, X′, …, X⁽ⁿ⁾`. Both systems iterate every arithmetical operator (`ACA₀Prime.exists_iterate`, `ACA₀Plus.exists_iterate`), in particular the jump defined from any other universal `Σ⁰₁` formula. In Simpson's `ω`-jump, each column is the jump of all earlier columns together, not of the previous one alone. |
| The `Σ¹₁` normal form through Turing jumps (`Principles/AnalyticNormalForm.lean`) | Simpson (Lemma V.1.4) removes the number quantifiers of the arithmetical part with the Skolem functions of a prenex form. The formulas here are not prenex. Post's theorem (`Model.exists_jumpReducible`) already says that an arithmetical property of `Z` is membership in some jump of `Z`. So one function that describes the jumps of `Z`, with a witness for each element, replaces all Skolem functions, and the proof needs no further induction on formulas. Any set `A` can serve as the code of the trees: `Model.sectionTree A X n` is a tree by definition, so there is no predicate "`A` is a code". |
| The hyperjump by sets of nodes instead of infinite paths (`OmegaModel/Hyperjump.lean`) | Simpson's hyperjump (Definition VII.1.5) records which `Π⁰₁` properties have a solution `f : ℕ → ℕ`. Here it records, for each tree, the finite initial segments of its paths. They are the largest set of nodes in which every node has a child. This description has two uses. A path can be computed from the set by going from child to child, so a tree with a path has one in the countermodel. And the description mentions only sets of the model, not paths outside it, so "`Z` is the hyperjump of `W`" is `Π¹₁` over the model. The countermodel for `Π¹₁-CA₀ ⊬ Z₂` therefore needs no separate proof that it is a β-model (an ω-model that is right about which trees have a path). |
| β-submodels quantified from outside (`Principles/BetaModel.lean`) | Simpson defines coded β-models inside second-order arithmetic, with a truth predicate for a universal `Σ¹₁` formula (Definition VII.2.3). `IsBetaSubmodel 𝔐 𝓢` says instead, for every arithmetical condition with parameters in `𝓢`, that a solution in `𝔐` gives a solution in `𝓢`. This is his Definition VII.1.11 for any two models with the same numbers. One definition then covers the β-models (`𝔐` is `ℕ` with all its subsets) and the coded β-models of any `𝔐` (`𝓢` consists of the columns of one set of `𝔐`), and no formalized syntax is needed. |
| `Σ¹₁` separation by one transfinite recursion (`Principles/AnalyticSeparation.lean`) | Simpson derives it from Lusin's theorem, which separates disjoint analytic sets by a Borel set. One transfinite recursion, along a tree of pairs of finite sequences, builds a code of the Borel set, and another one evaluates the code. Here a single recursion along that tree does both: it computes the winning positions of a game in which each of two players builds a path through a tree. So no Borel codes are needed. The recursion treats all numbers `n` at once, along the sum of the Kleene–Brouwer orderings of their trees. |
| `Σ¹₁` choice in `ATR₀` without games (`Principles/AnalyticChoice.lean`) | By the normal form, it is enough to choose paths through a sequence of trees `T₀, T₁, …`. Simpson obtains them from `Σ⁰₁` determinacy, for the game in which one player names `n` and the other builds a path through `Tₙ`. In his proof of determinacy, the winning strategy of the second player comes from a hierarchy along a linear ordering that is not a well-ordering. The proof here applies this idea directly to the trees. So it needs no formalization of games, strategies or determinacy. |
| Comparability implies `ATR₀` through alternating sums (`Principles/ComparabilityReversal.lean`) | The proof has to compare a well-ordering `U` with infinitely many well-orderings `Z₀, Z₁, …` by a single comparison of two sums. The `n`-th blocks of the two sums must be equally long, so that the comparison map sends one to the other. Simpson (Theorem V.6.8) uses the blocks `Zₙ + V + V + ⋯` and `V + V + V + ⋯`, where `V` is a well-ordering longer than `U` and all `Zₙ`. The blocks here are `Zₙ + U + Zₙ + ⋯` and `U + Zₙ + U + ⋯`. They embed in each other by a shift, so no `V` is needed, and the argument gives a general statement: comparability yields a sequence of comparison maps for any two sequences of well-orderings. The choice of `U` also differs. Simpson asks that `U` is longer than `X ∗ Yₙ` for all `n` and all linear orderings `X` that are not well-orderings. If `Yₙ` is not a well-ordering either, then `X ∗ Yₙ` is not one, and no `U` is longer. Here the condition is stated only for the `n` for which the proof uses it. The lemmas before the reversal (`Principles/OrderingEmbedding.lean`) speak of embeddings instead of isomorphisms onto initial segments, so `ACA₀` proves them without comparability. |
| `Δ⁰₁` determinacy implies `ATR₀` by one game on trees (`Principles/DeterminacyReversal.lean`) | Simpson (Theorem V.8.7) uses two kinds of games: a game with three moves for arithmetical comprehension, and a game on linear orderings for `Σ¹₁` separation. In the second one he applies determinacy twice, the second time to show that the first player has no winning strategy. Here there is one game, on two sequences of trees `Sₖ` and `Tₖ` that never both have a path. A winning strategy of the second player gives a set that contains every `k` such that `Sₖ` has a path and no `k` such that `Tₖ` has one. Two instances of this give arithmetical comprehension and `Σ¹₁` separation. The first player has no winning strategy because it would have to win two plays against each other: in each of them, the second player answers with the moves that the first player makes in the other one. This needs no second use of determinacy. |
| Two forms of Ramsey's theorem for `n`-tuples: `RT 𝔐 n k` for `n : ℕ`, and `RTInternal 𝔐 n k` for a number `n` of the model (`Principles/RamseyAll.lean`) | In `RT`, an `n`-tuple is a map `Fin n → 𝔐.N`. This is convenient for a fixed exponent, but `n` is then standard. In the single statement "for all `n`, `RTⁿ`", which is equivalent to `ACA₀′`, the exponent also takes nonstandard values. So in `RTInternal` an `n`-tuple is a sequence coded by a number of the model. `RCA₀.rtInternal_natCast_iff` proves that the two forms are equivalent for standard `n`. |

### Tactic performance

`rm_definability` dispatches on the head symbol of the formula instead of running an Aesop
search. Heartbeats (`#count_heartbeats`) on goals from the library, with an Aesop rule set (the
alternative) and with the dispatcher (chosen):

| goal | Aesop | dispatcher |
|---|---|---|
| `Δ⁰₁` tree of `KL → ACA` | 108k | 650 |
| `sepTree` of `WKL → Σ⁰₁-Sep` | 84k | 834 |
| the same with 8 more hypotheses in context | 136k | 1.3k |
| `Σ⁰₁` nested bounds `∀ i < lh σ, ∀ j < lh σ` | 15.6k | 149 |
| the leftmost path of `ACA₀.wkl` (arithmetical) | 18.5k | 1.0k |
| primitive recursion step of `RCA₀.exists_primrecPath` | 32k | 179 |

Hypotheses are read once and never rewritten, so they add a small constant each; `Σ` and `Π`
cost the same.

## 6. Development setup

### Toolchain and dependencies

- Lean `v4.36.0`. Foundation has no release tags, so it is pinned to a commit in
  `lakefile.toml`; Mathlib and the Lean toolchain follow whatever Foundation pins. To move it,
  edit `rev`, then:

  ```sh
  lake update Foundation   # rewrites lake-manifest.json and lean-toolchain
  cache
  lake build
  ```

- `cache` fetches Mathlib's oleans with `lake exe cache get` and Foundation's artifacts from
  Foundation's own cache service, named in `lake-cache.toml`, so neither is compiled locally.
- The toolchain is managed by [elan](https://github.com/leanprover/elan) from nixpkgs;
  `modules/toolchain.nix` explains why the project builds with Lake in the dev shell rather than
  with `nix build`.
- Lean options: Mathlib's standard linter set (as `lake new … math`), `autoImplicit` off, the
  copyright-header linter off (as in Foundation).
- `up` in the dev shell updates the flake inputs and commits `flake.lock`. Editors start the
  language server through `lake serve` on `PATH`; run `cache` and `lake build` before opening a
  file.

### The flake

`flake.nix` is `mkFlake { inherit inputs; } (inputs.import-tree ./modules)`, the
[dendritic pattern](https://github.com/mightyiam/dendritic): every `.nix` file under `modules/`
configures one aspect of the flake and explains itself in its header comment (`toolchain`,
`devshell`, `treefmt`, `checks`, `systems`). It derives from a Lean-with-Mathlib flake template
(not the plain Lean one: Foundation requires Mathlib, whose oleans only come from
`lake exe cache get`). `nix fmt` formats everything except the Lean sources (there is no Lean
formatter yet).

### CI and documentation

- `.github/workflows/` runs CI (`lean-action` with both caches), publishes the website with the API docs, and tags
  releases when `lean-toolchain` changes. For a new GitHub repository: under **Settings →
  Actions → General** allow GitHub Actions to create and approve pull requests, and under
  **Settings → Pages** select "GitHub Actions" as the source.
- API docs: doc-gen4, built by `.github/workflows/site.yml` on every push to `main` and
  published at <https://flgrubm.github.io/revmat/docs/>; locally `docs` in the dev shell
  (`DISABLE_EQUATIONS=1 lake build ReverseMath:docs` is faster). The build is about 370 MB.
- Tests: `lake test` builds `ReverseMathTest.lean` (examples that must elaborate, the axiom
  check of the headline results, the tutorial) and runs `#lint only docBlameThm`;
  `lake lint` checks definitions' docstrings.

### Version control

A `jj` repository colocated with Git. Nix sees only files in the Git tree, so run `jj st` after
creating a file and before `nix flake check`. `.claude/settings.json` registers a
`claude-jj-worktree` hook, which gives isolated Claude Code agents jj workspaces beside the
project (`../reverse-math-wt-NAME`) instead of git worktrees; `claude-jj-worktree prune` removes
the empty ones. On a machine without the command, delete `.claude/`.

## 7. Development process and trust

The library was developed with AI assistance: Claude Code, with Claude models writing the Lean
code, docstrings and documentation under the direction of the repository owner, who stated the
target theorems and the design.

What guarantees correctness is the Lean kernel, not the process:

- Every theorem is checked by Lean; the library has no `sorry`. `ReverseMathTest.lean` checks
  with `#print axioms` that each headline result of the landing page uses only Lean's standard
  axioms (`propext`, `Classical.choice`, `Quot.sound`).
- What Lean cannot check is that a *statement* means what it should. The definitions follow
  Simpson's text, and each docstring says which result it formalizes. The core definitions
  (models, formula classes, `RCA₀`, `ACA₀`, `WKL₀`) were compared with the book by a review
  independent of their author; `ATR₀` and the choice schemes were checked the same way. Where
  a definition differs from the book, the docstring says so: the generalized hierarchy at
  level ≥ 2 (§5), `⊨ₛ` read as provability only for `P` with an `L₂` meaning
  (`Theories/Basic`), the possibly empty set sort (`Model`).
- `lake test` keeps the user-facing API (the tactic on a catalogue of goals, the toolkits, the
  tutorial) elaborating, and checks that every theorem has a docstring; `lake lint` does the same
  for definitions.

Humans should check the statements: the definitions in `Theories/`, `Metric/`, `Principles/` and
`OmegaModel/`, the codes of algebraic structures in `Algebra/` (`Group`, `Ring` and `VectorSpace`),
and the statements of the headline theorems.

## 8. Roadmap

What is not formalized, with what each item needs. Everything else is on the landing page.

1. **Completeness** of second-order LK with restricted comprehension for Henkin semantics (the
   Henkin construction, or Foundation's first-order completeness through a one-sorted
   translation). It would turn `⊨ₛ` into `⊢` and likely needs a change to Foundation (§4).
2. **`ATR₀` theory**: the other equivalences of Simpson's Chapter V, such as the perfect set
   theorem (§V.4, §V.5).
   Done: the hierarchies `H_θ(X, Y)` and their uniqueness in `ACA₀`, `Π¹₁-CA₀ ⊢ ATR₀`, the
   Kleene–Brouwer ordering, the `Σ¹₁` normal form, pseudohierarchies, `ATR₀ ⊢ Σ¹₁-AC₀`, and the
   equivalence of `ATR` with each of `Σ¹₁` separation, comparability of countable well-orderings,
   `Σ¹₁` bounding, `Σ⁰₁` determinacy and `Δ⁰₁` determinacy.
3. **Separations above `ACA₀`**: `Σ¹₁-AC₀ ⊬ ATR₀`, with the ω-model of the hyperarithmetical sets;
   strictness of the `Σ¹ₖ` choice and `Δ¹ₖ` comprehension hierarchies.
   Done: `ACA₀ ⊬ ACA₀′`, `ACA₀′ ⊬ ACA₀⁺`, `ACA₀⁺ ⊬ ATR₀`, `ACA₀⁺ ⊬ Σ¹ₖ-AC₀`, `ATR₀ ⊬ Π¹₁-CA₀` (a
   coded β-model) and `Π¹₁-CA₀ ⊬ Δ¹₂-CA`, hence `Π¹₁-CA₀ ⊬ Σ¹₂-AC₀`, `Π¹₁-CA₀ ⊬ Z₂` and
   `Σ¹₁-AC₀ ⊬ Σ¹₂-AC₀`.
4. **Strictness of the induction hierarchy** (`IΣ⁰ₙ ⊬ BΣ⁰ₙ₊₁`, `BΣ⁰ₙ₊₁ ⊬ IΣ⁰ₙ₊₁`): each needs a
   further family of nonstandard models. Done: the case `n = 0` of the second
   (`RCA₀* + BΣ⁰₁ ⊬ IΣ⁰₁`), hence `RCA₀* ⊬ RCA₀`.
5. **Codings**: products of metric spaces and sequences of continuous functions. Done: the number
   systems, sequences of reals, complete separable metric spaces, open sets, closed sets (as
   complements of open sets), continuous functions on a space or on a closed set, and countable
   abelian groups, commutative rings, fields and vector spaces.
6. **More equivalences**:
   - *Algebraic and real closures* (Simpson, §§II.9, IV.4 and IV.5): the uniqueness of the algebraic
     closure and the existence of real closures of formally real fields, both equivalent to `WKL`.
     They need the existence in `RCA₀` of algebraic closures and of real closures of ordered fields.
     Simpson proves it with elimination of quantifiers, which would have to be formalized inside a
     model, for formulas of nonstandard length.
   - *Abelian groups* (§§III.6 and V.7): the uniqueness of divisible closures and the injectivity of
     divisible groups (Theorem III.6.5), strong divisible closures, in which the copy of the group
     is a set (their existence is equivalent to `ACA`, Remark III.6.6), and Ulm's theorem.
   - *Analysis*: the Ascoli lemma, the fixed point theorems, the Hahn–Banach theorem and the Riemann
     integral, which need item 5.

   Done in algebra: bases of vector spaces, torsion subgroups, the existence of divisible closures,
   maximal and prime ideals, and orderings of formally real fields. Done in analysis: convergence of
   sequences of reals and of points, the Baire category theorem, paracompactness, Urysohn's lemma,
   the Tietze extension theorem, the Heine–Borel theorem, and the theorems about continuous
   functions on `[0, 1]` (uniform continuity, boundedness, suprema, maxima).
7. **Analytical automation**: `rm_definability` for `↔` over set quantifiers, for a `∀` number
   quantifier before an `∃` set quantifier (which needs choice) and for substitution of set
   families that depend on number variables; a `#rm_level`-style command reporting the classes
   a proof used.
8. **Ramsey-type principles**: the separations among `RT²₂`, `SRT²₂`, `COH`, `ADS` and `CAC`;
   computable and Weihrauch reductions. These need computability-theoretic constructions beyond
   the low basis theorem. Done: Ramsey's theorem for each standard exponent (`RTⁿ₂ ↔ ACA` for
   `n ≥ 3`), and for all exponents of the model (`RT ↔ ACA₀′`); `D²₂ → BΣ⁰₂` (Chong, Lempp and
   Yang), hence `SRT²₂ ↔ D²₂`; the decompositions of `RT²₂`, `ADS` and
   `CAC` into a stable and a cohesive half.
