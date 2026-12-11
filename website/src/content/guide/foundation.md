---

title: Building on Foundation
summary: What the library takes from the Foundation library of formalized logic (the language, its semantics, first-order arithmetic, finite sequences, Gödel's theorems), what it builds itself, and why it is a separate library.
order: 5
---

A library for reverse mathematics needs a great deal of logic before its first reversal: the
language of second-order arithmetic and its semantics, and arithmetic inside models that may be
nonstandard, with codes for pairs and finite sequences. This library does not build that
groundwork itself. It is written on top of
[Foundation](https://github.com/FormalizedFormalLogic/Foundation) (Formalized Formal Logic), a
Lean library of mathematical logic.

From Foundation the library takes the language of second-order arithmetic and its semantics,
the basic axioms, first-order arithmetic (in particular the theory of models of
$\mathsf{I}\Sigma_1$, with its coding of finite sequences), Gödel's second incompleteness
theorem and the completeness theorem. What is specific to reverse mathematics is built here: the
formula classes, definability with parameters and its tactic, the subsystems, the principles and
reversals, and the countermodels. No file of Foundation had to change for this.

## What Foundation is

Foundation is a Lean 4 library of mathematical logic. It embeds logics deeply: a formula is a
piece of Lean data that proofs can take apart, rather than a Lean proposition, and the syntax,
semantics and proof systems of each logic are defined in Lean. It covers propositional and
provability logic, first-order logic and arithmetic, and second-order logic. Its declarations
live in the namespace `FFL`. Two parts matter here:

- **First-order arithmetic**, which is mature: theories such as $\mathsf{PA}^-$,
  $\mathsf{I}\Sigma_1$ and $\mathsf{PA}$, and their development inside arbitrary, possibly
  nonstandard, models: pairing, hereditarily finite sets, finite sequences, exponentiation,
  a tactic `definability` for definability in the arithmetical hierarchy, representability of
  computable functions, Gödel's incompleteness theorems, and the completeness theorem.
- **Second-order logic**, which is young: syntax, substitution, Tarski semantics over Henkin
  structures, a one-sided sequent calculus with comprehension in the logic, and the theories
  `𝗭₂` and `𝗔𝗖𝗔₀` as definitions.

Foundation depends on Mathlib, Lean's main library of mathematics, so Mathlib comes with it.
The library also uses Mathlib directly. The rationals and the reals of a model of $\mathsf{RCA}_0$
are ordered fields in Mathlib's sense, and the countable groups, rings and vector spaces coded in the
model are groups, rings and vector spaces in Mathlib's sense. So Mathlib's lemmas and its tactics,
such as `ring` and `linarith`, apply to them.

## What the library takes, and the bridge

```figure bridge
```

| from Foundation                                                    | Lean name                                                                                                                                         | what the library does with it                                                                   |
| ------------------------------------------------------------------ | ------------------------------------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------- |
| second-order formulas                                              | [`SecondOrder.Semiformula`](lean:FFL.SecondOrder.Semiformula)                                                                                     | the formulas of $L_2$; the formula classes and every axiom scheme are stated about them         |
| Henkin structures                                                  | [`SecondOrder.Tarski.Struc`](lean:FFL.SecondOrder.Tarski.Struc)                                                                                   | every `Model` is one (`Model.toStruc`), and truth of a formula is Foundation's evaluation       |
| the basic axioms $\mathsf{PA}^-$                                   | [`𝗣𝗔⁻`](lean:FFL.FirstOrder.Arithmetic.PeanoMinus)                                                                                                | the first field of `RCA₀`, with Foundation's algebra of discretely ordered semirings            |
| first-order formulas and their embedding into $L_2$                | [`FirstOrder.Semiformula.toSecondOrder`](lean:FFL.FirstOrder.Semiformula.toSecondOrder)                                                           | the first-order bridge, below                                                                   |
| $\mathsf{I}\Sigma_1$ and its library                               | [`𝗜𝚺₁`](lean:FFL.FirstOrder.Arithmetic.ISigma)                                                                                                    | available in the numbers of every model of $\mathsf{RCA}_0$, through the bridge                 |
| finite sequences                                                   | [`Seq`](lean:FFL.FirstOrder.Arithmetic.Seq), [`lh`](lean:FFL.FirstOrder.Arithmetic.lh), [`znth`](lean:FFL.FirstOrder.Arithmetic.znth)             | the nodes of trees and the initial segments of paths                                            |
| the graph of $2^x$                                                 | [`Exponential`](lean:FFL.FirstOrder.Arithmetic.Exponential)                                                                                       | the exponentiation axiom of $\mathsf{RCA}_0^*$                                                  |
| Gödel's second incompleteness theorem, completeness for arithmetic | [`consistent_unprovable`](lean:FFL.FirstOrder.Arithmetic.consistent_unprovable), [`Arithmetic.complete`](lean:FFL.FirstOrder.Arithmetic.complete) | nonstandard countermodels to $\mathrm{Con}(\mathsf{I}\Sigma_1)$ and $\mathrm{Con}(\mathsf{PA})$ |
| the sequent calculus with restricted comprehension                 | [`TheoryRestrictedComprehension`](lean:FFL.SecondOrder.TheoryRestrictedComprehension)                                                             | the proof calculus of the `Deduction` layer                                                     |

### The language and its semantics

A formula of Foundation's second-order logic has the type
`SecondOrder.Semiformula L Ξ ξ N n`. Here `L` is the language, `Ξ` and `ξ` are the types from
which its free set variables and free number variables are taken, and `N` and `n` count its
bound set variables and bound number variables. The library takes for `L` the language `ℒₒᵣ`
of ordered rings, and for `Ξ` and `ξ` the sets and the numbers of a model `𝔐`. A formula with
parameters from `𝔐` is then a formula whose free variables _are_ sets and numbers of `𝔐`. This
is `Model.SFormula`. Its truth is `Model.SRealize`: Foundation's evaluation in the Henkin
structure `Model.toStruc`, whose set quantifiers range over the sets of the model, `𝔐.sets`.

Treating parameters as free variables keeps the syntax simple. Foundation numbers bound
variables by their position, so a parameter written as a bound variable would have to be
renumbered, for instance each time the formula is put under a quantifier. With parameters as
free variables, connectives and quantifiers need no shifting of variables.

On this syntax the library adds what Foundation does not have: the classes of formulas to which
the schemes are restricted ([`Syntax.Hierarchy`](lean:ReverseMath.Syntax.Hierarchy):
`IsBounded`, `IsArithHier`, `IsAnalHier`). Only the class of arithmetical formulas is
Foundation's own,
[`IsSecondOrderQuantifierFree`](lean:FFL.SecondOrder.Semiformula.IsSecondOrderQuantifierFree).
The levels $\Sigma^0_n$ and $\Pi^0_n$ follow Foundation's first-order hierarchy in allowing
bounded quantifiers anywhere in a formula.

The basic axioms of every system are Foundation's `𝗣𝗔⁻`, the theory of discretely ordered
commutative semirings with a least element, in place of Simpson's list. The first field of
`RCA₀` says so:

```lean decl=ReverseMath.RCA₀
```

Over $\Sigma^0_1$ induction the two lists are equivalent
([`Theories.Basic`](lean:ReverseMath.Theories.Basic) notes this), and `𝗣𝗔⁻` brings
Foundation's algebra with it.

### The first-order bridge

Foundation's arithmetic is about first-order structures: numbers with addition,
multiplication and order, and no sets. A model of $L_2$ contains such a structure, its numbers.
To use Foundation's arithmetic there, a first-order formula must be read as a formula of $L_2$
that means the same.

Foundation provides this reading: it embeds a first-order formula into second-order logic
([`FirstOrder.Semiformula.toSecondOrder`](lean:FFL.FirstOrder.Semiformula.toSecondOrder)). The
library proves, in [`Model.FirstOrder`](lean:ReverseMath.Model.FirstOrder), that the embedding
preserves truth (`Model.realize_toSecondOrder`) and the level in the arithmetical hierarchy
(`Model.isArithHier_toSecondOrder`). The rest of the library relies on two consequences.

**Foundation's definability results carry over.** Suppose Foundation proves a predicate on
numbers $\Sigma_n$- or $\Pi_n$-definable, for instance with its tactic `definability`. Then the
predicate is $\Sigma^0_n$- or $\Pi^0_n$-definable in the model, so comprehension and induction
apply to it:

```lean decl=ReverseMath.Model.Definable.of_firstOrder statement
```

In this way pairing, the projections, the length and entries of a finite sequence, appending to
a sequence, and exponentiation become definable function terms that `rm_definability` can use
(`Model.DefinableFn.pair`, `Model.DefinableFn.lh`, `Model.DefinableFn.znth`,
`Model.DefinableFn.seqCons`, `Model.DefinableFn.exponential`). Each takes one line, from
Foundation's definability lemma for the function.

**The numbers of every model of $\mathsf{RCA}_0$ form a model of $\mathsf{I}\Sigma_1$.**
After the embedding, induction for a first-order $\Sigma_1$ formula is an instance of
$\Sigma^0_1$ induction, which `RCA₀` has. The library records this as an instance:

```lean decl=ReverseMath.RCA₀.models_ISigma1 statement
```

Lean finds this instance whenever a proof has the hypothesis `[RCA₀ 𝔐]`. With it, all of
Foundation's theorems about models of `𝗜𝚺₁` apply to the numbers `𝔐.N`: the pairing function
`⟪x, y⟫`, hereditarily finite sets, finite sequences, exponentiation, and the induction, least
number and bounding principles for first-order formulas. None of this is proved again here.
The same principles for formulas with set parameters are not first-order, so they are the
library's own: they follow from the axioms of `RCA₀`
([`RCA0.Basic`](lean:ReverseMath.RCA0.Basic)).

The bridge also holds for whole theories: by `Model.models_toSecondOrder`, a model satisfies
the embedding of a first-order theory if and only if its first-order part satisfies the theory.

### Finite sequences and trees

Trees and paths use Foundation's coding of finite sequences in models of `𝗜𝚺₁`. `Seq s` says
that the number `s` codes a set of pairs `⟪i, x⟫`, one for each `i < lh s`, and `znth s i` is
its `i`-th entry. A tree is a set of such codes
([`Principles.Trees`](lean:ReverseMath.Principles.Trees)), and weak König's lemma is stated with
them:

```lean decl=ReverseMath.WKL
```

The hypothesis `[𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]` says that the numbers of `𝔐` form a model of `𝗜𝚺₁`; it is
the instance above. Trees need a few facts about sequences that Foundation lacks, such as that
inclusion of sequences is the initial-segment relation
([`Seq.subset_iff`](lean:FFL.FirstOrder.Arithmetic.Seq.subset_iff)). They are proved in
[`Model.Seq`](lean:ReverseMath.Model.Seq), in Foundation's namespace, so that they read like
Foundation's own lemmas.

### Gödel's theorems and nonstandard countermodels

An ω-model is a model whose numbers are the standard natural numbers $\mathbb{N}$; ω-models
differ only in their sets. Some separations cannot be shown with one. Take the sentence
$\mathrm{Con}(\mathsf{I}\Sigma_1)$, which says in arithmetic that $\mathsf{I}\Sigma_1$ is
consistent. It is true in $\mathbb{N}$, so it holds in every ω-model, and no ω-model can show
that $\mathsf{RCA}_0$ does not prove it. The countermodel must have nonstandard numbers, and it comes from
Foundation's metatheorems:

1. Gödel's second incompleteness theorem
   ([`consistent_unprovable`](lean:FFL.FirstOrder.Arithmetic.consistent_unprovable)) says that
   `𝗜𝚺₁` does not prove its own consistency. Foundation's completeness theorem for arithmetic
   ([`Arithmetic.complete`](lean:FFL.FirstOrder.Arithmetic.complete)) turns this into a model
   `M` of `𝗜𝚺₁` in which $\mathrm{Con}(\mathsf{I}\Sigma_1)$ fails
   (`exists_model_not_con`).
2. On `M` the library builds a model of $L_2$ whose sets are the $\Delta_1$-definable subsets of
   `M` ([Simpson2009], §IX.1). This is `Model.ofFirstOrder M`, and it is a model of `RCA₀`
   (`Model.ofFirstOrder_rca₀`). The key lemma of this proof
   (`Model.definable_realize_of_isArithHier`) uses Foundation's first-order definability
   classes, which are closed under bounded quantifiers.

Together they give the separation:

```lean decl=ReverseMath.not_rca₀_entails_con_isigma1 statement
```

The same argument with `𝗣𝗔` in place of `𝗜𝚺₁`, and all definable subsets in place of the
$\Delta_1$-definable ones (`Model.ofFirstOrderArith`), gives `not_aca₀_entails_con_peano`.

A model in which a true consistency statement fails has nonstandard numbers, and the library uses
this for two more separations that no ω-model can show. The definable subsets of a nonstandard model
of $\mathsf{PA}$ give $\mathsf{ACA}_0 \nvdash \mathsf{ACA}_0'$ (`not_aca₀_entails_aca₀Prime`). An
initial segment of a nonstandard model of $\mathsf{RCA}_0$ gives
$\mathsf{RCA}_0^* \nvdash \mathsf{RCA}_0$ (`not_rca₀Star_entails_rca₀`).
[What is proved](/guide/results/#consistency-statements-and-induction-nonstandard-models) describes
these models.

Other results lean on Foundation in the same way. That $\Sigma^0_1$ formulas over computable
sets define computably enumerable relations uses Foundation's representability theorem
([`sigma1_re`](lean:FFL.FirstOrder.Arithmetic.sigma1_re)). That the arithmetical sets fail
$\mathsf{ATR}_0$ uses its satisfaction predicate for prenex formulas
([`PrenexSatisfied`](lean:FFL.FirstOrder.Arithmetic.Bootstrapping.PrenexSatisfied)).

### Proofs from axioms

Everywhere else in the library, a proof in $\mathsf{RCA}_0$ is a Lean proof about all models
of `RCA₀`. The `Deduction` layer adds the syntactic side:
it states $\mathsf{RCA}_0$ and $\mathsf{ACA}_0$ as sets of $L_2$ sentences
([`Deduction.rca₀`](lean:ReverseMath.Deduction.rca₀)), proves that these have the same models
as the classes `RCA₀` and `ACA₀` (`rca₀_iff_models_rca₀`, `aca₀_iff_models_aca₀`), and gives
them a proof calculus from Foundation.

Foundation's sequent calculus cannot be used as it is, because it has comprehension in the
logic: a set quantifier may be instantiated by any formula. So the calculus is sound only for
models of full second-order arithmetic. Foundation also provides the calculus with
comprehension restricted to a class of formulas
([`TheoryRestrictedComprehension`](lean:FFL.SecondOrder.TheoryRestrictedComprehension)). The
library restricts it to bounded formulas (`Deduction.rca₀Calculus`), and proves the restricted
calculus sound for Henkin structures that satisfy comprehension for the class (`sound_proof`).
From this it obtains `Deduction.rca₀_sound`: what the calculus derives from the axioms of
$\mathsf{RCA}_0$ holds in every model of `RCA₀`. Finally, `Deduction.aca₀_iff_z₂` relates the
library's `ACA₀` to Foundation's `𝗭₂` and `𝗔𝗖𝗔₀`.

## What is built here

| part                                                                                                                 | modules                                                                                                                                               |
| -------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------- |
| formula classes of $L_2$                                                                                             | [`Syntax.Hierarchy`](lean:ReverseMath.Syntax.Hierarchy)                                                                                               |
| semantics of substitution for second-order formulas                                                                  | [`Model.Substitution`](lean:ReverseMath.Model.Substitution)                                                                                           |
| `Model`, definability with parameters (`Model.Definable`, `Model.DefinableFamily`), and the tactic `rm_definability` | [`Model.Basic`](lean:ReverseMath.Model.Basic), [`Meta.Definability`](lean:ReverseMath.Meta.Definability), and the other modules of the folder `Model` |
| truth and level agreement of the first-order embedding                                                               | [`Model.FirstOrder`](lean:ReverseMath.Model.FirstOrder)                                                                                               |
| the schemes, the subsystems and `⊨ₛ`                                                                                 | [`Theories.Basic`](lean:ReverseMath.Theories.Basic) and the folder `Theories`                                                                         |
| number systems, metric spaces, countable algebra, principles, reversals                                              | the folders `Numbers`, `Metric`, `Algebra` and `Principles`                                                                                           |
| ω-models and nonstandard models                                                                                      | the folders `OmegaModel` and `NonstandardModel`                                                                                                       |
| the axiom systems as sentences, soundness of restricted comprehension for Henkin structures                          | the folder `Deduction`                                                                                                                                |

## How the dependency is pinned and cached

Foundation has no release tags, so `lakefile.toml` requires it at a fixed commit:

```toml
[[require]]
name = "Foundation"
git = "https://github.com/FormalizedFormalLogic/Foundation"
rev = "<commit>"
```

Mathlib and the Lean toolchain are whatever that commit of Foundation uses, and
`lake-manifest.json` records the exact versions of all of them. To move to a newer Foundation,
edit `rev`, then run `lake update Foundation` (which rewrites `lake-manifest.json` and
`lean-toolchain`), `cache` and `lake build`.

Foundation runs its own Lake cache service, `cache.formalizedformallogic.org`, which serves
Foundation already compiled. The file `lake-cache.toml` names this service. The shell command
`cache`, and CI, download Foundation's build artifacts from it, next to Mathlib's from Mathlib's
cache. Depending on Foundation therefore costs a download, not hours of compilation.

## Why a separate library

The library depends on Foundation; it is neither part of Foundation nor a fork of it. The design
document gives these reasons:

- **For depending on Foundation.** Its second-order syntax and semantics are the language
  reverse mathematics needs, and statements written with them can be read by Foundation's tools.
  Its first-order arithmetic is the hardest part of any reverse-mathematics library: coding
  inside nonstandard models, $\mathsf{B}\Sigma_1$, least number principles, representability.
  Through the bridge it is reused rather than rebuilt.
- **Against developing inside Foundation.** Foundation's second-order layer is young and still
  changing, and a reverse-mathematics library has to change its own interface quickly. It is
  also a different product. Foundation is a library _about_ logics, while the mathematics done
  _inside_ subsystems (codings of reals, the catalogue of principles, Ramsey-type theorems,
  ω-model constructions) has a different audience and pace. Foundation's review process suits
  a stable core and slows exploratory design.
- **Against a fork.** Every piece of the library adds to Foundation and changes none of it. A
  fork would carry all of Foundation, of which second-order logic is a small part, and make this
  project responsible for merging changes from a fast-moving repository. Users would have to use
  the fork in place of Foundation rather than next to it.

A fork is the right tool only for a change to Foundation itself. The likely one is completeness
of the second-order calculus, which would turn `⊨ₛ` into provability. Such a change would go on
a branch of a fork, with `lakefile.toml` pointing at that branch until the pull request is
merged.

## What could go upstream

Some pieces are general second-order logic rather than reverse mathematics, and are candidates
for Foundation once they are stable:

- the formula classes of [`Syntax.Hierarchy`](lean:ReverseMath.Syntax.Hierarchy);
- the semantics of substitution and the first-order/second-order truth agreement
  ([`Model.Substitution`](lean:ReverseMath.Model.Substitution),
  [`Model.FirstOrder`](lean:ReverseMath.Model.FirstOrder));
- soundness of the sequent calculus with restricted comprehension for Henkin structures
  ([`Deduction.Soundness`](lean:ReverseMath.Deduction.Soundness));
- the systems $\mathsf{RCA}_0$, $\mathsf{WKL}_0$, $\mathsf{ATR}_0$ and
  $\Pi^1_1\text{-}\mathsf{CA}_0$, next to Foundation's `𝗔𝗖𝗔₀`;
- the lemmas about finite sequences in [`Model.Seq`](lean:ReverseMath.Model.Seq), the first
  candidates: they state facts about Foundation's coding only, and already live in Foundation's
  namespace.

Foundation's [issue #483](https://github.com/FormalizedFormalLogic/Foundation/issues/483) ("Add
Z₂ and ACA₀") shows interest in second-order arithmetic, but states no plan for reverse
mathematics. So upstreaming starts with a conversation with Foundation's maintainers. If they
want reverse mathematics in Foundation, the modules move there and this repository becomes the
fork.
