---

title: How the library is set up
summary: The layers of modules and why they come in this order, where to start reading, how to read the name of a theorem, what the checks guarantee, and how to build the library.
order: 1
---

This page is a map of the library: how its modules are arranged and why, where to start
reading, how to read a theorem's name and statement, what the automatic checks guarantee, and
how to build the library.

The library is written on top of Foundation, a Lean library of formalized logic
([Building on Foundation](/guide/foundation/) says what it takes from there). Every result is
checked by Lean, the library contains no `sorry` (Lean's placeholder for a missing proof), and a
test run checks that the headline results use only Lean's standard axioms. In Lean's terms the
library is the package `reverse_math`, which holds two libraries: `ReverseMath`, the
mathematics, and `ReverseMathTest`, the tests.

## The layers

A Lean file, called a module, can use only what the modules it imports provide. The library
groups its modules into folders and the folders into numbered layers, and allows a module to
import only modules of its own layer or of a lower one. The test run checks this for every
import of the library. The layers follow the order of a textbook: the language, then its
structures, then the axiom systems, then mathematics inside them, then countermodels, then
proof theory.

```figure layers
```

| layer | folders                                         | what they hold                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                 |
| ----- | ----------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| 0     | `Syntax`                                        | classes of formulas of the language $L_2$ of second-order arithmetic, on Foundation's second-order formulas: bounded, $\Sigma^0_n$, $\Pi^0_n$, arithmetical, $\Sigma^1_n$, $\Pi^1_n$ ([`Syntax.Hierarchy`](lean:ReverseMath.Syntax.Hierarchy))                                                                                                                                                                                                                                                                                                                                                                 |
| 1     | `Model`, `Meta`                                 | structures for $L_2$ (`Model`: numbers `𝔐.N`, sets `𝔐.sets`), definability with parameters (`Model.Definable`), the bridge to first-order arithmetic, finite sequences, definable functions; in `Meta`, the tactic [`rm_definability`](lean:ReverseMath.Meta.Definability) that proves definability side conditions                                                                                                                                                                                                                                                                                            |
| 2     | `Theories`                                      | the axiom schemes and the systems $\mathsf{RCA}_0$, $\mathsf{ACA}_0$, $\Pi^1_1\text{-}\mathsf{CA}_0$, $\mathsf{Z}_2$ as classes of models; semantic consequence `⊨ₛ`; fragments of induction and bounding; $\mathsf{RCA}_0^*$                                                                                                                                                                                                                                                                                                                                                                                  |
| 3     | `RCA0`                                          | the toolkit for proofs in $\mathsf{RCA}_0$: comprehension, induction, least number principles, bounding, functions and primitive recursion, the $\Sigma^0_1$ normal form                                                                                                                                                                                                                                                                                                                                                                                                                                       |
| 4     | `Numbers`, `Metric`, `Algebra`, `Principles`    | integers, rationals and reals (`Numbers`), complete separable metric spaces, open sets and continuous functions (`Metric`), and countable abelian groups, commutative rings, fields and vector spaces (`Algebra`), coded in a model of $\mathsf{RCA}_0$; the set-existence principles (weak König's lemma, König's lemma, $\mathsf{ATR}$, choice, determinacy, Ramsey's theorem, well-ordering principles, …), the systems built from them ($\mathsf{WKL}_0$, $\mathsf{ACA}_0'$, $\mathsf{ACA}_0^+$, $\mathsf{ATR}_0$, $\Sigma^1_k\text{-}\mathsf{AC}_0$, $\Sigma^1_k\text{-}\mathsf{DC}_0$) and the reversals |
| 5     | `OmegaModel`, `NonstandardModel`                | countermodels: ω-models such as `REC`, `ARITH` and β-models, and models with nonstandard numbers, built from a first-order model or cut out of a larger model                                                                                                                                                                                                                                                                                                                                                                                                                                                  |
| 6     | `Deduction`                                     | the axiom systems as sets of sentences, a proof calculus for them, its soundness, and a non-derivability result                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                |
| 7     | [`Theories.Zoo`](lean:ReverseMath.Theories.Zoo) | every implication and separation between the systems, with its countermodel                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                    |
| 8     | `Examples`                                      | the tutorial                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                                   |

Each layer comes where it does because it uses the layers below it:

- **Syntax before models.** Comprehension and induction are stated for classes of formulas,
  such as the $\Sigma^0_1$ formulas. Whether a formula belongs to a class depends on the formula
  alone, not on any model, so the classes come first.
- **`Model` and `Meta` share a layer.** The tactic
  [`Meta.Definability`](lean:ReverseMath.Meta.Definability) works on goals about
  `Model.Definable`, so it imports [`Model.Definable`](lean:module:ReverseMath.Model.Definable). In the
  other direction, `Model.Definable` registers its lemmas as rules of the tactic with an
  attribute declared in [`Meta.Rules`](lean:ReverseMath.Meta.Rules); Lean requires an attribute
  to be declared in a module imported before the modules that use it. So `Meta.Rules` lies below
  `Model.Definable` and the tactic above it, and neither folder can be a layer below the other.
- **Theories before the toolkit.** `RCA₀` is a typeclass on models whose fields are the axiom
  schemes. The toolkit in `RCA0` derives from these fields the
  forms of the axioms that proofs use, such as `RCA₀.setOf_mem` for $\Delta^0_1$ comprehension.
- **Principles above the toolkit.** A principle such as `KL` (König's lemma) is a property of a
  model. A reversal is a proof in $\mathsf{RCA}_0$, so it needs the toolkit. The number systems,
  metric spaces, continuous functions and countable algebraic structures are coded inside a model
  of $\mathsf{RCA}_0$ with the same toolkit, so they share the layer.
- **Countermodels above the principles.** To show that a model fails a principle, the principle
  must already be stated.
- **The zoo on top.** [`Theories.Zoo`](lean:ReverseMath.Theories.Zoo) collects the results of
  the layers below it into tables. It lives in the folder `Theories` because of its subject, but
  the layer check places it above everything except the examples.

### One theme per file

A file states its main results and holds the lemmas they need. A general lemma goes to the
lowest file where it makes sense, not into the file that first needed it, and long files are
split along mathematical themes. For example, [`Principles.KL`](lean:ReverseMath.Principles.KL)
holds König's lemma and its reversal; [`Principles.Trees`](lean:ReverseMath.Principles.Trees)
holds the trees and paths that König's lemma, weak König's lemma and Ramsey's theorem share; and
[`OmegaModel.Computable`](lean:ReverseMath.OmegaModel.Computable) holds the ω-model `REC` of the
computable sets.

Every file starts with a module docstring in Mathlib's outline: what the file contains, its main
definitions and results, implementation notes, and its reference in the literature, usually a
section of [Simpson2009]. The module docstring heads the module's page in the API
documentation.

## Where to start reading

| entry point                                                                                                  | for                                                                                                                                      |
| ------------------------------------------------------------------------------------------------------------ | ---------------------------------------------------------------------------------------------------------------------------------------- |
| [What is proved](/guide/results/), on this site                                                              | the results by theme, with short explanations of the notions involved                                                                    |
| the [worked examples](/examples/), on this site                                                              | single results in depth, with the paper proof beside the Lean proof                                                                      |
| the landing module [`ReverseMath`](lean:ReverseMath)                                                         | the systems, how to read a statement, the headline results with their Lean names and their places in [Simpson2009], a map of all modules |
| [`Examples.Tutorial`](lean:ReverseMath.Examples.Tutorial)                                                    | readers who know Simpson's book but not Lean: the notation, proofs next to their paper versions, and a template for stating a reversal   |
| [`Theories.Zoo`](lean:ReverseMath.Theories.Zoo)                                                              | the complete tables of implications and separations between the systems                                                                  |
| [`Theories.Basic`](lean:ReverseMath.Theories.Basic), [`Syntax.Hierarchy`](lean:ReverseMath.Syntax.Hierarchy) | the definitions a reader must trust: the schemes, the systems, the formula classes                                                       |

The landing module imports every module of the library, so `import ReverseMath` makes all of
it available. The tutorial is a second root of the library in `lakefile.toml`, so it is built
and documented together with the library. The test file imports it, so a change that breaks
the tutorial fails the tests.

## Reading a statement

Each system is a typeclass on models: a property of a model that Lean looks up by itself when a
proof needs it. A hypothesis in square brackets, `[RCA₀ 𝔐]`, says that the model `𝔐` satisfies
$\mathsf{RCA}_0$. A proof under this hypothesis is a proof in $\mathsf{RCA}_0$: it holds in
every model of $\mathsf{RCA}_0$, including models with nonstandard numbers. A reversal is
therefore a Lean `↔` under this hypothesis. König's lemma is equivalent to arithmetical
comprehension over $\mathsf{RCA}_0$:

```lean decl=ReverseMath.RCA₀.kl_iff_aca statement
```

The Lean names of the systems are `RCA₀`, `WKL₀`, `ACA₀`, `ATR₀`, `Pi11CA₀` for
$\Pi^1_1\text{-}\mathsf{CA}_0$, `Z₂`, `RCA₀Star` for $\mathsf{RCA}_0^*$, `ACA₀Prime` and `ACA₀Plus`
for $\mathsf{ACA}_0'$ and $\mathsf{ACA}_0^+$, and `Sigma1AC₀ k`, `Sigma1DC₀ k` for
$\Sigma^1_k\text{-}\mathsf{AC}_0$ and $\Sigma^1_k\text{-}\mathsf{DC}_0$. The principles they add
are properties of a model as well: `ACA 𝔐`, `WKL 𝔐`, `KL 𝔐`, `ATR 𝔐`.
[The subsystems](/guide/systems/) gives their axioms.

A theorem under `[RCA₀ 𝔐]` holds for an arbitrary model, but it is not one proposition that can
be negated. A separation needs the statement "every model of `T` satisfies `P`" itself. This is
semantic consequence, `T ⊨ₛ P` ([`Entails`](lean:ReverseMath.Entails)). A separation is its
negation, and it is proved by exhibiting a countermodel. Weak König's lemma does not follow from $\mathsf{RCA}_0$:

```lean decl=ReverseMath.not_rca₀_entails_wkl₀ statement
```

`T ⊨ₛ P` is meant as "`T` proves `P`". The two agree by Gödel's completeness theorem for Henkin
semantics when `T` and `P` have a meaning in $L_2$. The completeness theorem is not formalized,
and [`Theories.Basic`](lean:ReverseMath.Theories.Basic) states this proviso.

Names follow Mathlib's conventions: a theorem is named after its conclusion in `snake_case`,
with `_of_` before its hypotheses. On top of these, the library has the following rules:

| form of the name                   | meaning                                                       | example                                                                                                                                        |
| ---------------------------------- | ------------------------------------------------------------- | ---------------------------------------------------------------------------------------------------------------------------------------------- |
| `T.name`                           | a theorem that holds over the system `T`, stated with `[T 𝔐]` | `RCA₀.kl_iff_aca`: König's lemma is equivalent to $\mathsf{ACA}$ over $\mathsf{RCA}_0$; `ACA₀.wkl`: $\mathsf{ACA}_0$ proves weak König's lemma |
| `<system>_entails_<principle>`     | `T ⊨ₛ P`                                                      | `Zoo.aca₀_entails_wkl₀`: $\mathsf{ACA}_0$ proves $\mathsf{WKL}_0$                                                                              |
| `not_<system>_entails_<principle>` | `¬(T ⊨ₛ P)`, a separation                                     | `not_rca₀_entails_wkl₀`, `not_wkl₀_entails_aca`                                                                                                |
| `Model.name`                       | a fact about models, or a particular model                    | `Model.REC`, `Model.not_atr₀_arith`                                                                                                            |

Comprehension and induction apply only to formulas of a given class, so a theorem built on them
needs a side condition, for instance that a formula is $\Sigma^0_1$. Such side conditions are
arguments with a default value: where the theorem is used, Lean fills them in by running the
tactic `rm_definability`. So they appear in the statement, as in `RCA₀.setOf_mem`, but not where
the theorem is used.

## What the checks guarantee

Three commands check the library; CI runs all three on every push and pull request.

| command      | checks                                                                                                                                                                                                                                                                                                                                                                                                |
| ------------ | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| `lake build` | Lean checks every proof of the library. Mathlib's standard linters are on, so style problems show up as warnings, and the project keeps the build free of them.                                                                                                                                                                                                                                       |
| `lake test`  | builds the test file `ReverseMathTest.lean`. It checks that each module imports only modules of its own or a lower layer; that the tactic, the toolkits, the tutorial and the examples of the README elaborate; with `#print axioms`, that each headline result of the landing page depends only on `propext`, `Classical.choice` and `Quot.sound`; and that every theorem and lemma has a docstring. |
| `lake lint`  | every definition has a docstring, and the other linters of Batteries and Mathlib pass                                                                                                                                                                                                                                                                                                                 |

What Lean cannot check is that a definition means what it should. The definitions of the
systems, the principles and the formula classes follow [Simpson2009], and each docstring names
the result it formalizes and says where the definition departs from the book. To trust a
result, a reader reads its statement and these definitions; the proofs need no reading.
[Why the results mean what they say](/guide/trust/) goes into this.

## Building and using the library

The repository has a Nix development shell, which provides elan (the installer of Lean
toolchains) and a few commands of its own. [direnv](https://direnv.net/) enters the shell
automatically after a one-time `direnv allow`; without direnv, `nix develop` enters it. Then:

```sh
cache        # download Mathlib's and Foundation's build artifacts (first thing after cloning)
lake build   # the library
lake test    # the test file
lake lint    # the linters
check        # lake build, test, lint, then nix flake check
docs         # the API documentation, into .lake/build/doc
```

`menu` lists the shell's commands. Compiling Mathlib and Foundation would take hours, so
`cache` downloads them already compiled; only the library itself is compiled. Without Nix,
install elan and run the two commands that `cache` runs, as CI does: `lake exe cache get` for
Mathlib, and for Foundation

```sh
LAKE_CONFIG=lake-cache.toml lake cache get --service ffl --max-revs=100 \
  --repo FormalizedFormalLogic/Foundation --package Foundation
```

Editors start Lean's language server through `lake serve`; run `cache` and `lake build` before
opening a file. A file that uses the library starts as the README's examples do:

```lean
import ReverseMath

open ReverseMath FFL FFL.FirstOrder.Arithmetic

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

example : KL 𝔐 ↔ ACA 𝔐 := RCA₀.kl_iff_aca
example : ¬(WKL₀ ⊨ₛ ACA) := not_wkl₀_entails_aca
```

### From another Lake project

Lake, Lean's build tool, can require the package from Git like any other:

```toml
[[require]]
name = "reverse_math"
git = "https://github.com/flgrubm/revmat"
rev = "<commit>"
```

`rev` names a commit of the repository. The project must use the same Lean toolchain (copy
`lean-toolchain`) and fetch the caches as above, with a copy of `lake-cache.toml` for
Foundation's cache. No build artifacts of the library itself are published, so Lake compiles
it. CI does not test this use.
