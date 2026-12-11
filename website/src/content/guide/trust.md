---

title: Why the results mean what they say
summary: What Lean's kernel guarantees about the library's theorems, what it cannot guarantee, how the library connects its definitions to Simpson's systems, and what a reader should check by hand.
order: 4
---

Every theorem of the library is checked by Lean's kernel, the small program that checks every
proof, and uses only Lean's three standard axioms. That settles that the proofs are correct. It
does not settle that the statements say what the literature means by them: that `RCA₀` is
Simpson's $\mathsf{RCA}_0$, or that `T ⊨ₛ P` is "`T` proves `P`". The library addresses this
second question: it follows [Simpson2009] closely, it documents each deviation,
it proves that two formalizations of $\mathsf{RCA}_0$ and of $\mathsf{ACA}_0$ agree,
and it leaves a short list of definitions for humans to read.

| question                                    | answered by                                                        |
| ------------------------------------------- | ------------------------------------------------------------------ |
| Are the proofs correct?                     | Lean's kernel                                                      |
| Do they use only accepted axioms?           | `#print axioms` in the tests                                       |
| Do the definitions mean what Simpson means? | reading them; the library's cross-checks below help                |
| Does `T ⊨ₛ P` mean that `T` proves `P`?     | yes for $L_2$ statements, by completeness, which is not formalized |

## The trusted base

A result of the library rests on the following.

- **Lean's kernel.** The kernel checks every proof term against the definitions it uses
  ([from what you type to what the kernel checks](/guide/embedding/)). Tactics, including the
  library's own `rm_definability`, only produce terms and need not be trusted.
- **Three axioms.** Lean's standard axioms are `propext` (equivalent propositions are equal),
  `Classical.choice` (the axiom of choice) and `Quot.sound` (elements related by the relation of a
  quotient are equal in it); with them the metatheory is classical. `ReverseMathTest.lean` runs
  `#print axioms` on each headline result of the [landing page](lean:ReverseMath), including the
  faithfulness and soundness theorems below, and fails if any other axiom appears.
- **No gaps.** The library declares no axioms of its own. It contains no `sorry` (an admitted
  gap, which `#print axioms` would show as `sorryAx`) and no `native_decide` (which trusts
  compiled code and would show as an extra axiom).
- **Foundation and Mathlib.** Statements use some of their definitions: Foundation's syntax and
  Tarski semantics of formulas, its $\mathsf{PA}^-$ and $\mathsf{I}\Sigma_1$, Mathlib's sets and
  computable predicates. These are part of what a statement means, just as the library's own
  definitions are.

The theorems are proved in Lean's type theory, a metatheory far stronger than
$\mathsf{Z}_2$. This does not affect what they say: a theorem about every model of
$\mathsf{RCA}_0$ is a fact about those models, however strong the argument that proves it.

## What Lean cannot check

Lean checks that a proof proves its statement, not that the statement is the intended one.
Suppose `RCA₀` had been defined with $\Sigma^0_2$ induction by mistake. Lean would check proofs
about that stronger system just as well, and a theorem named `RCA₀.kl_iff_aca` would be about
the wrong system. So the meaning of a result rests on its statement and on the definitions the
statement uses.

## How the library addresses it

### Definitions follow Simpson

The definitions of the systems, schemes, principles and formula classes follow [Simpson2009],
and their docstrings cite the sections they formalize. Each system is a typeclass, a Lean
structure on models whose fields are Simpson's axiom schemes. The formula classes in the
schemes are expressed by [`Model.Definable`](lean:ReverseMath.Model.Definable). For example,
$\Delta^0_1$ comprehension:

```lean decl=ReverseMath.Model.DeltaComprehensionScheme
```

### Deviations are documented

Where a definition differs from the book, its docstring says so, and says why the difference is
harmless or where it matters:

| deviation                                                                                                               | where documented                                                                                                     | effect                                                                                                                                                                                                                                                                                                |
| ----------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| Generalized arithmetical hierarchy: bounded quantifiers anywhere, as in [HajekPudlak1993]                               | [`Syntax.Hierarchy`](lean:ReverseMath.Syntax.Hierarchy), [`Theories.Induction`](lean:ReverseMath.Theories.Induction) | none at level 1: `rca₀_iff_strictRCA₀` proves that the library's $\mathsf{RCA}_0$ has the same models as Simpson's with strict classes ([`StrictRCA₀`](lean:ReverseMath.StrictRCA₀)). At level $\geq 2$ the generalized classes are larger over $\mathsf{RCA}_0$ unless $\mathsf{B}\Sigma^0_n$ holds. |
| The collection of sets may be empty                                                                                     | [`Model`](lean:ReverseMath.Model)                                                                                    | none for any theory containing $\Delta^0_1$ comprehension, which puts $\emptyset$ in `𝔐.sets` (`RCA₀.empty_mem`)                                                                                                                                                                                      |
| `⊨ₛ` quantifies over models in Lean's lowest universe, `Model.{0}`                                                      | [`Entails`](lean:ReverseMath.Entails), [`Theories.Basic`](lean:ReverseMath.Theories.Basic)                           | countable models suffice, by the downward Löwenheim–Skolem theorem (not formalized); theorems stated with `[RCA₀ 𝔐]` hold for models in every universe                                                                                                                                                |
| Basic axioms are Foundation's $\mathsf{PA}^-$                                                                           | [`Theories.Basic`](lean:ReverseMath.Theories.Basic)                                                                  | equivalent to Simpson's basic axioms over $\Sigma^0_1$ induction                                                                                                                                                                                                                                      |
| `ACA₀` extends `RCA₀` instead of adding set induction to the basic axioms                                               | [`Theories.Basic`](lean:ReverseMath.Theories.Basic)                                                                  | the same models                                                                                                                                                                                                                                                                                       |
| Coded β-models are defined from outside the model, by all arithmetical conditions, not inside it by a universal formula | [`Principles.BetaModel`](lean:ReverseMath.Principles.BetaModel)                                                      | a [β-submodel](lean:ReverseMath.Model.IsBetaSubmodel) of a model of $\mathsf{ATR}_0$ is proved to satisfy $\mathsf{ATR}_0$; Simpson proves in $\mathsf{ACA}_0$ that coded β-models do                                                                                                                 |
| Column $i + 1$ of the $\omega$-jump is the jump of column $i$, not of all earlier columns together                      | [`Principles.IteratedJump`](lean:ReverseMath.Principles.IteratedJump)                                                | over $\mathsf{ACA}_0$ each version can be computed from the other, so $\mathsf{ACA}_0^+$ is the same system; not formalized                                                                                                                                                                           |
| Paths through trees are sets, not functions                                                                             | [`Principles.WKL`](lean:ReverseMath.Principles.WKL)                                                                  | equivalent over $\mathsf{RCA}_0$: `RCA₀.wkl_iff_wklFun`                                                                                                                                                                                                                                               |

### The axiom systems a second time, as sets of sentences

The typeclasses state each scheme once, quantifying over definable predicates. Textbooks
instead present a system as a set of sentences of $L_2$: the universal closures of all
instances of its schemes. [`Deduction.Axioms`](lean:ReverseMath.Deduction.Axioms) defines
$\mathsf{RCA}_0$ and $\mathsf{ACA}_0$ in this second way too, in Foundation's syntax
(`Deduction.rca₀`, `Deduction.aca₀`). Two theorems prove that the two formalizations have the
same models; they are called the _faithfulness theorems_:

```lean decl=ReverseMath.rca₀_iff_models_rca₀ statement
```

```lean decl=ReverseMath.aca₀_iff_models_aca₀ statement
```

This is a cross-check. Suppose one of the two formalizations had a mistake, for instance in how
parameters enter a scheme. Then these theorems would be false, unless the same mistake had been
made in the other one as well. The cross-check has limits:

- Both formalizations use the same formula classes (`FormulaClass.Mem`), so it does not cover
  [`Syntax.Hierarchy`](lean:ReverseMath.Syntax.Hierarchy).
- The other systems, such as $\mathsf{WKL}_0$ and $\mathsf{ATR}_0$, are not given as sets of
  sentences.

A further theorem compares with a third formalization. Foundation has its own `𝗔𝗖𝗔₀`, whose
arithmetical comprehension is part of its logic, and `Deduction.aca₀_iff_z₂` shows that it has
the same models as `ACA₀`.

### A sound proof calculus

[`Deduction.Calculus`](lean:ReverseMath.Deduction.Calculus) equips these sentences with a proof
calculus: Foundation's second-order sequent calculus, a formal system of derivations, with its
comprehension rule restricted to bounded formulas (`𝗥𝗖𝗔₀`, `Deduction.rca₀Calculus`). The
unrestricted rule would be sound only for models of full $\mathsf{Z}_2$. _Soundness_ says that
whatever `𝗥𝗖𝗔₀` derives holds in every model of $\mathsf{RCA}_0$ (in Lean's lowest universe):

```lean decl=ReverseMath.Deduction.rca₀_sound statement
```

`Deduction.aca₀_sound` is the same for $\mathsf{ACA}_0$. Together with a countermodel,
soundness gives a result about the calculus itself:
`Deduction.rca₀_not_proves_haltingComprehension` shows that `𝗥𝗖𝗔₀` does not derive
$\Sigma^0_1$ comprehension for the halting set. The reason is that the computable sets
([`Model.REC`](lean:ReverseMath.Model.REC)) form a model of $\mathsf{RCA}_0$ that does not
contain the halting set, and by soundness `𝗥𝗖𝗔₀` derives nothing that fails in a model of
$\mathsf{RCA}_0$.

### `⊨ₛ` versus `⊢`

`T ⊨ₛ P` ([`Entails`](lean:ReverseMath.Entails)) says that every model of `T` has the
property `P`:

```lean decl=ReverseMath.Entails
```

A reverse mathematician reads results as provability, `T ⊢ P`. `T ⊨ₛ P` means provability
under two conditions:

- **`P` must have a meaning in $L_2$.** `P` is any Lean property of models, so it may use
  notions with no $L_2$ meaning. An example is Lean's `Set.Finite`, which in a nonstandard model
  differs from Simpson's "finite" (bounded). When `T` and `P` are the meanings of an $L_2$
  theory and an $L_2$ sentence or scheme, `T ⊨ₛ P` is semantic consequence in Henkin semantics,
  the semantics in which set quantifiers range over the sets of the model.
- **Completeness is not formalized.** Gödel's completeness theorem for Henkin semantics turns
  semantic consequence into provability. The library proves soundness, so derivability in the
  calculus implies `⊨ₛ`. The converse, completeness of the calculus, is on the
  [roadmap](https://github.com/flgrubm/revmat/blob/main/DESIGN.md#8-roadmap).

So a positive result `T ⊨ₛ P` is a formal proof that `P` holds in every model of `T` in
Lean's lowest universe, and a theorem stated with `[RCA₀ 𝔐]` is a formal proof that it holds in
every model of $\mathsf{RCA}_0$. That the system proves `P` follows by completeness, outside
Lean.

### Separations need none of this

A separation `¬(T ⊨ₛ P)` is proved by exhibiting a model of `T` in which `P` fails
(`not_entails_of_model`). The model is a concrete Lean object of one of two kinds:

- an _ω-model_, whose numbers are the standard natural numbers, such as
  [`Model.REC`](lean:ReverseMath.Model.REC);
- a nonstandard model, such as `Model.ofFirstOrder M`. Its numbers are a first-order model `M`, which
  is obtained from Gödel's second incompleteness theorem and the completeness theorem for first-order
  arithmetic, both formalized in Foundation (`exists_model_not_con`). The countermodel to
  $\mathsf{RCA}_0^* \vdash \mathsf{RCA}_0$ is an initial segment of such a model.

No unformalized theorem is involved: a separation means exactly that `T` has a model failing
`P`, for the library's definitions of `T` and `P`. When `P` is the meaning of an $L_2$
sentence, soundness turns the countermodel into non-derivability, as
`Deduction.rca₀_not_proves_haltingComprehension` does for one sentence.

### Review of the definitions

The kernel checks the proofs, but not the definitions. The definitions of models, formula
classes, $\mathsf{RCA}_0$, $\mathsf{ACA}_0$ and $\mathsf{WKL}_0$, and those of $\mathsf{ATR}_0$
and the choice schemes, were compared with [Simpson2009] by a review independent of their author
([DESIGN.md, §7](https://github.com/flgrubm/revmat/blob/main/DESIGN.md#7-development-process-and-trust)).

### Tests

`lake test` builds `ReverseMathTest.lean`, which checks:

- the axioms of each headline result, as above;
- that `rm_definability` proves a catalogue of definability goals, and that its error messages
  on goals it cannot prove stay as recorded;
- that the toolkits for $\mathsf{RCA}_0$, $\mathsf{ACA}_0$, well-orderings and
  $\mathsf{ATR}_0$, the tutorial and the README's examples elaborate;
- that each module imports only modules of its own or a lower layer;
- that every theorem has a docstring (`lake lint` checks definitions).

The tests keep the interface working. They do not check meaning: that is the reader's part.

## What to check by hand

To trust a result, a reader reads its statement and the definitions it uses, not its proof.
For the headline results these are:

| module                                                                                                                                                                                                                                                            | what to check                                                                                                                                                                              |
| ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| [`Model.Basic`](lean:ReverseMath.Model.Basic)                                                                                                                                                                                                                     | `Model`: a structure for $L_2$ with numbers and a collection of sets                                                                                                                       |
| [`Syntax.Hierarchy`](lean:ReverseMath.Syntax.Hierarchy)                                                                                                                                                                                                           | the formula classes: bounded, $\Sigma^0_n$, $\Pi^0_n$, $\Sigma^1_n$, $\Pi^1_n$                                                                                                             |
| [`Model.Definable`](lean:module:ReverseMath.Model.Definable)                                                                                                                                                                                                      | `Model.Definable`: definability by a formula of a class, with parameters                                                                                                                   |
| [`Theories.Basic`](lean:ReverseMath.Theories.Basic)                                                                                                                                                                                                               | the schemes, `RCA₀`, `ACA₀`, `Pi11CA₀`, `Z₂`, `Entails`                                                                                                                                    |
| [`Principles.WKL`](lean:ReverseMath.Principles.WKL), [`Principles.IteratedJump`](lean:ReverseMath.Principles.IteratedJump), [`Principles.ATR`](lean:ReverseMath.Principles.ATR), [`Principles.Choice`](lean:ReverseMath.Principles.Choice)                        | `WKL₀`, `ACA₀Prime`, `ACA₀Plus`, `ATR₀`, `Sigma1AC₀`, `Sigma1DC₀`, with their codings of trees, iterated jumps and well-orderings                                                          |
| [`Numbers.Real`](lean:ReverseMath.Numbers.Real), [`Metric.Space`](lean:ReverseMath.Metric.Space), [`Metric.OpenSet`](lean:ReverseMath.Metric.OpenSet), [`Metric.Function`](lean:ReverseMath.Metric.Function), [`Metric.Compact`](lean:ReverseMath.Metric.Compact) | for a theorem of analysis: how reals, complete separable metric spaces, open sets, continuous functions and compactness are coded                                                          |
| [`Algebra.Group`](lean:ReverseMath.Algebra.Group), [`Algebra.Ring`](lean:ReverseMath.Algebra.Ring), [`Algebra.VectorSpace`](lean:ReverseMath.Algebra.VectorSpace)                                                                                                 | for a theorem of algebra: how countable groups, rings, fields and vector spaces are coded                                                                                                  |
| the module of the principle                                                                                                                                                                                                                                       | for a reversal, the definition of the principle, such as `KL` or `Sigma01Det`                                                                                                              |
| [`OmegaModel.Computable`](lean:ReverseMath.OmegaModel.Computable) and the other modules of countermodels                                                                                                                                                          | for a result about a particular model, such as `Model.recSets_eq_sInter_rca₀`, the definition of the model; a separation needs no such check, since any model of `T` failing `P` proves it |

[What is proved](/guide/results/) lists the results with their Lean names and their places in the
literature.

## What is not claimed

- Completeness of the proof calculus is not formalized, so no theorem of the library says that
  `⊨ₛ` coincides with derivability.
- The faithfulness theorems cover $\mathsf{RCA}_0$ and $\mathsf{ACA}_0$ only.
- That the definitions match Simpson's rests on reading and review, not on a machine check.
