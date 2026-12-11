---

title: The subsystems
summary: The subsystems of second-order arithmetic that the library defines, how their axioms are stated in Lean, and how the library proves one system stronger than another.
order: 5
---

Reverse mathematics measures a theorem by the weakest subsystem of second-order arithmetic
$\mathsf{Z}_2$ that proves it. To formalize this, each subsystem has to be a definition that a
reader can compare with the textbook, and "this system proves that principle" has to be a
statement that Lean can check. The library does both for the subsystems of [Simpson2009], from
$\mathsf{RCA}_0^*$ to $\mathsf{Z}_2$, and for the fragments of first-order induction and bounding.

In short: each system is a Lean class on models whose fields are exactly its axioms. That one
system proves another is a Lean theorem saying that every model of the first satisfies the
second. That it does not is a Lean theorem that exhibits a countermodel.

A model `𝔐 : Model` has a type `𝔐.N` of numbers, with $0$, $1$, $+$, $\cdot$ and $<$, and a
collection `𝔐.sets` of subsets of `𝔐.N`, the sets of the model. The numbers may be nonstandard,
and the sets need not be all subsets of `𝔐.N`. Most sections below show their idea on
$\mathsf{ACA}_0$, the system of arithmetical comprehension.

```figure strata
```

## The systems

| system                            | axioms                                                                              | Lean                                                    | [Simpson2009]     |
| --------------------------------- | ----------------------------------------------------------------------------------- | ------------------------------------------------------- | ----------------- |
| $\mathsf{RCA}_0^*$                | basic axioms, $\Sigma^0_0$ induction, totality of $2^x$, $\Delta^0_1$ comprehension | `RCA₀Star`                                              | §X.4              |
| $\mathsf{RCA}_0$                  | basic axioms, $\Sigma^0_1$ induction, $\Delta^0_1$ comprehension                    | `RCA₀`, and `StrictRCA₀` with Simpson's formula classes | §I.7, §II.1       |
| $\mathsf{WKL}_0$                  | $\mathsf{RCA}_0$ + weak König's lemma                                               | `WKL₀`                                                  | §I.10, Chapter IV |
| $\mathsf{ACA}_0$                  | $\mathsf{RCA}_0$ + arithmetical comprehension                                       | `ACA₀`                                                  | §I.3, Chapter III |
| $\mathsf{ACA}_0'$                 | $\mathsf{ACA}_0$ + the first $n$ Turing jumps of every set, for every $n$           | `ACA₀Prime`                                             | —                 |
| $\mathsf{ACA}_0^+$                | $\mathsf{ACA}_0$ + all Turing jumps of every set, in one set                        | `ACA₀Plus`                                              | §X.3              |
| $\mathsf{ATR}_0$                  | $\mathsf{ACA}_0$ + arithmetical transfinite recursion                               | `ATR₀`                                                  | §I.11, Chapter V  |
| $\Pi^1_1\text{-}\mathsf{CA}_0$    | $\mathsf{ACA}_0$ + $\Pi^1_1$ comprehension                                          | `Pi11CA₀`                                               | §I.5, Chapter VI  |
| $\Sigma^1_k\text{-}\mathsf{AC}_0$ | $\mathsf{ACA}_0$ + $\Sigma^1_k$ choice                                              | [`Sigma1AC₀ k`](lean:ReverseMath.Sigma1AC₀)             | §VII.6            |
| $\Sigma^1_k\text{-}\mathsf{DC}_0$ | $\mathsf{ACA}_0$ + $\Sigma^1_k$ dependent choice                                    | [`Sigma1DC₀ k`](lean:ReverseMath.Sigma1DC₀)             | §VII.6            |
| $\mathsf{Z}_2$                    | $\mathsf{ACA}_0$ + comprehension for all formulas                                   | `Z₂`                                                    | §I.2              |

The systems $\mathsf{ACA}_0'$ and $\mathsf{ACA}_0^+$ lie between $\mathsf{ACA}_0$ and
$\mathsf{ATR}_0$ and iterate the Turing jump. The _Turing jump_ $X'$ of a set $X$ is the halting
problem relative to $X$: a set of pairs whose columns $\{n \mid (e, n) \in X'\}$ are exactly the
sets that are $\Sigma^0_1$ in $X$. Over $\mathsf{RCA}_0$, arithmetical comprehension is equivalent
to the existence of the jump of every set (`RCA₀.aca_iff_jump_mem`). So for each standard $n$,
$\mathsf{ACA}_0$ proves that the first $n$ jumps $X, X', \dots, X^{(n)}$ exist. The two systems say
more ([`Principles.IteratedJump`](lean:ReverseMath.Principles.IteratedJump)):

- $\mathsf{ACA}_0'$ ([DzhafarovMummert2022], §5.6): for every set $X$ and every number $n$ of the
  model, standard or not, one set has the first $n$ jumps of $X$ as its columns.
- $\mathsf{ACA}_0^+$: for every set $X$, one set, the _ω-jump_ of $X$, has the jumps $X^{(i)}$ for all
  numbers $i$ of the model as its columns. In the ω-jump of [Simpson2009], Definition VIII.3.5, each
  column after the first is the jump of all earlier columns together, not of the last one alone.
  Over $\mathsf{ACA}_0$ both versions give the same system, since each can be computed from the
  other, uniformly in the columns; this is a standard fact that the library does not prove.

The ω-jump is one departure from the book, and the formula classes are another (see Generalized and
strict hierarchies). There are two more, and neither of these two changes which structures are
models:

- **Basic axioms.** The basic axioms are Foundation's
  [$\mathsf{PA}^-$](lean:FFL.FirstOrder.Arithmetic.PeanoMinus), the axioms of a discretely
  ordered commutative semiring with least element $0$, instead of Simpson's list. Over
  $\Sigma^0_0$ induction, which every system here has, the two lists are equivalent, and
  $\mathsf{PA}^-$ lets the library use Foundation's algebra.
- **Induction above $\mathsf{RCA}_0$.** Simpson's $\mathsf{ACA}_0$,
  $\Pi^1_1\text{-}\mathsf{CA}_0$ and $\mathsf{Z}_2$ have the induction axiom for sets,
  $\forall X\,(0 \in X \land \forall n\,(n \in X \to n+1 \in X) \to \forall n\; n \in X)$. The
  library keeps the $\Sigma^0_1$ induction of $\mathsf{RCA}_0$ instead. With arithmetical
  comprehension the two give the same models. $\Sigma^0_1$ induction contains the set induction
  axiom, because $n \in X$ is a $\Sigma^0_1$ formula with parameter $X$. Conversely, arithmetical
  comprehension turns the predicate that a $\Sigma^0_1$ formula defines into a set, to which the
  set induction axiom applies. For $\mathsf{ACA}_0$ this is `Deduction.aca₀_iff_z₂`.

$\mathsf{RCA}_0^*$ ([`Theories.RCA0Star`](lean:ReverseMath.Theories.RCA0Star)) states totality of
exponentiation with Foundation's bounded formula `Exponential x y` for $y = 2^x$, so Foundation's
results on exponentiation apply in its models. $\mathsf{RCA}_0$ is $\mathsf{RCA}_0^*$ plus
$\Sigma^0_1$ induction (`rca₀_iff_rca₀Star`).

### Induction and bounding

The first-order fragments ([`Theories.Induction`](lean:ReverseMath.Theories.Induction),
[HajekPudlak1993], Chapter I.2; [Simpson2009], §II.3) are properties of a model, not systems of
their own: `BSigma0 2 𝔐` is a proposition about `𝔐`, not a class. A statement over
$\mathsf{RCA}_0$ assumes the class and the property side by side, as in
`[RCA₀ 𝔐] (h : BSigma0 2 𝔐)`.

Bounding, also called collection, says: if every $x < a$ has some $y$ with $R(x, y)$, then one
bound $b$ works for all of them, so every $x < a$ has such a $y < b$.

| principle                                   | scheme, with parameters                        | Lean                                                                       |
| ------------------------------------------- | ---------------------------------------------- | -------------------------------------------------------------------------- |
| $\mathsf{I}\Sigma^0_n$, $\mathsf{I}\Pi^0_n$ | induction for $\Sigma^0_n$, $\Pi^0_n$ formulas | [`ISigma0 n`](lean:ReverseMath.ISigma0), [`IPi0 n`](lean:ReverseMath.IPi0) |
| $\mathsf{L}\Sigma^0_n$, $\mathsf{L}\Pi^0_n$ | least number principle                         | [`LSigma0 n`](lean:ReverseMath.LSigma0), [`LPi0 n`](lean:ReverseMath.LPi0) |
| $\mathsf{B}\Sigma^0_n$, $\mathsf{B}\Pi^0_n$ | bounding (collection)                          | [`BSigma0 n`](lean:ReverseMath.BSigma0), [`BPi0 n`](lean:ReverseMath.BPi0) |

What the library proves about them:

- $\mathsf{I}\Sigma^0_n \leftrightarrow \mathsf{I}\Pi^0_n \leftrightarrow \mathsf{L}\Sigma^0_n
  \leftrightarrow \mathsf{L}\Pi^0_n$ over $\mathsf{PA}^-$, for every $n$ (`iSigma0_iff_iPi0`,
  `iSigma0_iff_lPi0`, `iPi0_iff_lSigma0`, `iSigma0_iff_lSigma0`).
- $\mathsf{I}\Sigma^0_{n+1} \to \mathsf{B}\Sigma^0_{n+1} \to \mathsf{I}\Sigma^0_n$: the first over
  $\mathsf{PA}^-$ (`ISigma0.bSigma0`), the second over $\mathsf{RCA}_0$
  (`ISigma0.of_bSigma0_succ`). Also $\mathsf{B}\Sigma^0_{n+1} \leftrightarrow \mathsf{B}\Pi^0_n$
  over $\mathsf{PA}^-$ (`bSigma0_succ_iff_bPi0`).
- $\mathsf{RCA}_0$ proves $\mathsf{I}\Sigma^0_1$ and $\mathsf{B}\Sigma^0_1$ (`iSigma0_one`,
  `bSigma0_one`); $\mathsf{ACA}_0$ proves every $\mathsf{I}\Sigma^0_n$ and $\mathsf{B}\Sigma^0_n$
  (`aca₀_entails_iSigma0`, `aca₀_entails_bSigma0`).
- Under $\mathsf{I}\Sigma^0_n$ the numbers of the model satisfy Foundation's
  [$\mathsf{I}\Sigma_n$](lean:FFL.FirstOrder.Arithmetic.ISigma) (`ISigma0.models_ISigma`).

One of these implications is proved strict: over $\mathsf{RCA}_0^*$, $\mathsf{B}\Sigma^0_1$ does not
imply $\mathsf{I}\Sigma^0_1$ (`not_rca₀Star_and_bSigma0_one_entails_iSigma0_one`). That the others
are strict is not formalized: it needs further nonstandard models.

## Formula classes are syntax

A scheme such as $\Sigma^0_1$ induction is about formulas of a certain shape. A Lean predicate
`P : 𝔐.N → Prop` has no shape, so "$\Sigma^0_1$" would mean nothing if it were applied to `P`
directly. The library therefore works with real formulas. A formula of the language $L_2$ of
second-order arithmetic is a term of Foundation's type
[`SecondOrder.Semiformula`](lean:FFL.SecondOrder.Semiformula) over the language of ordered rings.
Each class is an inductive predicate on these formulas
([`Syntax.Hierarchy`](lean:ReverseMath.Syntax.Hierarchy)). The type `FormulaClass`
([`Syntax.FormulaClass`](lean:ReverseMath.Syntax.FormulaClass)) collects them, so that a scheme can
take the class as a parameter:

| class                             | predicate on formulas                | in `FormulaClass` |
| --------------------------------- | ------------------------------------ | ----------------- |
| bounded, $\Sigma^0_0 = \Pi^0_0$   | `IsBounded`                          | `𝚺⁰ 0`, `𝚷⁰ 0`    |
| $\Sigma^0_s$, $\Pi^0_s$           | `IsArithHier 𝚺 s`, `IsArithHier 𝚷 s` | `𝚺⁰ s`, `𝚷⁰ s`    |
| arithmetical (no set quantifiers) | `IsArith`                            | `.arith`          |
| $\Sigma^1_s$, $\Pi^1_s$           | `IsAnalHier 𝚺 s`, `IsAnalHier 𝚷 s`   | `𝚺¹ s`, `𝚷¹ s`    |
| all formulas                      |                                      | `.all`            |

For $\mathsf{ACA}_0$ the class is `.arith`, the formulas without set quantifiers.

$\Delta^0_s$ is not a class of formulas. A predicate is $\Delta^0_s$ when it is defined both by a
$\Sigma^0_s$ formula and by a $\Pi^0_s$ formula (`Model.DeltaDefinable`). $\Delta^0_1$
comprehension is stated this way.

### Generalized and strict hierarchies

The library's arithmetical hierarchy is _generalized_, as in [HajekPudlak1993] and Foundation:
bounded quantifiers may occur anywhere. So $\forall x < t\ \exists y\ \varphi$ with $\varphi$
bounded is $\Sigma^0_1$, and so is $\exists x\, \exists y\, \varphi$. Simpson's classes are
_strict_: one unbounded quantifier per level, in front of a bounded formula. Neither of the two
example formulas has that form. The arithmetical formulas are the same in both conventions.

**Level 1: the same models.** In a model of $\mathsf{RCA}_0$, every generalized $\Sigma^0_1$
predicate with parameters is defined by a strict one (`RCA₀.sigma01_normalForm`). `StrictRCA₀` is
$\mathsf{RCA}_0$ with Simpson's strict classes, and it has the same models as `RCA₀`
(`rca₀_iff_strictRCA₀`). $\mathsf{WKL}_0$ adds a single axiom to $\mathsf{RCA}_0$, so it too has the
same models in both conventions. $\mathsf{RCA}_0^*$ states $\Delta^0_1$ comprehension with the
generalized classes too. The library proves the normal form only in $\mathsf{RCA}_0$, so whether
this matches Simpson's $\mathsf{RCA}_0^*$ is not formalized.

**Level 2 and above: the generalized classes are larger.** To bring a formula such as
$\forall x < a\ \exists y\ \forall z\ \theta$ into strict form, the unbounded quantifiers have to
move in front of $\forall x < a$, as in
$\forall x < a\ \exists y\ \psi \to \exists b\ \forall x < a\ \exists y < b\ \psi$, and this
needs bounding. Over $\mathsf{B}\Pi^0_s$, which is equivalent to
$\mathsf{B}\Sigma^0_{s+1}$, every generalized $\Sigma^0_{s+1}$ predicate is strict
(`Model.SigmaNormalForm.of_definable`). Over $\mathsf{RCA}_0$, the generalized $\Sigma^0_2$ is
larger than Simpson's. The fragments $\mathsf{I}\Sigma^0_n$, $\mathsf{B}\Sigma^0_n$, … are stated
with the generalized classes. Each of them proves the bounding $\mathsf{B}\Sigma^0_n$ that brings
its own generalized $\Sigma^0_n$ formulas into strict form, so over $\mathsf{RCA}_0$ the
generalized and strict versions agree ([HajekPudlak1993], Chapter I); the library does not
formalize this. The systems use only levels $0$ and $1$, the arithmetical formulas, the analytical
classes and all formulas.

The analytical hierarchy is strict: $\Sigma^1_s$ is a block of set quantifiers with $s$
alternations, starting with $\exists$, in front of an arithmetical formula. Each level contains the
lower ones (`IsAnalHier.lift`).

## Schemes are stated with definability

Arithmetical comprehension, in the textbook, says: for every arithmetical formula $\varphi(n)$,
possibly with other number and set variables as parameters, the set $\{n \mid \varphi(n)\}$
exists. The library states each scheme for Lean predicates instead, with a side condition that
some formula of the class defines the predicate. Proofs then reason about ordinary Lean
propositions, and the formula appears only in the side condition. Comprehension for a class `c`:

```lean decl=ReverseMath.Model.ComprehensionScheme
```

Here `P` is a Lean predicate on the numbers of `𝔐`. `Model.DefinablePred c P` is the side
condition: it is `Model.Definable` for a predicate of one number.

```lean decl=ReverseMath.Model.Definable
```

The formula `φ` may mention numbers and sets of `𝔐` as parameters, and `𝔐.Realize φ v` says that
`φ` is true in `𝔐` when its number variables are read as `v`. For $\mathsf{ACA}_0$, the scheme is
`𝔐.ComprehensionScheme .arith`: every predicate that an arithmetical formula with parameters
defines is a set of `𝔐`.

The schemes in this form, in [`Theories.Basic`](lean:ReverseMath.Theories.Basic):

| scheme                     | Lean                             |
| -------------------------- | -------------------------------- |
| induction                  | `Model.InductionScheme`          |
| least number principle     | `Model.LeastNumberScheme`        |
| bounding                   | `Model.BoundingScheme`           |
| comprehension              | `Model.ComprehensionScheme`      |
| $\Delta^0_s$ comprehension | `Model.DeltaComprehensionScheme` |

### Families of predicates

Some schemes need formulas with free set variables: $\theta(n, X)$ in arithmetical transfinite
recursion and in $\Sigma^1_k$ choice, $\eta(n, X, Y)$ in $\Sigma^1_k$ dependent choice. Such a
formula defines a _family_ of predicates, one for each value of its set variables.
`Model.DefinableFamily c Θ` says that one formula of class `c` with `m` free set variables defines
the family `Θ`; `Model.UDefinable` is the case `m = 1`. The formula must agree with the family at
every assignment of subsets of `𝔐.N`, not only at sets of the model. This lets a proof evaluate
the family at sets built from other sets, such as the columns of a set, without first proving
that they belong to the model.

Users write predicates and families as ordinary Lean functions, `fun Z n ↦ …`. The tactic
[`rm_definability`](lean:ReverseMath.Meta.Definability) proves the side conditions.

## Systems are classes whose fields are the axioms

In Lean, a class is a structure whose values, called instances, Lean finds automatically wherever
one is needed. A system is a class on models, and its fields are its axioms, each a scheme for one
formula class:

```lean decl=ReverseMath.RCA₀
```

`basic` says that the numbers satisfy $\mathsf{PA}^-$; `sigma01_induction` and
`delta01_comprehension` are the two schemes. Beyond the shape of a model, these three fields are
all that a proof assuming `[RCA₀ 𝔐]` knows about `𝔐`. A stronger system extends a weaker one and
adds its axiom as a new field. `ACA₀` extends `RCA₀` with the field `ACA₀.arith_comprehension`,
which is the scheme `𝔐.ComprehensionScheme .arith` from the previous section.

| class                                       | extends                                                | new field                                              |
| ------------------------------------------- | ------------------------------------------------------ | ------------------------------------------------------ |
| `RCA₀Star`                                  | `RCA₀Star.Base` (basic axioms, $\Sigma^0_0$ induction) | `RCA₀Star.exp_total`, `RCA₀Star.delta01_comprehension` |
| `WKL₀`                                      | `RCA₀`                                                 | `WKL₀.wkl`                                             |
| `ACA₀`                                      | `RCA₀`                                                 | `ACA₀.arith_comprehension`                             |
| `ACA₀Prime`                                 | `ACA₀`                                                 | `ACA₀Prime.exists_isJumpSeq`                           |
| `ACA₀Plus`                                  | `ACA₀`                                                 | `ACA₀Plus.exists_isOmegaJump`                          |
| `ATR₀`                                      | `ACA₀`                                                 | `ATR₀.atr`                                             |
| `Pi11CA₀`                                   | `ACA₀`                                                 | `Pi11CA₀.pi11_comprehension`                           |
| `Z₂`                                        | `ACA₀`                                                 | `Z₂.full_comprehension`                                |
| [`Sigma1AC₀ k`](lean:ReverseMath.Sigma1AC₀) | `ACA₀`                                                 | `Sigma1AC₀.sigma1_ac`                                  |
| [`Sigma1DC₀ k`](lean:ReverseMath.Sigma1DC₀) | `ACA₀`                                                 | `Sigma1DC₀.sigma1_dc`                                  |

Because `ACA₀` extends `RCA₀`, Lean finds the `RCA₀` instance by itself: in a proof that assumes
`[ACA₀ 𝔐]`, everything proved for `RCA₀` applies. When one system proves another that is not its
parent, for example $\mathsf{ACA}_0$ and weak König's lemma, the library proves the axioms of the
other system from the first and registers the proof as an instance. Lean then finds that one by
itself too.

| instance                | statement                                                                  | [Simpson2009] |
| ----------------------- | -------------------------------------------------------------------------- | ------------- |
| `RCA₀.toRCA₀Star`       | $\mathsf{RCA}_0$ proves $\mathsf{RCA}_0^*$                                 | §X.4          |
| `ACA₀.toWKL₀`           | $\mathsf{ACA}_0$ proves weak König's lemma                                 | §III.7        |
| `ATR₀.toSigma1AC₀`      | $\mathsf{ATR}_0$ proves $\Sigma^1_1\text{-}\mathsf{AC}_0$                  | §V.8          |
| `Pi11CA₀.toATR₀`        | $\Pi^1_1\text{-}\mathsf{CA}_0$ proves $\mathsf{ATR}_0$                     | —             |
| `Sigma1AC₀.toPi11CA₀`   | $\Sigma^1_2\text{-}\mathsf{AC}_0$ proves $\Pi^1_1\text{-}\mathsf{CA}_0$    | §VII.6        |
| `Sigma1DC₀.toSigma1AC₀` | $\Sigma^1_k\text{-}\mathsf{DC}_0$ proves $\Sigma^1_k\text{-}\mathsf{AC}_0$ | §VII.6        |

$\mathsf{Z}_2$ proves $\Pi^1_1\text{-}\mathsf{CA}_0$ by an instance of the same kind, in
[`Theories.Basic`](lean:ReverseMath.Theories.Basic). Two more instances, in
[`Principles.IteratedJump`](lean:ReverseMath.Principles.IteratedJump), say that $\mathsf{ATR}_0$
proves $\mathsf{ACA}_0^+$ and that $\mathsf{ACA}_0^+$ proves $\mathsf{ACA}_0'$.

### Weak König's lemma and transfinite recursion need codings

The axioms of $\mathsf{WKL}_0$ and $\mathsf{ATR}_0$ speak about trees and well-orderings. A model
has only numbers and sets, so these objects are coded as sets, and the two systems are defined
after their codings.

**$\mathsf{WKL}_0$** ([`Principles.WKL`](lean:ReverseMath.Principles.WKL)). A tree is a set of
codes of finite sequences, in Foundation's coding of sequences
([`Principles.Trees`](lean:ReverseMath.Principles.Trees)). The coding needs the numbers to
satisfy Foundation's $\mathsf{I}\Sigma_1$. The numbers of a model of $\mathsf{RCA}_0$ do
(`RCA₀.models_ISigma1`), and the statement of the lemma assumes it:

```lean decl=ReverseMath.WKL
```

A path is a set of sequence codes. Simpson's paths are functions $\mathbb{N} \to 2$; they give an
equivalent principle over $\mathsf{RCA}_0$ (`RCA₀.wkl_iff_wklFun`).

**$\mathsf{ATR}_0$** ([`Principles.ATR`](lean:ReverseMath.Principles.ATR)). A countable ordering
is a set of pairs, and `Model.WO X` says that `X` is a well-ordering
([`Principles.Ordering`](lean:ReverseMath.Principles.Ordering), [Simpson2009], §V.1).
`Model.IsHierarchy Θ X Y` is Simpson's $H_\theta(X, Y)$: `Y` is a set of pairs, its column at `j`
is the set of `n` with $(j, n) \in Y$, and for each `j` in the field of `X` that column is
obtained by applying `Θ` to the columns below `j`. The scheme asks that this hierarchy exist for
every well-ordering of the model and every `Θ` that one arithmetical formula with a free set
variable defines. The model `𝔐` is a variable of the surrounding section:

```lean decl=ReverseMath.ATR
```

Over $\mathsf{RCA}_0$ this scheme is equivalent to each of the following principles
([Simpson2009], Chapter V). A $\Sigma^1_1$ formula says that a set with an arithmetical property
exists.

| principle                                 | statement                                                                                                                                          | Lean                           |
| ----------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------ |
| comparability of countable well-orderings | of any two, one is isomorphic to an initial segment of the other                                                                                   | `RCA₀.atr_iff_cwo`             |
| $\Sigma^1_1$ separation                   | if no number satisfies both of two $\Sigma^1_1$ formulas, some set contains all numbers that satisfy the first and none that satisfy the second    | `RCA₀.atr_iff_sigma11Sep`      |
| $\Sigma^1_1$ bounding                     | for every $\Sigma^1_1$ class of countable well-orderings there is one well-ordering such that all of them are isomorphic to initial segments of it | `RCA₀.atr_iff_sigma11Bounding` |
| $\Sigma^0_1$ determinacy                  | in every infinite game of two players with a $\Sigma^0_1$ winning condition for the first, one of them has a winning strategy                      | `RCA₀.atr_iff_sigma01Det`      |
| $\Delta^0_1$ determinacy                  | the same for $\Delta^0_1$ winning conditions; every play is then decided after finitely many moves                                                 | `RCA₀.atr_iff_delta01Det`      |

## Where instances come from

The classes are propositions, and the library adds no axioms to Lean. So the only way to obtain
an instance such as `RCA₀ 𝔐` is to prove its fields for `𝔐`. `lake test` checks with
`#print axioms` that the headline results use only Lean's standard axioms (`propext`,
`Classical.choice`, `Quot.sound`).

The library proves the fields for the following models. The first eight are ω-models,
`Model.omega 𝓢`: their numbers are the natural numbers, and only the collection `𝓢` of sets
varies.

| model                                                                        | its sets                                                                                | satisfies                                                           | fails                                                                                                                                                 |
| ---------------------------------------------------------------------------- | --------------------------------------------------------------------------------------- | ------------------------------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------- |
| `Model.full`                                                                 | all subsets of $\mathbb{N}$                                                             | `Z₂`, `WKL₀`, `ATR₀`, `Sigma1AC₀ k` and `Sigma1DC₀ k` for every `k` |                                                                                                                                                       |
| `Model.REC`                                                                  | the computable sets                                                                     | `RCA₀` (`Model.rec_rca₀`)                                           | `WKL₀` (`Model.not_wkl₀_rec`), `ACA₀` (`Model.not_aca₀_rec`)                                                                                          |
| `Model.ARITH`                                                                | the arithmetical sets                                                                   | `ACA₀`, `ACA₀Prime` (`Model.aca₀Prime_omega`)                       | `ACA₀Plus` (`not_aca₀Prime_entails_aca₀Plus`), `ATR₀` (`Model.not_atr₀_arith`), `Sigma1AC₀ k` for every `k` (`Model.not_sigma1AC₀_arith`)             |
| `Model.omegaJumpSets`                                                        | the sets computable from some iterated $\omega$-jump of $\emptyset$                     | `ACA₀Plus` (`Model.omegaJumpSets_aca₀Plus`)                         | `ATR₀` (`Model.not_atr₀_omegaJumpSets`), `Sigma1AC₀ k` for every `k` (`Model.not_sigma1AC₀_omegaJumpSets`)                                            |
| `Model.hyperSets`                                                            | the sets computable from some iterated hyperjump of $\emptyset$                         | `Pi11CA₀` (`Model.hyperSets_pi11CA₀`)                               | $\Delta^1_2$ comprehension (`Model.not_delta1CA_two_hyperSets`), `Sigma1AC₀ 2` (`Model.not_sigma1AC₀_two_hyperSets`), `Z₂` (`Model.not_z₂_hyperSets`) |
| a β-model coded by one set of `Model.hyperSets`                              | the columns of that set                                                                 | `ATR₀` (`Model.exists_isBetaSubmodel_atr₀_not_pi11CA₀`)             | `Pi11CA₀`                                                                                                                                             |
| an ω-model from cone avoidance                                               | a collection that omits a given non-computable set                                      | `WKL₀` (`Model.exists_wkl₀_not_mem`)                                | arithmetical comprehension, when the omitted set is the halting set (`not_wkl₀_entails_aca`)                                                          |
| an ω-model of low sets                                                       | a collection of low sets: every set that is $\Sigma^0_1$ in one of them is $\Delta^0_2$ | `WKL₀` (`Model.exists_wkl₀_low`)                                    | `ACA₀` (`Model.not_aca₀_of_low`); $\mathsf{COH}$ (`Model.not_coh_of_low`), hence $\mathsf{ADS}$, $\mathsf{CAC}$ and $\mathsf{RT}^2_2$                 |
| `Model.ofFirstOrder M`, for `M` a model of $\mathsf{I}\Sigma_1$              | the $\Delta_1$-definable subsets of `M`                                                 | `RCA₀` (`Model.ofFirstOrder_rca₀`)                                  |                                                                                                                                                       |
| `Model.ofFirstOrderArith M`, for `M` a model of $\mathsf{PA}$                | the definable subsets of `M`                                                            | `ACA₀` (`Model.ofFirstOrderArith_aca₀`)                             | `ACA₀Prime`, when `M` is nonstandard (`not_aca₀_entails_aca₀Prime`)                                                                                   |
| `Model.IsExpCut.model`, a cut of a nonstandard model `𝔐` of $\mathsf{RCA}_0$ | the sets of `𝔐`, restricted to the cut                                                  | `RCA₀Star` (`Model.IsExpCut.rca₀Star`)                              | $\mathsf{I}\Sigma^0_1$ and `RCA₀`, for a suitable cut (`Model.exists_rca₀Star_not_iSigma0_one`)                                                       |

The _$\omega$-jump_ of a set $X$ is the sequence of all its Turing jumps $X, X', X'', \dots$, coded
as one set. `Model.omegaJumpSets` contains the $\omega$-jump of each of its sets, which is the axiom
that $\mathsf{ACA}_0^+$ adds to $\mathsf{ACA}_0$. It contains each iterate of the $\omega$-jump of
$\emptyset$, but not the sequence of all of them. Arithmetical choice would put this sequence
together from its finite parts, which are in the model. So arithmetical choice fails, and with it
$\mathsf{ATR}_0$, which proves even $\Sigma^1_1$ choice
([`OmegaModel.IteratedOmegaJump`](lean:ReverseMath.OmegaModel.IteratedOmegaJump)).

The _hyperjump_ of a set $W$ is a single set that decides, for every tree computable in $W$, whether
the tree has an infinite path. It is to $\Sigma^1_1$ definitions what the Turing jump is to
$\Sigma^0_1$ definitions. `Model.hyperSets` contains each iterate of the hyperjump, and this gives
$\Pi^1_1$ comprehension. It does not contain the sequence of all iterates as one set, although both
a $\Sigma^1_2$ and a $\Pi^1_2$ formula define this sequence over the model. So even $\Delta^1_2$
comprehension fails, and with it $\Sigma^1_2$ choice, which implies it
([`OmegaModel.Hyperjump`](lean:ReverseMath.OmegaModel.Hyperjump), [Simpson2009], §VII.1).

A _β-model_ is an ω-model with the following property: if some subset of $\mathbb{N}$ satisfies an
arithmetical condition with parameters in the model, then some set in the model satisfies it. For
example, let $X$ be an ordering in the model that is not a well-ordering. "$Y$ is a descending
sequence in $X$" is an arithmetical condition on $Y$, so the model contains a descending sequence in
$X$. Hence a β-model is right about which of its orderings are well-orderings.

`Model.hyperSets` is the smallest β-model of $\Pi^1_1\text{-}\mathsf{CA}_0$. By $\Pi^1_1$
comprehension it contains a set $Z$ whose columns form a smaller β-model $\mathcal{S}$. The model
$\mathcal{S}$ satisfies $\mathsf{ATR}_0$: its well-orderings are well-orderings, so
`Model.hyperSets`, which satisfies $\mathsf{ATR}_0$, contains the sets that the axiom asks for.
These sets satisfy an arithmetical condition, so $\mathcal{S}$ contains such sets too. But
$\mathcal{S}$ does not satisfy $\Pi^1_1\text{-}\mathsf{CA}_0$: otherwise it would contain all of
`Model.hyperSets`, in particular its own code $Z$. This is impossible, because from $Z$ one computes
the set of all $n$ that are not in column $n$ of $Z$, and this set differs from every column
([`OmegaModel.BetaModel`](lean:ReverseMath.OmegaModel.BetaModel), [Simpson2009], §VII.2).

$\mathsf{RT}^2_2$ is Ramsey's theorem for pairs and two colors; $\mathsf{CAC}$, $\mathsf{ADS}$ and
$\mathsf{COH}$ are consequences of it, explained on the page on
[Hirst's theorem](/examples/hirst/).

In an ω-model induction holds for every formula
(`Model.omega_inductionScheme`), so $\mathsf{RCA}_0$ and $\mathsf{ACA}_0$ reduce to closure
properties of `𝓢` (`Model.rca₀_omega_iff`, `Model.aca₀_omega_iff`).

The two models built from `M` can be nonstandard
([`NonstandardModel.Basic`](lean:ReverseMath.NonstandardModel.Basic), [Simpson2009], §IX.1).
Together with Gödel's second incompleteness theorem they show that $\mathsf{RCA}_0$ does not prove
$\mathrm{Con}(\mathsf{I}\Sigma_1)$ (`not_rca₀_entails_con_isigma1`) and that $\mathsf{ACA}_0$ does
not prove $\mathrm{Con}(\mathsf{PA})$ (`not_aca₀_entails_con_peano`). No ω-model can show this,
because both consistency statements are true in every ω-model.

That $\mathsf{ACA}_0$ does not prove $\mathsf{ACA}_0'$ also needs a nonstandard model. In an ω-model
every $n$ is standard, and for standard $n$ the first $n$ jumps exist by $\mathsf{ACA}_0$, so the two
systems have the same ω-models. The countermodel consists of a nonstandard model of $\mathsf{PA}$ and
its definable sets.

$\mathsf{RCA}_0^*$ and $\mathsf{RCA}_0$ have the same ω-models too, because they differ only in
induction, which holds for every formula in an ω-model. So the countermodel that separates them is
nonstandard as well: a *cut* of a nonstandard model `𝔐` of $\mathsf{RCA}_0$, which here means a
proper initial segment of the numbers of `𝔐` that is closed under $2^x$
([`NonstandardModel.ExponentialCut`](lean:ReverseMath.NonstandardModel.ExponentialCut),
[SimpsonSmith1986]). Every such cut satisfies $\mathsf{RCA}_0^*$. For the separation, take a
nonstandard number $a$ and the tower $f(0) = a$, $f(n+1) = 2^{f(n)}$, and let the cut consist of the
numbers below $f(n)$ for some standard $n$. It satisfies $\mathsf{B}\Sigma^0_1$. But in the cut, the
$\Sigma^0_1$ statement "$f(n)$ exists" holds for $n = 0$ and passes from $n$ to $n + 1$, and it
fails for $n = a$. So $\Sigma^0_1$ induction fails.

For $\mathsf{ACA}_0$, from `ReverseMathTest.lean`, with `open ReverseMath Model`:

```lean
example : ACA₀ ARITH := inferInstance
example : ¬ATR₀ ARITH := not_atr₀_arith
```

## The axioms as sentences

The classes state each scheme through the predicates that its formulas define. Textbooks state it
as a set of sentences, the universal closures of its instances. A reader may ask whether the two
forms are the same system. [`Deduction.Axioms`](lean:ReverseMath.Deduction.Axioms) defines
$\mathsf{RCA}_0$ and $\mathsf{ACA}_0$ in the textbook form as well, `Deduction.rca₀` and
`Deduction.aca₀`, sets of $L_2$ sentences of Foundation.
[`Deduction.Faithful`](lean:ReverseMath.Deduction.Faithful) proves that both forms have the same
models:

```lean decl=ReverseMath.rca₀_iff_models_rca₀ statement
```

and `aca₀_iff_models_aca₀` for $\mathsf{ACA}_0$. So a proof about all models of the class and a
derivation from the sentences speak about the same structures. A proof calculus for these
sentences is sound for the classes (`Deduction.rca₀_sound`,
[`Deduction.Calculus`](lean:ReverseMath.Deduction.Calculus)). The other systems exist only as
classes.

## Comparing systems: `⊨ₛ`

Systems and principles are both properties of models, of type `Model → Prop`. `T ⊨ₛ P`
(`Entails`) says that every model of `T` satisfies `P`. So `ACA₀ ⊨ₛ WKL₀` says that
$\mathsf{ACA}_0$ proves $\mathsf{WKL}_0$, and `RCA₀ ⊨ₛ ISigma0 1` says that $\mathsf{RCA}_0$
proves $\mathsf{I}\Sigma^0_1$. The two kinds of result are proved in two ways:

- **Positive results** are proofs about an arbitrary model of `T`. `Entails.trans` chains them.
- **Separations** `¬(T ⊨ₛ P)` exhibit a model of `T` that fails `P` (`not_entails_of_model`), or
  transfer an earlier separation along implications (`not_entails_of_entails`).

Reading `⊨ₛ` as provability needs three remarks:

- **Completeness.** For `T` and `P` given by $L_2$ theories and sentences, `T ⊨ₛ P` is semantic
  consequence in Henkin semantics, where the set quantifiers range over the sets of the model.
  By the completeness theorem for two-sorted first-order logic, this is provability. The
  translation and completeness are not formalized.
- **Principles without an $L_2$ meaning.** Nothing prevents a `P` that no $L_2$ sentence
  expresses, such as one using Lean's `Set.Finite`, which in a nonstandard model differs from
  Simpson's "finite".
- **Size of models.** Models are taken in Lean's `Type` (`Model.{0}`). By the downward
  Löwenheim–Skolem theorem, countable models suffice.

[`Theories.Zoo`](lean:ReverseMath.Theories.Zoo) collects the relations between the systems:

- **Implications.** $\mathsf{Z}_2 \Rightarrow \Pi^1_1\text{-}\mathsf{CA}_0 \Rightarrow
  \mathsf{ATR}_0 \Rightarrow \mathsf{ACA}_0^+ \Rightarrow \mathsf{ACA}_0' \Rightarrow
  \mathsf{ACA}_0 \Rightarrow \mathsf{WKL}_0 \Rightarrow \mathsf{RCA}_0 \Rightarrow
  \mathsf{RCA}_0^*$; $\Sigma^1_k\text{-}\mathsf{DC}_0 \Rightarrow
  \Sigma^1_k\text{-}\mathsf{AC}_0 \Rightarrow \mathsf{ACA}_0$; $\Sigma^1_2\text{-}\mathsf{AC}_0
  \Rightarrow \Pi^1_1\text{-}\mathsf{CA}_0$; $\mathsf{ATR}_0 \Rightarrow
  \Sigma^1_1\text{-}\mathsf{AC}_0$; and each $\Sigma^1_k$ system implies the same system for
  smaller $k$.
- **Separations.** $\mathsf{RCA}_0^* \nvdash \mathsf{RCA}_0$ (a cut of a nonstandard model),
  $\mathsf{RCA}_0 \nvdash \mathsf{WKL}_0$ (`Model.REC`), $\mathsf{WKL}_0 \nvdash \mathsf{ACA}_0$
  (the cone-avoiding ω-model), $\mathsf{ACA}_0 \nvdash \mathsf{ACA}_0'$ (a nonstandard model),
  $\mathsf{ACA}_0' \nvdash \mathsf{ACA}_0^+$, $\mathsf{ACA}_0 \nvdash \mathsf{ATR}_0$ and
  $\mathsf{ACA}_0 \nvdash \Sigma^1_k\text{-}\mathsf{AC}_0$ (`Model.ARITH`),
  $\mathsf{ATR}_0 \nvdash \Pi^1_1\text{-}\mathsf{CA}_0$ (a coded β-model), and
  $\Pi^1_1\text{-}\mathsf{CA}_0 \nvdash \Sigma^1_2\text{-}\mathsf{AC}_0$ and
  $\Pi^1_1\text{-}\mathsf{CA}_0 \nvdash \mathsf{Z}_2$, since $\Pi^1_1\text{-}\mathsf{CA}_0$ does not
  even prove $\Delta^1_2$ comprehension (`Model.hyperSets`). The other separations that the library
  proves between the systems, such as
  $\Sigma^1_1\text{-}\mathsf{AC}_0 \nvdash \Sigma^1_2\text{-}\mathsf{AC}_0$, follow by
  `not_entails_of_entails`.

From `ReverseMathTest.lean`:

```lean
example : Sigma1AC₀ 2 ⊨ₛ ATR₀ := Zoo.sigma1AC₀_two_entails_atr₀
example : ¬(WKL₀ ⊨ₛ ATR₀) := Zoo.not_wkl₀_entails_atr₀
```

## Not formalized

- The strictness of the hierarchy of $\mathsf{I}\Sigma^0_n$ and $\mathsf{B}\Sigma^0_n$, beyond
  $\mathsf{B}\Sigma^0_1 \nvdash \mathsf{I}\Sigma^0_1$ over $\mathsf{RCA}_0^*$: it needs further
  nonstandard models.
- The strictness of the $\Sigma^1_k\text{-}\mathsf{AC}_0$ hierarchy for $k \ge 2$.
- $\Sigma^1_1\text{-}\mathsf{AC}_0 \nvdash \mathsf{ATR}_0$ ([Simpson2009], Remark V.8.4): the
  countermodel is the ω-model of the hyperarithmetical sets.
- Sentence forms of the systems other than $\mathsf{RCA}_0$ and $\mathsf{ACA}_0$, and the
  completeness of the proof calculus, which would turn `⊨ₛ` into derivability.
