---
title: Working in $\mathsf{RCA}_0$
summary: $\Delta^0_1$ comprehension, the least number principle and primitive recursion, each on paper and in Lean, in a model of $\mathsf{RCA}_0$ that may be nonstandard.
order: 1
group: First steps
place:
  - system: RCA₀
    says: the base system
---

$\mathsf{RCA}_0$ is the base system of reverse mathematics: the other systems and principles are
compared over it. This page shows what a proof in $\mathsf{RCA}_0$ looks like in the library,
through three of its first results ([Simpson2009], §II.1–II.3). Each is stated on paper, stated
in Lean and used once:

| principle                           | paper                            | Lean                |
| ----------------------------------- | -------------------------------- | ------------------- |
| $\Delta^0_1$ comprehension          | axiom of $\mathsf{RCA}_0$, §II.1 | `RCA₀.setOf_mem`    |
| $\Sigma^0_1$ least number principle | §II.3                            | `RCA₀.least_number` |
| primitive recursion                 | Theorem II.3.4                   | `RCA₀.primrec`      |

Each axiom scheme of $\mathsf{RCA}_0$ holds only for formulas of a certain class: induction, for
example, only for $\Sigma^0_1$ formulas. In Lean this restriction becomes an extra hypothesis of
the theorem, the _definability side condition_. The tactic `rm_definability` proves it, so a short
proof in the library reads like its paper version. The proofs hold in every model of
$\mathsf{RCA}_0$, including models with nonstandard numbers.

## The setting: an arbitrary model

On paper, a proof in $\mathsf{RCA}_0$ starts "argue in $\mathsf{RCA}_0$" and uses only its
axioms. The library proves statements about an arbitrary model of $\mathsf{RCA}_0$ instead. By
Gödel's completeness theorem the two agree: a sentence of $L_2$ holds in every model of
$\mathsf{RCA}_0$ exactly when $\mathsf{RCA}_0$ proves it (the theorem is applied outside Lean; see
[what to trust](/guide/trust/)).

A structure for the language $L_2$ of second-order arithmetic is a
[`Model`](lean:ReverseMath.Model): a type `N` of numbers with $0, 1, +, \cdot, <$, and a family
`sets` of subsets of `N`.

```lean decl=ReverseMath.Model
```

A subsystem is a property of models. `RCA₀ 𝔐` says that `𝔐` satisfies the axioms of
$\mathsf{RCA}_0$: the basic axioms (Foundation's `𝗣𝗔⁻`, the axioms of discretely ordered
semirings), $\Sigma^0_1$ induction and $\Delta^0_1$ comprehension.

```lean decl=ReverseMath.RCA₀
```

"Argue in $\mathsf{RCA}_0$" becomes the context below: `𝔐` is an arbitrary model of
$\mathsf{RCA}_0$, and `X`, `Y` are subsets of its numbers. A Lean set `Set 𝔐.N` need not belong
to the model, so "`X` is a set of the model" is a separate hypothesis `X ∈ 𝔐.sets`.

```lean
variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}
```

A few pieces of Lean notation suffice for this page:

| Lean                                | meaning                                                                                     |
| ----------------------------------- | ------------------------------------------------------------------------------------------- |
| `{𝔐 : Model}`                       | an argument that Lean infers from the others                                                |
| `[RCA₀ 𝔐]`                          | the hypothesis that `𝔐` is a model of $\mathsf{RCA}_0$, found by Lean automatically         |
| `{x \| P x}`, `x ∈ X`               | the set of `x` with `P x`, membership                                                       |
| `fun x ↦ t`                         | the function $x \mapsto t$                                                                  |
| `theorem name (h : P) : Q := proof` | a theorem: from the hypothesis `h`, which states `P`, `proof` proves `Q`                    |
| `(h : P := by tac)`                 | an argument that Lean proves by running the tactic `tac` when the caller does not supply it |

### The numbers may be nonstandard

`𝔐.N` is an arbitrary type, not Lean's natural numbers `ℕ`. A number of `𝔐` is _standard_ if it
is the value of a numeral $0, 1, 1+1, \dots$, and _nonstandard_ otherwise. Models of
$\mathsf{RCA}_0$ with nonstandard numbers exist, and the library constructs one: a model of
$\mathsf{RCA}_0$ in which the sentence $\mathrm{Con}(\mathsf{I}\Sigma_1)$ is false, and in which
some `x` differs from every numeral `ORingStructure.numeral n`.

```lean decl=ReverseMath.exists_nonstandard_rca₀_not_con statement
```

Every theorem stated for `{𝔐 : Model} [RCA₀ 𝔐]` applies to this model too. Three consequences
shape the library:

- **No induction for free.** Lean's own induction on `ℕ` does not apply to `𝔐.N`: it would
  reach only the standard numbers. The only induction available is the one the axioms give,
  $\Sigma^0_1$ induction, and only for definable predicates.
- **Not every predicate is definable.** "`x` is standard" holds of `0` and is closed under
  `x ↦ x + 1`. If a $\Sigma^0_1$ formula with parameters defined it, $\Sigma^0_1$ induction would
  make every element of the model standard. So in the model above this predicate has no
  $\Sigma^0_1$ definition, and no tactic finds one. This is why the side conditions matter: they
  keep a proof sound in such a model.
- **Finite means bounded.** A set is finite in the sense of [Simpson2009] when it is bounded. In
  a nonstandard model, `{x | x < a}` for a nonstandard `a` is bounded, but infinite as a Lean
  set, since it contains every standard number. So the principles of the library state
  finiteness as boundedness, not with Lean's `Set.Finite`.

## The side condition: definability

A scheme such as $\Sigma^0_1$ induction is one axiom for each $\Sigma^0_1$ formula, and the
formula may contain _parameters_: names for fixed numbers and sets of the model. In the library a
"formula" is a Lean predicate `P : 𝔐.N → Prop`, and "`P` is $\Sigma^0_1$" is the statement that
some formula of the class defines it:

```lean decl=ReverseMath.Model.Definable
```

`𝔐.Formula k` is a formula of $L_2$ with `k` free number variables, whose parameters are numbers
of `𝔐` and sets in `𝔐.sets`. The classes are `𝚺⁰ s` and `𝚷⁰ s` (the arithmetical hierarchy),
`𝚺¹ s` and `𝚷¹ s` (the analytical hierarchy), `.arith` and `.all`
([`Syntax.FormulaClass`](lean:ReverseMath.Syntax.FormulaClass)). For a predicate of one variable,
`𝔐.DefinablePred c P` abbreviates `𝔐.Definable c fun v ↦ P (v 0)`.

The library's classes allow bounded quantifiers anywhere, not only innermost as in
[Simpson2009]. At level 1 this changes nothing: every such $\Sigma^0_1$ formula is equivalent in
$\mathsf{RCA}_0$ to one in Simpson's normal form `∃ m, θ` with `θ` bounded
(`RCA₀.sigma01_normalForm`, in [`RCA0.NormalForm`](lean:ReverseMath.RCA0.NormalForm)).

### How the side condition disappears

The theorems of [`RCA0.Basic`](lean:ReverseMath.RCA0.Basic) take the side condition as their last
argument, with a default proof: `(hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability)`. When a
proof does not supply `hP`, Lean runs the tactic
[`rm_definability`](lean:ReverseMath.Meta.Definability). The tactic reads the predicate one
symbol at a time, the way a paper proof checks that a formula is $\Sigma^0_1$:

- connectives combine the classes of their parts;
- a bounded quantifier does not raise the class;
- an unbounded `∃` in front of a $\Sigma^0_1$ formula gives a $\Sigma^0_1$ formula (dually, `∀` in
  front of a $\Pi^0_1$ formula gives a $\Pi^0_1$ formula);
- functions of the model and functions with a $\Sigma^0_1$ graph may occur in terms;
- `t ∈ X` is an atomic formula once a hypothesis `X ∈ 𝔐.sets` is in context.

The tactic builds a proof term, which Lean's kernel checks like every other proof, so the tactic
needs no trust.

```figure pipeline
```

## $\Delta^0_1$ comprehension

**On paper.** For $\varphi$ a $\Sigma^0_1$ formula and $\psi$ a $\Pi^0_1$ formula, in which $X$
does not occur free,

$$\forall n\,(\varphi(n) \leftrightarrow \psi(n)) \rightarrow \exists X\,\forall n\,(n \in X \leftrightarrow \varphi(n)).$$

**In Lean.** One predicate `P` stands for both formulas. It must be definable by a
$\Sigma^0_1$ formula (`hσ`) and by a $\Pi^0_1$ formula (`hπ`). Both side conditions have the
default proof `rm_definability`.

```lean decl=ReverseMath.RCA₀.setOf_mem
```

**In use.** For sets `X` and `Y` of the model, $\{x \mid x \in X \wedge x + 1 \notin Y\}$ is a set
(an example checked in `ReverseMathTest.lean`):

```lean
example (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem
```

The proof is one name. Lean matches the goal against the conclusion `{x | P x} ∈ 𝔐.sets`, which
fixes `P` as `fun x ↦ x ∈ X ∧ x + 1 ∉ Y`. Then it runs `rm_definability` twice, for `hσ` and for
`hπ`. The formula is the conjunction of an atomic formula and a negated atomic formula, with the
set parameters `X` and `Y`, which the hypotheses `hX` and `hY` place in the model. It has no
quantifiers, so it is $\Sigma^0_0$, hence both $\Sigma^0_1$ and $\Pi^0_1$. Without `hX` the side
condition fails, as it should: `X` could then be any subset of `𝔐.N`, for example the set of
standard numbers of a nonstandard model.

Bounded quantifiers do not raise the class either. The even numbers form a set, because
$\exists y \le x\, (x = y + y)$ is bounded
([`Examples.Tutorial`](lean:ReverseMath.Examples.Tutorial)):

```lean decl=ReverseMath.Tutorial.evens_mem
```

`RCA₀.exists_set` is the same principle as an existence statement, `∃ X ∈ 𝔐.sets, ∀ x, x ∈ X ↔
P x`. Its first consequences are `RCA₀.compl_mem`, `RCA₀.inter_mem`, `RCA₀.union_mem` and
`RCA₀.Iio_mem`: the sets of the model are closed under the Boolean operations and contain the
initial segments $\{x \mid x < a\}$.

## The least number principle

**On paper.** The $\Sigma^0_1$ least number principle $\mathsf{L}\Sigma^0_1$ ([Simpson2009],
§II.3): for $\varphi$ a $\Sigma^0_1$ formula,

$$\exists n\,\varphi(n) \rightarrow \exists n\,(\varphi(n) \wedge \forall m < n\,\neg\varphi(m)).$$

In $\mathsf{RCA}_0$ it follows from $\Sigma^0_1$ induction.

**In Lean.** The hypothesis `ha : P a` is the witness of $\exists n\,\varphi(n)$; the side
condition is again a default argument.

```lean decl=ReverseMath.RCA₀.least_number
```

The library derives it from $\Sigma^0_1$ induction at the level of schemes. Over the basic
axioms, induction for a class of formulas is equivalent to the least number principle for the
same class (`iSigma0_iff_lSigma0`, in
[`Theories.Induction`](lean:ReverseMath.Theories.Induction), after [HajekPudlak1993], Ch. I.2),
and `RCA₀` provides $\Sigma^0_1$ induction (`iSigma0_one`).

**In use.** Every nonempty set of the model has a least element:

```lean decl=ReverseMath.Tutorial.exists_least
```

`obtain ⟨a, ha⟩ := hne` takes a witness `a ∈ X` from the hypothesis that `X` is nonempty.
`(P := (· ∈ X))` names the predicate the principle is applied to, as a paper proof says "apply
$\mathsf{L}\Sigma^0_1$ to the formula $x \in X$". The side condition, that $x \in X$ is
$\Sigma^0_1$, is proved by `rm_definability` from `hX`.

Induction itself, `RCA₀.induction`, is used the same way. Its predicate may contain an unbounded
existential quantifier. In this example from the tutorial, a nonempty set `X` in which every
element has a larger element has elements above every `x`:

```lean decl=ReverseMath.Tutorial.exists_above
```

The induction formula $\exists y\,(y \in X \wedge x < y)$ is $\Sigma^0_1$. `refine` applies
induction and leaves two goals, the base case and the induction step, which are proved as on
paper.

## Primitive recursion

**On paper.** [Simpson2009], Theorem II.3.4: $\mathsf{RCA}_0$ proves that functions defined by
primitive recursion exist. A special case: for a number $a$ and a function $g$, there is a
function $f$ with

$$f(0) = a, \qquad f(n+1) = g(n, f(n)).$$

In $L_2$ a function is a set of pairs. In the library a function of `𝔐` is a Lean function
`f : 𝔐.N → 𝔐.N` whose graph $\{\langle n, f(n)\rangle \mid n\}$ is a set of the model, written
`f ∈ 𝔐.funs` (`Model.funs`, in [`RCA0.Functions`](lean:ReverseMath.RCA0.Functions)). It is
applied and composed as any Lean function.

**In Lean.** The step `g` may be any Lean function whose graph is definable
(`Model.DefinableFn`: the graph is $\Sigma^0_1$ with parameters). `rm_definability` proves this
when `g` is a term or built from functions of the model.

```lean decl=ReverseMath.RCA₀.primrec statement
```

**In use.** Every model of $\mathsf{RCA}_0$ has a factorial function:

```lean decl=ReverseMath.Tutorial.exists_factorial
```

`(g := fun n y ↦ (n + 1) * y)` gives the recursion step. It is a term of the language, so its
graph is definable and the side condition disappears.

**The proof.** The paper proof has three steps.

1. By $\Sigma^0_1$ induction on $n$, there is a _computation sequence_
   $\langle f(0), \dots, f(n)\rangle$: a finite sequence of length $n + 1$ that starts with $a$
   and follows the recursion.
2. Two computation sequences agree where both are defined (again by induction).
3. So $f(n) = y$ holds iff some computation sequence of length $n + 1$ ends with $y$, a
   $\Sigma^0_1$ formula. A function with a $\Sigma^0_1$ graph has a $\Delta^0_1$ graph: since
   $f(n) \ne y$ iff $\exists z\,(f(n) = z \wedge z \ne y)$, the graph is also $\Pi^0_1$. So
   the graph exists by $\Delta^0_1$ comprehension.

Finite sequences are represented by numbers, in Foundation's coding of hereditarily finite sets.
[`Seq s`](lean:FFL.FirstOrder.Arithmetic.Seq) says that `s` codes a sequence,
[`lh s`](lean:FFL.FirstOrder.Arithmetic.lh) is its length and
[`znth s i`](lean:FFL.FirstOrder.Arithmetic.znth) its `i`-th entry. They are available in every
model of $\mathsf{RCA}_0$ because its first-order part satisfies $\mathsf{I}\Sigma_1$
(`RCA₀.models_ISigma1`).

The Lean proof follows the three steps:

```lean decl=ReverseMath.RCA₀.primrec
```

| step | on paper                                                                   | in Lean                                                                                                                                                                              |
| ---- | -------------------------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| 1    | a computation sequence of length $n + 1$ exists, by $\Sigma^0_1$ induction | `hex`, by `induction (P := fun n ↦ ∃ s, IsPrimrecSeq a g n s)`                                                                                                                       |
|      | the induction formula is $\Sigma^0_1$                                      | `simp only [isPrimrecSeq_iff]` unfolds the auxiliary structure `IsPrimrecSeq` into a conjunction; `rm_definability` does the rest                                                    |
|      | "let $s_n$ be such a sequence"                                             | `choose s hs using hex`: a Lean function `s`, picked by choice in Lean's logic                                                                                                       |
| 2    | computation sequences agree                                                | the lemma `IsPrimrecSeq.znth_eq`, private to the file, used in `hgraph` and `hsucc`                                                                                                  |
| 3    | the graph of $f$ is $\Sigma^0_1$                                           | `hgraph`: first `h`, the $\Sigma^0_1$ relation "some computation sequence for `x` ends with `y`", by `rm_definability`; then `h.of_iff` transfers definability to `y = znth (s x) x` |
|      | the recursion equations                                                    | `(hs 0).znth_zero` and `hsucc`                                                                                                                                                       |
|      | the graph is a set                                                         | `fun_mem hgraph` ($\Delta^0_1$ comprehension for graphs, `RCA₀.fun_mem`)                                                                                                             |

Step 3 shows a pattern that recurs in the library. The function `fun n ↦ znth (s n) n` is defined
in Lean, with `s` picked by choice, which the model knows nothing about. It belongs to the model
because its graph agrees with a definable relation (`Model.Definable.of_iff`). The choice happens
in Lean's logic, the metatheory; what the model must contain is checked through definability.

## What to try next

- **Read the tutorial.** [`Examples.Tutorial`](lean:ReverseMath.Examples.Tutorial) continues
  this tour: $\Sigma^0_1$ bounding, countermodels, a reversal beside its paper proof, and a
  template for stating a new reversal.
- **Break a side condition.** In the example $\{x \mid x \in X \wedge x + 1 \notin Y\}$, replace
  the formula by the projection $\exists y\, (\langle x, y\rangle \in X)$. It is $\Sigma^0_1$,
  but in general not $\Pi^0_1$: in the model of the computable sets some projection of a set is
  not a set. So `RCA₀.setOf_mem` must fail, with an error from `rm_definability`. In
  $\mathsf{ACA}_0$ the same set exists by `ACA₀.setOf_mem` (`Tutorial.projection_mem`).
  `rm_definability?` prints the proof term it finds when it succeeds.
- **Prove a bounding statement.** `RCA₀.bounding` is $\Sigma^0_1$ bounding
  $\mathsf{B}\Sigma^0_1$: if every $x < a$ has a witness $y$, then a single bound $b$ works
  for all of them, in that every $x < a$ has a witness below $b$. The tutorial's
  `Tutorial.bounded_witnesses` applies it with the relation written out. Try it on a relation with an
  unbounded quantifier, such as $\exists z\,(y + z \in X)$.
- **Define a function by recursion.** Use `RCA₀.primrec` for $2^n$ or for the Fibonacci numbers
  (with a pair as state), and `RCA₀.exists_seq` to collect its first values in a finite sequence.
- **See a full reversal.** [König's lemma is arithmetical comprehension](/examples/konig/) builds
  a path through a tree with these tools.
