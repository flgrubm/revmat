---

title: From what you type to what the kernel checks
summary: How a line of reverse mathematics written in Lean becomes a proof term about real formulas of second-order arithmetic, what the tactic `rm_definability` contributes, and what Lean's kernel checks in the end.
order: 3
---

A proof in the library reads like a proof on paper: "work in $\mathsf{RCA}_0$; by
$\Delta^0_1$ comprehension, $\{x \mid x \in X \land x + 1 \notin Y\}$ is a set". On paper the
reader sees at a glance that the condition can be written as a $\Sigma^0_1$ formula and as a
$\Pi^0_1$ formula, which is what $\Delta^0_1$ comprehension asks for. In the library these two
side conditions are statements about formulas of Foundation's syntax of second-order
arithmetic, formulas that exist as data in Lean (Foundation is the Lean library of formalized
logic the library builds on). The tactic `rm_definability` proves them. Lean then turns the
whole line into a _proof term_, an explicit expression built from the theorems used, and Lean's
_kernel_, a small program that checks every proof, checks that term. This page follows one
example through these stages.

```figure pipeline
```

## The example

The example is the first one of the README, and it is compiled in `ReverseMathTest.lean`:

```lean
variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

example (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem
```

Each piece corresponds to something a reverse mathematician would write:

| Lean                       | meaning                                                                                           |
| -------------------------- | ------------------------------------------------------------------------------------------------- |
| `𝔐 : Model`                | a structure for the language $L_2$ of second-order arithmetic ([`Model`](lean:ReverseMath.Model)) |
| `𝔐.N`                      | its numbers, with `0`, `1`, `+`, `·`, `<`; possibly nonstandard                                   |
| `𝔐.sets`                   | its sets: a collection of subsets of `𝔐.N`, over which the set quantifiers range                  |
| `[RCA₀ 𝔐]`                 | `𝔐` is a model of $\mathsf{RCA}_0$ ("work in $\mathsf{RCA}_0$")                                   |
| `X Y : Set 𝔐.N`            | Lean sets of numbers; `hX : X ∈ 𝔐.sets` says that `X` is a set of the model                       |
| `{x \| x ∈ X ∧ x + 1 ∉ Y}` | a Lean set, written with Lean's own `∧`, `¬` and `∈`                                              |
| `RCA₀.setOf_mem`           | $\Delta^0_1$ comprehension in the form proofs use                                                 |

The statement mentions no formula. Because `𝔐` is an arbitrary model of $\mathsf{RCA}_0$, the
example proves that every model of $\mathsf{RCA}_0$, standard or not, contains this set for all
sets `X` and `Y` of the model.

## The strategy: a semantic core over a deep language

A formalization of a logic has to decide how its formulas exist inside the proof assistant.
There are two options:

- A _deep embedding_ makes formulas a datatype: a formula is a tree of symbols that Lean can
  inspect, and proofs are derivations in a formal calculus. This represents the logic exactly
  as a logic textbook defines it. But proving mathematics by building derivations in a formal
  calculus is impractical without a large layer of tactics.
- A _shallow embedding_ reuses the logic of the proof assistant: a statement about a model is a
  Lean proposition, proved like any other Lean theorem. This is convenient, but it has no
  formulas, so "$\Sigma^0_1$ comprehension" cannot be stated.

The library uses each where it works
([DESIGN.md, §3](https://github.com/flgrubm/revmat/blob/main/DESIGN.md#3-strategy-semantic-core-over-a-deep-language)).
Models and the proofs of the library's theorems are shallow; formulas and their classes are deep
(a deep proof calculus exists too, see [why the results mean what they say](/guide/trust/)):

| part                  | embedding            | in Lean                                                                                                                                                                                                                                    |
| --------------------- | -------------------- | ------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------ |
| models                | shallow              | a Lean structure `Model`; numbers are a Lean type, sets are Lean sets, so membership and extensionality are Lean's                                                                                                                         |
| statements and proofs | shallow              | Lean propositions about a model, proved in Lean's logic                                                                                                                                                                                    |
| systems and schemes   | shallow              | typeclasses on models, such as `RCA₀ 𝔐`, whose fields are the axiom schemes                                                                                                                                                                |
| formulas              | deep                 | Foundation's second-order formulas, [`FFL.SecondOrder.Semiformula`](lean:FFL.SecondOrder.Semiformula), an inductive datatype                                                                                                               |
| formula classes       | deep                 | inductive predicates on that datatype: [`IsBounded`](lean:ReverseMath.IsBounded), [`IsArithHier`](lean:ReverseMath.IsArithHier) for $\Sigma^0_n$ and $\Pi^0_n$, [`IsAnalHier`](lean:ReverseMath.IsAnalHier) for $\Sigma^1_n$ and $\Pi^1_n$ |
| truth                 | link between the two | Foundation's Tarski semantics, `Model.Realize`                                                                                                                                                                                             |

A model is a bundled Henkin structure ([Simpson2009], §I.2): a type of numbers with `0`, `1`,
`+`, `·`, `<`, together with a collection of subsets over which the set quantifiers range, not
necessarily all subsets.

```lean decl=ReverseMath.Model
```

The deep and the shallow parts meet in one definition. A Lean predicate `P` on numbers is
_definable_ in a class `c` if a formula of class `c`, with parameters from `𝔐`, defines it:

```lean decl=ReverseMath.Model.Definable
```

Its parts:

- `𝔐.Formula k` is Foundation's type of formulas with `k` number variables, whose free set
  variables are the sets of `𝔐` and whose free number variables are the numbers of `𝔐`. So the
  parameters of a formula are its free variables.
- `c.Mem φ` ([`FormulaClass.Mem`](lean:ReverseMath.FormulaClass.Mem)) says that `φ` belongs to
  the class `c`. It is a statement about the syntax of `φ`.
- `𝔐.Realize φ v` is the truth of `φ` in `𝔐` when its number variables take the values `v`.

The axiom schemes quantify over Lean predicates that come with a definability hypothesis, and a
system is a typeclass that bundles its schemes. A _typeclass_ is a Lean structure whose values
(instances) Lean finds by itself when a theorem needs one, so `[RCA₀ 𝔐]` in a theorem's arguments plays the
role of "work in $\mathsf{RCA}_0$":

```lean decl=ReverseMath.RCA₀
```

The induction and comprehension schemes are those of [Simpson2009], §I.7, with parameters. The
basic axioms are Foundation's $\mathsf{PA}^-$; [why the results mean what they
say](/guide/trust/) covers this and the other documented deviations from the book.

## What the elaborator does

Lean's _elaborator_ turns the source into a fully explicit term. For the example it finds the
model and the instance, creates the side conditions, and runs `rm_definability` on them.

### It finds the model and the instance

The conclusion of `RCA₀.setOf_mem` is `{x | P x} ∈ 𝔐.sets`:

```lean decl=ReverseMath.RCA₀.setOf_mem
```

Lean matches it against the statement of the example. This fixes `𝔐` and
`P := fun x ↦ x ∈ X ∧ x + 1 ∉ Y`. The argument `[RCA₀ 𝔐]` is found by _instance resolution_,
the search for a typeclass argument; here it comes from the `variable` line. With `[ACA₀ 𝔐]`
in context instead, resolution would find it through `ACA₀ extends RCA₀`, so every lemma about
$\mathsf{RCA}_0$ applies in $\mathsf{ACA}_0$ unchanged.

### The autoParams create the side conditions

The arguments `hσ` and `hπ` of `RCA₀.setOf_mem` are _autoParams_: arguments whose default value
is a tactic, here `by rm_definability`. The example gives no proof for them, so Lean opens two
goals, with `hX` and `hY` in context:

```lean
𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ x ∈ X ∧ x + 1 ∉ Y
𝔐.DefinablePred (𝚷⁰ 1) fun x ↦ x ∈ X ∧ x + 1 ∉ Y
```

and runs the tactic on each. A user who prefers can pass the proofs by position instead, as in
`RCA₀.setOf_mem hσ hπ`.

### `rm_definability` builds the proofs

[`rm_definability`](lean:ReverseMath.Meta.Definability) reads the predicate from the outside
in. At each subformula it looks at the _head symbol_, the outermost connective, quantifier,
relation or function symbol, and applies a closure lemma for that symbol. A closure lemma is a theorem of
the library, proved once, such as "the conjunction of two $\Sigma^0_1$ definable predicates is
$\Sigma^0_1$ definable". This way of working, dispatching on the head symbol, is that of
Mathlib's `fun_prop`. On the example the tactic takes these steps:

| subformula           | head  | lemma                                                        | class of the subformula                                              |
| -------------------- | ----- | ------------------------------------------------------------ | -------------------------------------------------------------------- |
| `x ∈ X ∧ x + 1 ∉ Y`  | `∧`   | `Model.DefinableFamily.and`                                  | $\Sigma^0_1$ (resp. $\Pi^0_1$)                                       |
| `x + 1 ∉ Y`          | `¬`   | `Model.DefinableFamily.not_sigma` (resp. `not_pi`)           | $\Sigma^0_1$ (resp. $\Pi^0_1$); the body is needed in the dual class |
| `x ∈ X`, `x + 1 ∈ Y` | `∈`   | `Model.Definable.mem`, a rule tagged `@[rm_definability]`    | bounded, so in every class                                           |
| `x`, `x + 1`         | terms | `Model.TermFn.var`, `Model.TermFn.add`, `Model.TermFn.const` | terms of $L_2$                                                       |

The lemmas come from three sources:

- **Connectives and quantifiers** are built into the tactic, with one lemma per class. A `¬`,
  or the left side of `→`, swaps $\Sigma$ and $\Pi$: that is why the body of `x + 1 ∉ Y` is
  needed in the dual class. An unbounded `∀` in a $\Sigma^0_n$ goal leaves a $\Pi^0_{n-1}$ goal
  for its body.
- **Atomic formulas and terms** are looked up by their head symbol among the lemmas tagged
  `@[rm_definability]` ([`Meta.Rules`](lean:ReverseMath.Meta.Rules)). Other modules add rules
  for their own notions, such as pairing or finite sequences.
- **Hypotheses are read, not rewritten.** The rule for `∈` needs `X ∈ 𝔐.sets`, and the tactic
  passes `hX` from the context to it as an argument. A hypothesis that a relation is definable
  is used in the same way, with its class converted where needed.

The tactic does not search. For each head symbol the only alternatives are its few rules, so
the cost is linear in the size of the formula. When the tactic fails, it names the atomic
formula it could not handle and what it tried. `rm_definability?` prints the term it found.

Each closure lemma constructs the formula explicitly. For an atom the formula is a single
constructor of Foundation's syntax. Here it is `.fvar ⟨X, hX⟩ t`, the formula $t \in X$, with
the set `X` of the model as a free set variable:

```lean decl=ReverseMath.Model.Definable.mem
```

For a conjunction the formula is Foundation's `φ ⋏ ψ`, and the constructor `IsArithHier.and`
proves that it lies in the class:

```lean decl=ReverseMath.Model.DefinableFamily.and
```

So the proof of the $\Sigma^0_1$ goal contains the formula $x \in X \land \neg(x + 1 \in Y)$
of $L_2$, with the sets $X$, $Y$ and the number $1$ of `𝔐` as free variables, and it shows
that this formula is $\Sigma^0_1$ and defines `P`.

## The result is an ordinary proof term

After elaboration the example is a term like any other. `#print` shows it (the instance
argument is implicit):

```lean
fun {𝔐} [RCA₀ 𝔐] {X Y} hX hY =>
  RCA₀.setOf_mem
    (Model.Definable.of_family
      (Model.DefinableFamily.and
        (Model.Definable.to_family (Model.Definable.mem hX (Model.TermFn.var 0)))
        (Model.DefinableFamily.not_sigma
          (Model.Definable.to_family
            (Model.Definable.mem hY (Model.TermFn.add (Model.TermFn.var 0) (Model.TermFn.const 1)))))))
    (Model.Definable.of_family
      (Model.DefinableFamily.and
        (Model.Definable.to_family (Model.Definable.mem hX (Model.TermFn.var 0)))
        (Model.DefinableFamily.not_pi
          (Model.Definable.to_family
            (Model.Definable.mem hY (Model.TermFn.add (Model.TermFn.var 0) (Model.TermFn.const 1)))))))
```

The term follows the table above: `and` at the top, `not_sigma` or `not_pi` below it, `mem`
at the atoms. Two lemmas in it are not in the table. The tactic proves every goal in a more
general form: for a _family_ of predicates indexed by sets, defined by one formula in which
these sets are free set variables
([`Model.DefinableFamily`](lean:ReverseMath.Model.DefinableFamily)). This form lets the same
lemmas handle formulas with free set variables, as in arithmetical transfinite recursion.
`Model.Definable.to_family` and `Model.Definable.of_family` convert between a predicate and
such a family. Nothing of the tactic remains in the term: it consists only of applications of
theorems of the library to the hypotheses `hX` and `hY`.

## What the kernel checks

Lean's _kernel_ is a small type checker, separate from the elaborator. When a theorem or
example is added, it checks that the term has the stated type:

- each lemma is applied to arguments of the right types, for instance `Model.Definable.mem` to
  a proof of `X ∈ 𝔐.sets`;
- the type of the whole term is the statement, up to unfolding of definitions: `Model.DefinablePred`
  unfolds to `Model.Definable` with one variable, and `x + 1 ∉ Y` is `¬(x + 1 ∈ Y)`;
- each lemma used was itself checked when it was declared, against the definitions of
  `Model.Definable`, `IsArithHier` and Foundation's syntax and semantics.

The kernel does not check three things:

- **The tactic.** `rm_definability` is a program that runs during elaboration, and it is not
  part of what one must trust. If it were wrong, it would fail or produce a term the kernel
  rejects; it cannot make a false statement provable. The same holds for `simp`, `omega` and
  every other tactic, and for the elaborator itself.
- **The meaning of the definitions.** The kernel checks the term against `RCA₀`,
  `Model.Definable` and `IsArithHier` as they are defined. Whether these definitions are
  Simpson's $\mathsf{RCA}_0$ and $\Sigma^0_1$ is for a reader to check, with help from the
  library; [why the results mean what they say](/guide/trust/) explains how.
- **Which axioms are acceptable.** The kernel accepts a proof that uses any declared axiom.
  `#print axioms` lists the axioms a theorem depends on. For this example, as for every
  headline result checked in `ReverseMathTest.lean`, they are Lean's standard `propext`,
  `Classical.choice` and `Quot.sound`.

In short: the tactic finds the formula, the proof term records it, and the kernel checks the
term. What is left to the reader is to accept the kernel and the axioms, and to check that the
statement and the definitions it uses mean what they should.

## See also

- [`Meta.Definability`](lean:ReverseMath.Meta.Definability): the tactic, with every case it
  handles, including set quantifiers in $\Sigma^1_n$ and $\Pi^1_n$ goals.
- [`Model.Definable`](lean:module:ReverseMath.Model.Definable): the closure lemmas.
- [`Examples.Tutorial`](lean:ReverseMath.Examples.Tutorial), §2 and §3: definability and
  proofs in $\mathsf{RCA}_0$ next to their paper versions.
- [DESIGN.md, §5](https://github.com/flgrubm/revmat/blob/main/DESIGN.md#5-specific-decisions):
  why the tactic is a dispatcher rather than an Aesop rule set, with measurements.
