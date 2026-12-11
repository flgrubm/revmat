---
title: '$\mathsf{RCA}_0$ does not prove $\mathrm{Con}(\mathsf{I}\Sigma_1)$: nonstandard models'
summary: A model of $\mathsf{RCA}_0$ in which the sentence $\mathrm{Con}(\mathsf{I}\Sigma_1)$ is false, built from Gödel's second incompleteness theorem and the $\Delta_1$-definable sets of a model of $\mathsf{I}\Sigma_1$; likewise $\mathsf{ACA}_0$ does not prove $\mathrm{Con}(\mathsf{PA})$.
order: 8
group: Separations by countermodels
place:
  - axiom: '$\mathrm{Con}(\mathsf{I}\Sigma_1)$'
    says: fails in the model
    open: true
  - system: RCA₀
    says: holds in the model
---

$\mathsf{RCA}_0$ does not prove $\mathrm{Con}(\mathsf{I}\Sigma_1)$, the arithmetical sentence that
says that the theory $\mathsf{I}\Sigma_1$ is consistent, and $\mathsf{ACA}_0$ does not prove
$\mathrm{Con}(\mathsf{PA})$. The library proves both by exhibiting a countermodel, a model of the
system in which the sentence is false:
[`not_rca₀_entails_con_isigma1`](lean:ReverseMath.not_rca₀_entails_con_isigma1) and
[`not_aca₀_entails_con_peano`](lean:ReverseMath.not_aca₀_entails_con_peano).

Most separations of the library use ω-models, whose numbers are the standard natural numbers
$0, 1, 2, \dots$ and which differ only in their sets. These two cannot: every countermodel to a
true consistency statement, such as $\mathrm{Con}(\mathsf{I}\Sigma_1)$ or
$\mathrm{Con}(\mathsf{PA})$, has nonstandard numbers. This page explains why, and how such a
model is built. It starts from a model $M$ of first-order arithmetic that Gödel's second
incompleteness theorem, taken from the Foundation library, provides, and adds to $M$ the sets
that $M$ can define.

## The statement on paper

For a theory $T$ of first-order arithmetic whose axioms form a recursive set,
$\mathrm{Con}(T)$ is the $\Pi^0_1$ sentence "no number codes a proof of $\bot$ from $T$".
Gödel's second incompleteness theorem says that a consistent such $T$ that contains
$\mathsf{I}\Sigma_1$ does not prove $\mathrm{Con}(T)$.

$\mathsf{RCA}_0$ is conservative over $\mathsf{I}\Sigma_1$ for arithmetical sentences, and
$\mathsf{ACA}_0$ over $\mathsf{PA}$ ([Simpson2009], Chapter IX). That is, an arithmetical
sentence (one without set variables) that $\mathsf{RCA}_0$ proves is already provable in
$\mathsf{I}\Sigma_1$. If $\mathsf{RCA}_0$ proved $\mathrm{Con}(\mathsf{I}\Sigma_1)$, then
$\mathsf{I}\Sigma_1$ would prove its own consistency, against Gödel's theorem. The same argument
works one level up. Hence:

- $\mathsf{RCA}_0 \nvdash \mathrm{Con}(\mathsf{I}\Sigma_1)$,
- $\mathsf{ACA}_0 \nvdash \mathrm{Con}(\mathsf{PA})$.

The conservation results rest on one construction ([Simpson2009], §IX.1; [HajekPudlak1993],
§I.2). Let $M$ be a model of $\mathsf{I}\Sigma_1$. A subset of $M$ is $\Delta_1$-definable with
parameters if it is defined over $M$ both by a $\Sigma_1$ formula and by a $\Pi_1$ formula, each
of which may mention fixed elements of $M$. Then $M$ together with these subsets is a model of
$\mathsf{RCA}_0$. If $M$ is a model of $\mathsf{PA}$, then $M$ together with all its definable
subsets is a model of $\mathsf{ACA}_0$. In both cases the first-order part, the numbers of the new
model, is $M$ itself. An arithmetical sentence speaks only about the numbers, so it is true in the
new model exactly when it is true in $M$.

## The statement in Lean

```lean decl=ReverseMath.not_rca₀_entails_con_isigma1 statement
```

Its sentence `conISigma1` is the consistency of $\mathsf{I}\Sigma_1$:

```lean decl=ReverseMath.conISigma1
```

The parts of the statement, from the inside out:

- `𝗜𝚺₁` is Foundation's theory [`ISigma 1`](lean:FFL.FirstOrder.Arithmetic.ISigma), in the
  language `ℒₒᵣ` of arithmetic ($0, 1, +, \cdot, <, =$).
- [`conISigma1`](lean:ReverseMath.conISigma1) is its consistency sentence.
  Foundation's [`Theory.consistent`](lean:FFL.FirstOrder.Theory.consistent) is the $\Pi_1$
  sentence "$\bot$ is not provable from $T$", written with Foundation's formalized provability
  predicate. It needs the axioms of $T$ to be $\Delta_1$-definable (the instance `T.Δ₁`), the
  formal counterpart of "recursively axiomatized". In every model of $\mathsf{I}\Sigma_1$ the
  sentence is true exactly when no element of the model codes a proof of $\bot$ from $T$
  ([`consistent.defined`](lean:FFL.FirstOrder.Arithmetic.Bootstrapping.consistent.defined)).
- A model `𝔐` of second-order arithmetic (a [`Model`](lean:ReverseMath.Model)) has a first-order
  part `𝔐.N`, its numbers, and a second-order part `𝔐.sets`, its sets. `𝔐.N↓[ℒₒᵣ] ⊧ σ` says
  that the numbers of `𝔐`, as a structure for `ℒₒᵣ`, satisfy the sentence `σ`. An arithmetical
  sentence has no set quantifiers, so this is also its truth in `𝔐` as a sentence of $L_2$, the
  language of second-order arithmetic ([`eval_toSecondOrder`](lean:ReverseMath.eval_toSecondOrder)).
- `T ⊨ₛ P` ([`Entails`](lean:ReverseMath.Entails)) says that every model `𝔐` of `T` has the
  property `P`. Here `T` is the class [`RCA₀`](lean:ReverseMath.RCA₀) of models of
  $\mathsf{RCA}_0$, and `P 𝔐` is the truth of `conISigma1` in `𝔐`.

So the theorem says: some model of $\mathsf{RCA}_0$ fails $\mathrm{Con}(\mathsf{I}\Sigma_1)$. By
the soundness theorem, a sentence false in some model of $\mathsf{RCA}_0$ is not provable in
$\mathsf{RCA}_0$, so a countermodel establishes
$\mathsf{RCA}_0 \nvdash \mathrm{Con}(\mathsf{I}\Sigma_1)$ in this sense. The library also has
soundness for a formal proof calculus of $\mathsf{RCA}_0$
([`Deduction.rca₀_sound`](lean:ReverseMath.Deduction.rca₀_sound)); see the last section, and
[Why the results mean what they say](/guide/trust/) for how `⊨ₛ` relates to provability.

## Why no ω-model can show this

An ω-model has the standard natural numbers $\mathbb{N}$ as its first-order part; only its family
of sets varies. In Lean it is [`Model.omega 𝓢`](lean:ReverseMath.Model.omega) for a family
`𝓢 : Set (Set ℕ)`. Many separations in reverse mathematics use ω-models. For example,
$\mathsf{RCA}_0$ does not prove arithmetical comprehension because the ω-model
[`Model.REC`](lean:ReverseMath.Model.REC) of the computable sets satisfies $\mathsf{RCA}_0$ but
not $\mathsf{ACA}_0$ ([`Model.not_aca₀_rec`](lean:ReverseMath.Model.not_aca₀_rec)). That
separation works because the two systems differ in which sets exist, and an ω-model can choose
its sets.

$\mathrm{Con}(\mathsf{I}\Sigma_1)$ mentions no sets, so this freedom does not help.
$\mathsf{I}\Sigma_1$ is true in $\mathbb{N}$, so it is consistent, and
$\mathrm{Con}(\mathsf{I}\Sigma_1)$ is a true $\Pi^0_1$ sentence about $\mathbb{N}$
([`consistent_nat`](lean:ReverseMath.consistent_nat)). Its truth in an ω-model depends only on the
numbers, which are those of $\mathbb{N}$. So every ω-model satisfies it, as the tutorial shows:

```lean decl=ReverseMath.Tutorial.omega_models_con_isigma1
```

A countermodel must therefore have nonstandard numbers. In it, some nonstandard number codes a
"proof" of $\bot$ from $\mathsf{I}\Sigma_1$. This "proof" has nonstandard length, so it
corresponds to no real proof.

## The paper proof

1. **Gödel.** By the second incompleteness theorem, $\mathsf{I}\Sigma_1$ does not prove
   $\mathrm{Con}(\mathsf{I}\Sigma_1)$, so $\mathsf{I}\Sigma_1 + \neg\mathrm{Con}(\mathsf{I}\Sigma_1)$
   is consistent. By the completeness theorem it has a model $M$.
2. **Expansion.** Let $\mathcal{S}$ be the subsets of $M$ that are $\Delta_1$-definable over $M$
   with parameters. Then $(M, \mathcal{S})$ is a model of $\mathsf{RCA}_0$. The basic axioms
   are true in $M$. For the two schemes, everything rests on one observation, the **key step**:
   a $\Sigma^0_1$ formula of $L_2$ whose set parameters are in $\mathcal{S}$ defines a $\Sigma_1$
   relation of $M$. The reason is that each atom $t \in X$ can be replaced by a $\Sigma_1$ or a
   $\Pi_1$ definition of $X$, whichever keeps the formula $\Sigma_1$; likewise for $\Pi^0_1$.
   From the key step:
   - $\Sigma^0_1$ induction in $(M, \mathcal{S})$ is an instance of $\Sigma_1$ induction in
     $M$, which holds because $M \models \mathsf{I}\Sigma_1$;
   - a set that is $\Sigma^0_1$ and $\Pi^0_1$ in $(M, \mathcal{S})$ is $\Sigma_1$ and $\Pi_1$
     in $M$, hence in $\mathcal{S}$: this is $\Delta^0_1$ comprehension.
3. **Conclusion.** The first-order part of $(M, \mathcal{S})$ is $M$, where
   $\mathrm{Con}(\mathsf{I}\Sigma_1)$ fails.

## The Lean proof

The proof combines two libraries. Foundation supplies first-order arithmetic, its models and
Gödel's theorem. This library supplies models of second-order arithmetic and the bridge that
turns a first-order model into one of them ([Building on Foundation](/guide/foundation/)).

```figure bridge
```

### Step 1: Gödel's second theorem gives a countermodel

```lean decl=ReverseMath.exists_model_not_con
```

For a consistent theory `T` with $\Delta_1$ axioms that extends $\mathsf{I}\Sigma_1$
(`[𝗜𝚺₁ ⪯ T]`), there is a model `M` of `T` in which `Con(T)` fails. The proof is by
contradiction. Suppose every model `M : Type` of `T` satisfied `Con(T)`. Then Foundation's
completeness theorem for arithmetic ([`Arithmetic.complete`](lean:FFL.FirstOrder.Arithmetic.complete))
would give a proof of `Con(T)` from `T`. Gödel's second incompleteness theorem, as Foundation
states it ([`consistent_unprovable`](lean:FFL.FirstOrder.Arithmetic.consistent_unprovable)), says
that there is none.

The model lives in `Type`, Lean's lowest universe of types, because `⊨ₛ` quantifies over models
there (`Model.{0}`). Foundation's completeness theorem is universe polymorphic: it can be used at
any universe. Used at `Type`, its hypothesis asks for `Con(T)` only in models in `Type`, so the
countermodel that the contradiction produces is in `Type` directly.

### Step 2: the sets are the Δ₁-definable subsets

```lean decl=ReverseMath.deltaSets
```

```lean decl=ReverseMath.Model.ofFirstOrder
```

[`deltaSets M`](lean:ReverseMath.deltaSets) is the family $\mathcal{S}$ of the paper proof.
`⟨𝚫, 1⟩` is the class $\Delta_1$ of Foundation's arithmetical hierarchy, and
`DefinablePred` allows parameters from `M`. [`Model.ofFirstOrder M`](lean:ReverseMath.Model.ofFirstOrder)
is the model $(M, \mathcal{S})$: numbers `M`, sets `deltaSets M`. It is defined for every
structure `M` for `ℒₒᵣ`; only the proof that it satisfies $\mathsf{RCA}_0$ needs
$M \models \mathsf{I}\Sigma_1$.

### Step 3: the key lemma

```lean decl=ReverseMath.Model.definable_realize_of_isArithHier statement
```

This is the key step of the paper proof. Its hypothesis
[`IsArithHier Γ s φ`](lean:ReverseMath.IsArithHier) says that the $L_2$ formula `φ` is in the
class $\Sigma^0_s$ (`Γ = 𝚺`) or $\Pi^0_s$ (`Γ = 𝚷`) of the library's arithmetical hierarchy, which
allows bounded quantifiers anywhere. The conclusion says that the relation `φ` defines in
`ofFirstOrder M` is $\Sigma_s$ or $\Pi_s$ in Foundation's hierarchy over `M`.

The level is the same, with one exception at level $0$, which
[`hierSym`](lean:ReverseMath.Model.hierSym) records by replacing level $0$ with $\Delta_1$. A
bounded formula of $L_2$ may contain an atom $t \in X$. Over `M` that atom becomes a $\Delta_1$
definition of $X$, which has an unbounded quantifier. So a bounded formula with set parameters
from $\mathcal{S}$ is $\Delta_1$ over `M`, but in general not bounded.

The proof is an induction on `IsArithHier`. An atom `t ∈ X` is $\Delta_1$ because `X` is in
`deltaSets M`. For the connectives and the bounded and unbounded quantifiers, Foundation's
definability classes have the same closure properties, with the same changes of level, as the
library's classes. Foundation's hierarchy also allows bounded quantifiers anywhere, so no
formula has to be put into prenex form, and the lemma needs no hypothesis on `M`.

### Step 4: `ofFirstOrder M` is a model of RCA₀

```lean decl=ReverseMath.Model.ofFirstOrder_rca₀
```

The class [`RCA₀`](lean:ReverseMath.RCA₀) has three fields, one per group of axioms:

- `basic`: the basic axioms are Foundation's $\mathsf{PA}^-$, which $\mathsf{I}\Sigma_1$
  contains.
- `sigma01_induction`: [`Model.ofFirstOrder_inductionScheme`](lean:ReverseMath.Model.ofFirstOrder_inductionScheme)
  applies the key lemma to the induction formula, which makes the predicate $\Sigma_1$ over `M`,
  and then Foundation's induction for $\Sigma_1$ predicates in `M`. The axioms of `𝗜𝚺₁` give
  induction only for prenex $\Sigma_1$ formulas, while the key lemma produces formulas with
  bounded quantifiers anywhere. Foundation passes between the two inside its own proofs, using
  the collection principle $\mathsf{B}\Sigma_1$.
- `delta01_comprehension`: given a predicate `P` defined by a $\Sigma^0_1$ formula `φ` and by a
  $\Pi^0_1$ formula `ψ`, the key lemma makes `P` both $\Sigma_1$ (`h₁`) and $\Pi_1$ (`h₂`) over
  `M`, hence $\Delta_1$ (`delta_iff_sigma_and_pi`), so `{x | P x}` is in `deltaSets M`.

Because this is an `instance`, Lean finds it by itself wherever it needs a model of
$\mathsf{RCA}_0$ of the form `ofFirstOrder M`. The converse holds as well: the first-order part of
every model of $\mathsf{RCA}_0$ satisfies `𝗜𝚺₁`
([`RCA₀.models_ISigma1`](lean:ReverseMath.RCA₀.models_ISigma1)). So the first-order parts of the
models of $\mathsf{RCA}_0$ are exactly the models of $\mathsf{I}\Sigma_1$, which is the semantic
content of the conservation theorem.

### Step 5: the separation

```lean decl=ReverseMath.not_rca₀_entails_con_isigma1
```

The proof is the conclusion of the paper proof. `exists_model_not_con 𝗜𝚺₁` gives `M`, the fact
`hM` that `M` satisfies `𝗜𝚺₁`, and the fact `hcon` that `Con(𝗜𝚺₁)` fails in `M`.
[`not_entails_of_model`](lean:ReverseMath.not_entails_of_model) refutes `⊨ₛ` with a single
countermodel. Its three arguments are the model `Model.ofFirstOrder M`; a proof that it satisfies
`RCA₀`, which `inferInstance` finds as `Model.ofFirstOrder_rca₀` using `hM`; and `hcon`. The last
needs no conversion, because the numbers of `ofFirstOrder M` are `M` by definition.

### The countermodel is nonstandard

```lean decl=ReverseMath.exists_nonstandard_rca₀_not_con statement
```

The model has an element that is not the value of any numeral $\underline{n} = 1 + \dots + 1$.
The argument is
[`exists_nonstandard_of_not_models`](lean:ReverseMath.exists_nonstandard_of_not_models). Suppose
every element of a model of $\mathsf{PA}^-$ were the value of a numeral. Then
$n \mapsto \underline{n}$ would be an isomorphism from $\mathbb{N}$ onto the model, so the model
would satisfy the same sentences as $\mathbb{N}$, including $\mathrm{Con}(\mathsf{I}\Sigma_1)$.

## ACA₀ does not prove Con(PA)

The same argument works one level up, with more sets. The sets are now all first-order definable
subsets, those that are $\Sigma_s$-definable with parameters for some $s$:

```lean decl=ReverseMath.arithSets
```

[`Model.ofFirstOrderArith M`](lean:ReverseMath.Model.ofFirstOrderArith) is `M` with these sets.
For `M ⊧ 𝗣𝗔` it is a model of $\mathsf{ACA}_0$
([`Model.ofFirstOrderArith_aca₀`](lean:ReverseMath.Model.ofFirstOrderArith_aca₀)), as follows:

- every arithmetical formula with parameters from `arithSets M` defines a relation that is
  $\Sigma_s$ over `M` for some $s$
  ([`Model.exists_definable_realize_of_isArith`](lean:ReverseMath.Model.exists_definable_realize_of_isArith),
  the analogue of the key lemma);
- so arithmetical comprehension holds by construction
  ([`Model.ofFirstOrderArith_comprehension`](lean:ReverseMath.Model.ofFirstOrderArith_comprehension));
- and arithmetical induction holds because `M` satisfies $\mathsf{I}\Sigma_s$ for every $s$
  ([`Model.ofFirstOrderArith_inductionScheme`](lean:ReverseMath.Model.ofFirstOrderArith_inductionScheme)).

The separation has the same two-line proof:

```lean decl=ReverseMath.not_aca₀_entails_con_peano
```

Here [`conPeano`](lean:ReverseMath.conPeano) is `(𝗣𝗔 : ArithmeticTheory).consistent`, and the
countermodel again has a nonstandard element
([`exists_nonstandard_aca₀_not_con`](lean:ReverseMath.exists_nonstandard_aca₀_not_con)).

## What to try next

- **A separation about sets.** The models `Model.ofFirstOrderArith M` also show that $\mathsf{ACA}_0$
  does not prove $\mathsf{ACA}_0'$, the statement that for every set $X$ and every number $n$ of the
  model, one set has the first $n$ Turing jumps of $X$ as its columns
  ([`not_aca₀_entails_aca₀Prime`](lean:ReverseMath.not_aca₀_entails_aca₀Prime)). For a nonstandard $n$,
  such a set for $X = \emptyset$ contains all standard jumps $\emptyset^{(q)}$, and then it is not
  first-order definable over `M`. Here too no ω-model can serve: in an ω-model every $n$ is standard,
  and $\mathsf{ACA}_0$ proves the existence of the first $n$ jumps for each standard $n$.
- **A separation about induction.** $\mathsf{RCA}_0^*$ is $\mathsf{RCA}_0$ with $\Sigma^0_1$
  induction weakened to induction for bounded formulas and the totality of $2^x$. It does not prove
  $\mathsf{RCA}_0$ ([`not_rca₀Star_entails_rca₀`](lean:ReverseMath.not_rca₀Star_entails_rca₀)), and
  no ω-model shows this, because in an ω-model induction holds for every formula. The countermodel
  is cut out of a nonstandard model of $\mathsf{RCA}_0$: take a nonstandard number $a$ and keep only
  the numbers below one of $a, 2^a, 2^{2^a}, \dots$, with standardly many exponentiations. Then the
  tower over $a$ can always be raised by one step, but not to the height $a$. The page
  [Below RCA₀](/examples/primes/) compares a theorem that $\mathsf{RCA}_0^*$ proves with one that it
  does not prove.
- **Non-derivability in the proof calculus.** Show that the formal calculus `𝗥𝗖𝗔₀` of the library
  does not derive the $L_2$ translation of `conISigma1`. Apply
  [`Deduction.rca₀_sound`](lean:ReverseMath.Deduction.rca₀_sound) to `Model.ofFirstOrder M` and
  translate truth with [`eval_toSecondOrder`](lean:ReverseMath.eval_toSecondOrder).
  [`Deduction.rca₀_not_proves_haltingComprehension`](lean:ReverseMath.Deduction.rca₀_not_proves_haltingComprehension)
  has the same shape, with an ω-model.
- **More induction.** For `M ⊧ 𝗜𝚺 n`,
  [`Model.ofFirstOrder_inductionScheme`](lean:ReverseMath.Model.ofFirstOrder_inductionScheme)
  already gives $\Sigma^0_n$ induction in `ofFirstOrder M`. With `exists_model_not_con` applied to
  `𝗜𝚺 n`, this would show that $\mathsf{RCA}_0 + \mathsf{I}\Sigma^0_n$ does not prove
  $\mathrm{Con}(\mathsf{I}\Sigma_n)$, provided Foundation supplies the instances that
  `exists_model_not_con` asks for.
- **Strictness of the induction hierarchy.** The library proves
  $\mathsf{I}\Sigma^0_{n+1} \to \mathsf{B}\Sigma^0_{n+1} \to \mathsf{I}\Sigma^0_n$
  ([`Theories.Collection`](lean:ReverseMath.Theories.Collection)), and two of these implications
  are proved strict. Over $\mathsf{RCA}_0^*$, $\mathsf{B}\Sigma^0_1$ does not imply
  $\mathsf{I}\Sigma^0_1$, by the cut above
  ([`not_rca₀Star_and_bSigma0_one_entails_iSigma0_one`](lean:ReverseMath.not_rca₀Star_and_bSigma0_one_entails_iSigma0_one)).
  And $\mathsf{RCA}_0$ does not prove $\mathsf{B}\Sigma^0_2$
  ([`Zoo.not_rca₀_entails_bSigma0_two`](lean:ReverseMath.Zoo.not_rca₀_entails_bSigma0_two)): the
  countermodel is `Model.ofFirstOrder K`, where `K` consists of the elements definable by
  $\Sigma_2$ formulas in a model `M` of `𝗣𝗔` in which `conPeano` fails
  ([`NonstandardModel.SigmaBounding`](lean:module:ReverseMath.NonstandardModel.SigmaBounding)).
  The next case, $\mathsf{RCA}_0 + \mathsf{B}\Sigma^0_2 \nvdash \mathsf{I}\Sigma^0_2$, and the
  levels above need further families of nonstandard models; the construction `Model.ofFirstOrder`
  reduces each to a model of first-order arithmetic.
