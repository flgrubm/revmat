---
title: '$\mathsf{WKL}_0$ does not prove $\mathsf{ACA}$: a countermodel'
summary: An ω-model of $\mathsf{WKL}_0$ that omits the halting set, built with the cone-avoidance basis theorem of Jockusch and Soare, with computability read as $\Delta^0_1$ definability and no oracle machines.
order: 7
group: Separations by countermodels
place:
  - system: ACA₀
    says: fails in the model
    open: true
  - system: WKL₀
    says: holds in the model
---

To show that a system $T$ does not prove a principle $P$, written $T \nvdash P$, one needs a
model of $T$ in which $P$ fails. For the systems between $\mathsf{RCA}_0$ and $\mathsf{ACA}_0$
the models of choice are ω-models: models whose numbers are the true natural numbers, so that
only the family of sets varies. This page builds an ω-model of $\mathsf{WKL}_0$ that does not
contain the halting set, and so is not a model of $\mathsf{ACA}_0$. The construction is a
forcing argument from computability theory, carried out in the library without Turing
machines with oracles.

| result                                                                  | paper                  | Lean                                       |
| ----------------------------------------------------------------------- | ---------------------- | ------------------------------------------ |
| cone-avoidance basis theorem                                            | [JockuschSoare1972]    | `Model.exists_isPath_not_mem_deltaClosure` |
| every non-computable set is omitted by some ω-model of $\mathsf{WKL}_0$ | [Simpson2009], §VIII.2 | `Model.exists_wkl₀_not_mem`                |
| $\mathsf{WKL}_0$ does not prove $\mathsf{ACA}$                          | [Simpson2009], §VIII.2 | `not_wkl₀_entails_aca`                     |
| $\mathsf{WKL}_0$ does not prove $\mathsf{ACA}_0$                        | [Simpson2009], §VIII.2 | `Zoo.not_wkl₀_entails_aca₀`                |

The final theorem, with `T ⊨ₛ P` meaning that every model of `T` has the property `P`
([`Entails`](lean:ReverseMath.Entails)):

```lean decl=ReverseMath.Zoo.not_wkl₀_entails_aca₀
```

Semantic consequence `⊨ₛ` agrees with provability by the completeness theorem for Henkin
semantics, which the library does not formalize. The separation is stated, and proved, for
models.

## ω-models and their closure properties

An ω-model has the standard natural numbers as its first-order part, so it is determined by its
family of sets $\mathcal{S} \subseteq \mathcal{P}(\mathbb{N})$ ([Simpson2009], §VIII.1):

```lean decl=ReverseMath.Model.omega
```

In an ω-model, induction holds for every formula, since the numbers are the true natural
numbers ([`Model.omega_inductionScheme`](lean:ReverseMath.Model.omega_inductionScheme)). So
the axioms that remain are the set-existence axioms, and each system becomes a closure property
of $\mathcal{S}$:

| system           | $\mathcal{S}$ is an ω-model iff                                                                      | Lean                      |
| ---------------- | ---------------------------------------------------------------------------------------------------- | ------------------------- |
| $\mathsf{RCA}_0$ | closed under $\Delta^0_1$ definability with parameters                                               | `Model.rca₀_omega_iff`    |
| $\mathsf{WKL}_0$ | as for $\mathsf{RCA}_0$, and every infinite binary tree in $\mathcal{S}$ has a path in $\mathcal{S}$ | `wkl₀_iff_of_rca₀`, `WKL` |
| $\mathsf{ACA}_0$ | closed under arithmetical definability with parameters                                               | `Model.aca₀_omega_iff`    |

```lean decl=ReverseMath.Model.rca₀_omega_iff
```

```lean decl=ReverseMath.Model.aca₀_omega_iff statement
```

In the terms of computability theory, the ω-models of $\mathsf{RCA}_0$ are the Turing ideals
(families closed under joins and under computing one set from another), those of
$\mathsf{WKL}_0$ the Scott ideals (Turing ideals that contain a path through each of their
infinite binary trees), and those of $\mathsf{ACA}_0$ the Turing ideals closed under the Turing
jump.

## The plan

The halting set is the set of codes of programs that halt on input $0$. It is $\Sigma^0_1$
without parameters, so every ω-model of $\mathsf{ACA}$ contains it:

```lean decl=ReverseMath.Model.haltingSet
```

```lean decl=ReverseMath.Model.haltingSet_mem_of_aca
```

It is not computable, by Mathlib's undecidability of the halting problem:

```lean decl=ReverseMath.Model.not_computablePred_haltingSet statement
```

So it suffices to build an ω-model of $\mathsf{WKL}_0$ that omits the halting set. The library
builds one that omits any given non-computable set $C$ ([Simpson2009], §VIII.2):

```lean decl=ReverseMath.Model.exists_wkl₀_not_mem
```

```lean decl=ReverseMath.not_wkl₀_entails_aca
```

`not_entails_of_model` is the step "a countermodel refutes semantic consequence". The next
sections, up to the one on low sets, prove `Model.exists_wkl₀_not_mem`.

## Computability as definability

"Computable from $A_1, \dots, A_k$" usually means: computed by a Turing machine with oracle
$A_1 \oplus \dots \oplus A_k$. A set is computable from an oracle iff it and its complement
are computably enumerable in the oracle, that is, iff it is $\Delta^0_1$-definable in
$\mathbb{N}$ with $A_1, \dots, A_k$ as set parameters. The library takes the second form as the
definition:

```lean decl=ReverseMath.Model.deltaClosure
```

So `deltaClosure 𝓐` is the family of sets computable from finitely many members of `𝓐`, the
Turing ideal generated by `𝓐`. The construction needs four of its properties, and each is a
statement about formulas:

| property                                                                                         | Lean                           |
| ------------------------------------------------------------------------------------------------ | ------------------------------ |
| it is an ω-model of $\mathsf{RCA}_0$                                                             | `Model.deltaClosure_rca₀`      |
| without parameters, it is the computable sets                                                    | `Model.deltaClosure_empty`     |
| of an increasing union, it is the union of the closures (a formula has finitely many parameters) | `Model.deltaClosure_iUnion`    |
| of a countable family, it is countable (there are countably many formulas)                       | `Model.countable_deltaClosure` |

Machines enter only without oracles, to connect with Mathlib's computability.
`Model.deltaClosure_empty` identifies $\Delta^0_1$ definability without parameters with
Mathlib's `ComputablePred`, through Foundation's theorem that the $\Sigma_1$ formulas define
exactly the computably enumerable relations. The halting set is defined with Mathlib's codes of
partial recursive functions.

### Why not oracle machines

The textbook proof of $\mathsf{WKL}_0 \nvdash \mathsf{ACA}_0$ uses the low basis theorem
([Simpson2009], §VIII.2), which is stated with oracle machines, the use of a computation (the
part of the oracle it reads), and the Turing jump. Mathlib has relative computability
(`Nat.RecursiveIn`) but no codes for oracle machines. So the library's design notes
([DESIGN.md, §5](https://github.com/flgrubm/revmat/blob/main/DESIGN.md#5-specific-decisions))
record the choice of the cone-avoidance basis theorem instead. Its proof needs two facts about
computations, and both become facts about definability:

- **Forcing is definable.** That a finite binary sequence forces a $\Sigma^0_1$ formula (defined
  below) is itself $\Sigma^0_1$, uniformly in the sequence
  ([`Model.definable_evalPN`](lean:ReverseMath.Model.definable_evalPN)).
- **The use principle is compactness.** A true $\Sigma^0_1$ statement about a set depends only
  on a finite part of the set
  ([`EvalPN.exists_of_iUnion`](lean:ReverseMath.EvalPN.exists_of_iUnion)).

From computability theory, Mathlib then supplies only the non-computability of the halting set.

## The cone-avoidance basis theorem

> **Theorem** ([JockuschSoare1972]). Let $C$ be a set that is not computable from the countable
> family $\mathcal{A}$. Every infinite binary tree computable from $\mathcal{A}$ has a path $P$
> such that $C$ is not computable from $\mathcal{A}$ and $P$ together.

The sets that compute $C$ form the cone above $C$, and the path avoids this cone. In Lean:

```lean decl=ReverseMath.Model.exists_isPath_not_mem_deltaClosure
```

### The proof on paper

The idea is to choose the path by shrinking the tree of candidates, one step for each possible
way of computing $C$ from $\mathcal{A}$ and the path. Each step either rules that way out for
every path left in the tree, or shows that it would compute $C$ from $\mathcal{A}$ alone, which
is excluded.

The candidates at each step form a forcing condition: an infinite binary tree that is
$\Pi^0_1$ in $\mathcal{A}$. A stronger condition is a subtree. "$C$ is computable from
$\mathcal{A}$ and $P$" means that two $\Sigma^0_1$ formulas $\varphi, \psi$ over $\mathcal{A}$
and a new set variable $G$ define $C$ and its complement when $G$ is read as $P$. So there is
one requirement for each pair $(\varphi, \psi)$: they do not define $C$ and its complement.
There are countably many requirements.

A finite binary sequence $s$ **forces** $\varphi$ at $n$ if $\varphi$ holds at $n$ when every
atom $t \in G$ is read as "$s$ has a $1$ at $t$" and every atom $t \notin G$ as "$s$ has a $0$
at $t$". Forcing has four properties:

- it is $\Sigma^0_1$ in $\mathcal{A}$, uniformly in $s$ and $n$;
- it is preserved by extending $s$;
- it is sound: what $s$ forces holds for every set that $s$ is an initial segment of;
- it is complete for $\Sigma^0_1$ formulas: by the use principle, what holds of $P$ is forced
  by a long enough initial segment of $P$.

Given a condition $T$ and a requirement $(\varphi, \psi)$, one of four cases applies:

1. For some $n \in C$, the nodes of $T$ that do not force $\varphi$ at $n$ have every length.
   They form a subcondition all of whose paths make $\varphi$ false at $n$, by completeness;
   the requirement is met.
2. Symmetrically, for $\psi$ and some $n \notin C$.
3. Some node $\sigma$ of $T$ with nodes of every length above it forces both $\varphi$ and
   $\psi$ at some $n$. The nodes comparable with $\sigma$ form a subcondition all of whose
   paths make both true at $n$, by soundness; the requirement is met.
4. Otherwise $n \in C$ iff all nodes of $T$ of some length force $\varphi$ at $n$, and
   $n \notin C$ iff all nodes of some length force $\psi$ at $n$. Both conditions are
   $\Sigma^0_1$ in $\mathcal{A}$ (the nodes of a given length are finitely many), so $C$ is
   $\Delta^0_1$ in $\mathcal{A}$, which is excluded.

The two equivalences of case 4 hold because the other cases fail. If $n \in C$, case 1 fails,
so the nodes not forcing $\varphi$ at $n$ stop at some length, and all nodes of that length
force it. If conversely all nodes of some length force $\varphi$ at $n$ but $n \notin C$, then
case 2 fails too, and all nodes of some length force $\psi$. At the larger of the two lengths,
every node forces both, by preservation under extension; one of these nodes has nodes of every
length above it, so case 3 would apply. The equivalence for $\psi$ follows in the same way,
with the roles of cases 1 and 2 exchanged.

Meeting the requirements one after another gives a decreasing sequence of conditions. Each
has nodes of every length, so their intersection does too, and by König's lemma it has a path.
That path meets every requirement.

### The proof in Lean

The conditions:

```lean decl=ReverseMath.Model.PiTree
```

Formulas over `𝓐` and a new set variable are `Model.GFormula 𝓐`: Foundation's second-order
formulas whose set parameters are `Option 𝓐`, with `none` the new variable
([`OmegaModel.Forcing`](lean:ReverseMath.OmegaModel.Forcing)). The forcing relation reads the
positive atoms $t \in G$ and the negative atoms $t \notin G$ of the new variable separately,
through the split evaluation [`EvalPN`](lean:ReverseMath.EvalPN) of
[`OmegaModel.DeltaClosure`](lean:ReverseMath.OmegaModel.DeltaClosure). Beyond the length of
`s`, both readings are false. That is what makes forcing preserved by extension: a longer
sequence can only make more atoms true, never fewer.

```lean decl=ReverseMath.Model.Forces
```

Three of its four properties are lemmas:

```lean decl=ReverseMath.Model.definable_forces statement
```

```lean decl=ReverseMath.Model.Forces.mono statement
```

```lean decl=ReverseMath.Model.Forces.gEval statement
```

Completeness is a private lemma of the file, built on the compactness of $\Sigma^0_1$
evaluation:

```lean decl=ReverseMath.Model.GEval.exists_truncated statement
```

A requirement, for the truth `GEval φ P n` of `φ` at `n` with `P` for the new variable:

```lean decl=ReverseMath.Model.Req
```

The four cases are the lemma `exists_req` of
[`OmegaModel.ConeAvoidance`](lean:ReverseMath.OmegaModel.ConeAvoidance), with one named lemma
per case. The subconditions of cases 1 and 3 are
[`Model.PiTree.avoid`](lean:ReverseMath.Model.PiTree.avoid) and
[`Model.PiTree.cone`](lean:ReverseMath.Model.PiTree.cone). Each must be shown $\Pi^0_1$ in
`𝓐`; for `avoid`, this is where `definable_forces` is used.

The theorem for conditions then reads like the last paragraph of the paper proof:

```lean decl=ReverseMath.Model.PiTree.exists_isPath_not_mem_deltaClosure
```

- `T.exists_chain h𝓐 hC` is the decreasing sequence `S` of conditions meeting every
  requirement.
- [`exists_isPath_of_antitone`](lean:ReverseMath.exists_isPath_of_antitone) is König's lemma in
  $\mathbb{N}$: a path `P` through all of them.
- If `C` were $\Delta^0_1$ in `𝓐` and `P`, its two $\Sigma^0_1$ definitions would be formulas
  over `insert P 𝓐`. [`Model.exists_gFormula_of_realize`](lean:ReverseMath.Model.exists_gFormula_of_realize)
  rewrites them as formulas over `𝓐` and the new variable, read at `P`. That pair is a
  requirement, met by some `S e`, which `P` passes through.

The construction is not effective: Lean chooses the conditions with `Classical.choice`. The
theorem only asserts that a path exists, and the separation needs nothing more.

## The ω-model, in stages

### On paper

The cone-avoidance basis theorem adds one path to a family. The model is built by adding paths
one at a time, so that every tree of the final model gets a path and $C$ never enters.

Choose paths in stages, starting from no sets. At stage $j = \langle a, k\rangle$ take the
$k$-th set that is $\Delta^0_1$ in the paths chosen in the first $a$ stages. If it is an
infinite binary tree, add a path through it that keeps $C$ out of the $\Delta^0_1$ closure of
the paths chosen so far; this is the cone-avoidance basis theorem. The model is the
$\Delta^0_1$ closure of all chosen paths.

- **$\mathsf{RCA}_0$:** it is a $\Delta^0_1$ closure.
- **$\mathsf{WKL}$:** a tree in the model is $\Delta^0_1$ in finitely many paths, so in those of
  some stage $a$. It is the $k$-th such set for some $k$, and it receives a path at stage
  $\langle a, k\rangle \ge a$.
- **$C$ is omitted:** a set in the model is $\Delta^0_1$ in the paths of some stage, and by
  induction on the stages, $C$ is not.

### In Lean

The stages are a list of sets, built by recursion. `avoidingPath C 𝓐 T` is a path through `T`
avoiding the cone above `C` if one exists, and `∅` otherwise, so that sets that are not trees
need no case distinction. `enumDeltaClosure 𝓑 k` is the `k`-th set $\Delta^0_1$ in `𝓑`, and
`j.unpair` splits `j` into `(a, k)`:

```lean decl=ReverseMath.Model.stage
```

```lean decl=ReverseMath.Model.wklSets
```

The three properties are `Model.wklSets_rca₀` and two private theorems of
[`OmegaModel.ScottIdeal`](lean:ReverseMath.OmegaModel.ScottIdeal). Both private proofs rest on
[`Model.deltaClosure_iUnion`](lean:ReverseMath.Model.deltaClosure_iUnion):

```lean decl=ReverseMath.Model.deltaClosure_iUnion statement
```

It says that a set $\Delta^0_1$ in all the chosen paths is $\Delta^0_1$ in those of one stage,
because its two defining formulas mention only finitely many parameters.

## The other route: low sets

The library also proves the low basis theorem, the textbook route ([Simpson2009], §VIII.2;
[JockuschSoare1972]), and also without oracle machines: lowness is stated by definability.

```lean decl=ReverseMath.Model.Low
```

For $\mathcal{A} = \{A\}$ this says $(A \oplus P)' \le_T A'$: the jump $(A \oplus P)'$ is a
$\Sigma^0_1$ set in $A$ and $P$ to which every such set reduces, and $\Delta^0_2$ in $A$ means
computable from $A'$.

```lean decl=ReverseMath.Model.exists_isPath_low statement
```

```lean decl=ReverseMath.Model.exists_wkl₀_low
```

Here the model fails $\mathsf{ACA}_0$ for a different reason. An ω-model of $\mathsf{ACA}_0$
contains the $\Pi^0_2$ set [`Model.diagSet`](lean:ReverseMath.Model.diagSet), which a diagonal
argument shows is not $\Sigma^0_2$. A low set is $\Delta^0_2$, so no ω-model of low sets
contains it:

```lean decl=ReverseMath.Model.not_aca₀_of_low statement
```

```lean decl=ReverseMath.Model.not_aca₀_lowSets statement
```

The two routes give different information. The cone-avoidance model omits any one non-computable set
chosen in advance, which is what the first two items below need. The low model bounds the complexity
of every set in it, so it refutes every principle with a computable instance that has no low
solution. One of them is $\mathsf{COH}$, the existence of cohesive sets: there is a computable sequence of sets without a low
cohesive set ([`Model.not_coh_of_low`](lean:ReverseMath.Model.not_coh_of_low)). So $\mathsf{WKL}_0$ does
not prove $\mathsf{COH}$ (`not_wkl₀_entails_coh`), and hence does not prove Ramsey's theorem for pairs,
which implies it (`not_wkl₀_entails_rt2`).

## What to try next

- **No minimum ω-model of $\mathsf{WKL}_0$.** Since every non-computable set is omitted by
  some ω-model of $\mathsf{WKL}_0$, the sets common to all of them are the computable sets
  ([`Model.recSets_eq_sInter_wkl₀`](lean:ReverseMath.Model.recSets_eq_sInter_wkl₀)), which do
  not form a model of $\mathsf{WKL}_0$
  ([`Model.not_exists_minimum_wkl₀`](lean:ReverseMath.Model.not_exists_minimum_wkl₀)), in
  [`OmegaModel.Minimum`](lean:ReverseMath.OmegaModel.Minimum).
- **An exercise.** Show that $\mathsf{WKL}_0$ does not prove $\Sigma^0_1$ comprehension
  ([`Sigma01CA`](lean:ReverseMath.Sigma01CA)). Use the model of `Model.exists_wkl₀_not_mem`
  for the halting set, and `Model.definable_haltingSet`, which defines it by a $\Sigma^0_1$
  formula in every ω-model.
- **The Kreisel basis theorem.** Every infinite computable binary tree has a path that is
  $\Delta^0_2$
  ([`Model.exists_isPath_deltaDefinable_of_computablePred`](lean:ReverseMath.Model.exists_isPath_deltaDefinable_of_computablePred)).
- **The table of separations** in [`Theories.Zoo`](lean:ReverseMath.Theories.Zoo) derives
  many more from this one, such as $\mathsf{WKL}_0 \nvdash \mathsf{ATR}_0$ and
  $\mathsf{WKL}_0 \nvdash \mathsf{RT}^3_2$.
- **One level down:** [Heine–Borel and weak König's lemma](/examples/heine-borel/) separates
  $\mathsf{WKL}_0$ from $\mathsf{RCA}_0$ with the ω-model of the computable sets.
- **Further up:** the page on [β-models](/examples/beta-models/) builds an ω-model of $\mathsf{ATR}_0$
  that is not a model of $\Pi^1_1\text{-}\mathsf{CA}_0$.
