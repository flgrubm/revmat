---
title: '$\mathsf{ATR}_0$ does not prove $\Pi^1_1\text{-}\mathsf{CA}_0$: β-models'
summary: A β-model is a family of sets that is never wrong about which orderings are well-orderings. A small β-model satisfies arithmetical transfinite recursion but not $\Pi^1_1$ comprehension.
order: 10
group: Separations by countermodels
place:
  - system: Π¹₁-CA₀
    says: fails in the model
    open: true
  - system: ATR₀
    says: holds in the model
---

$\mathsf{ATR}_0$ and $\Pi^1_1\text{-}\mathsf{CA}_0$ are the two strongest of the five main systems of
reverse mathematics. Every model of $\Pi^1_1\text{-}\mathsf{CA}_0$ is a model of $\mathsf{ATR}_0$
(`Pi11CA₀.toATR₀`). This page shows that the converse fails:

```lean decl=ReverseMath.not_atr₀_entails_pi11CA₀ statement
```

`T ⊨ₛ P` says that every model of `T` has the property `P`. So the theorem needs a countermodel, a
model of $\mathsf{ATR}_0$ in which $\Pi^1_1$ comprehension fails. It is an _ω-model_: its numbers
are the true natural numbers, and its sets are a family $\mathcal{S}$ of subsets of $\mathbb{N}$
(`Model.omega`). We have to choose $\mathcal{S}$ small enough that some set is missing, but not so
small that $\mathsf{ATR}_0$ fails.

Both systems are about well-orderings. $\mathsf{ATR}_0$ uses a well-ordering that is given.
$\Pi^1_1$ comprehension can decide which orderings are well-orderings. The first sections explain
these two sentences, and the rest of the page builds the model.

## Well-orderings, and how a model can be wrong about them

A linear ordering of natural numbers is a _well-ordering_ if it has no infinite descending sequence
$x_0 > x_1 > x_2 > \cdots$. Two examples besides the usual ordering:

- Put all even numbers before all odd ones: $0, 2, 4, \dots, 1, 3, 5, \dots$. This is a
  well-ordering. A descending sequence can step from the odd numbers to the even ones only once, and
  it has only finitely many steps before and after.
- Reverse the usual ordering: $\dots, 3, 2, 1, 0$. This is not a well-ordering, because
  $0, 1, 2, \dots$ is a descending sequence.

An ordering is coded by a set $X$ of pairs, where $\langle i, j\rangle \in X$ means $i \le_X j$. In
Lean, `LO X` says that `X` is a linear ordering, and `OrdLT X i j` says that $i <_X j$:

```lean decl=ReverseMath.Model.WF
```

```lean decl=ReverseMath.Model.WO
```

The definition of `WF` speaks of the functions _of the model_ `𝔐`. A descending sequence is itself an
infinite object. So $\mathcal{S}$ may contain an ordering $X$ that has descending sequences, but
contain none of these sequences. Then $X$ is a well-ordering for $\mathcal{S}$, although it is not
one. We say that $\mathcal{S}$ is wrong about $X$.

## Recursion along a well-ordering: $\mathsf{ATR}_0$

A formula is _arithmetical_ if its quantifiers range over numbers only, not over sets.
$\mathsf{ACA}_0$ says that every set defined by an arithmetical formula exists. So if $\Theta$ is
an arithmetical operation, which turns a set $Z$ into a set $\Theta(Z)$, then $\mathsf{ACA}_0$ can
apply it once. For example, $\Theta(Z)$ can be the set of programs that halt when they may ask
questions about $Z$.

$\mathsf{ATR}_0$ repeats such a step along any well-ordering, with access to all earlier results.
Take the ordering $0, 2, 4, \dots, 1, 3, 5, \dots$ and write $Y_j$ for the result at $j$:

- $Y_0 = \Theta(\emptyset)$, as nothing comes before $0$;
- $Y_2$ is $\Theta$ of the result $Y_0$, and $Y_4$ is $\Theta$ of $Y_0$ and $Y_2$ together;
- $Y_1$ is $\Theta$ of all the results $Y_0, Y_2, Y_4, \dots$ together, and then $Y_3$ follows.

Along $\dots, 3, 2, 1, 0$ this would make no sense: $Y_0$ needs $Y_1$, which needs $Y_2$, and so on
without a start. That is why the axiom asks for a well-ordering.

All results are put into one set $Y$, with $Y_j = \{n \mid \langle j, n\rangle \in Y\}$ as its
_column_ $j$. The set $Y$ is called the hierarchy of $\Theta$ along $X$. _Arithmetical transfinite
recursion_ says that it exists ([Simpson2009], Definition V.2.4):

```lean decl=ReverseMath.Model.IsHierarchy
```

```lean decl=ReverseMath.ATR
```

`colsBelow (OrdLT X) Y j` is the part of `Y` that consists of the columns before `j`, and
`UDefinablePred .arith Θ` says that `Θ` is given by an arithmetical formula. $\mathsf{ATR}_0$ is
$\mathsf{ACA}_0$ with this axiom.

One observation will be used below. To _find_ the hierarchy takes a long recursion, but to _check_ a
given $Y$ is easy: each column must be $\Theta$ of the columns before it. So "$Y$ is the hierarchy
of $\Theta$ along $X$" is an arithmetical condition on $Y$.

## Deciding which orderings are well-orderings: $\Pi^1_1$ comprehension

Let $X_0, X_1, X_2, \dots$ be a sequence of linear orderings. Which of them are well-orderings? The
statement "$X_n$ is a well-ordering" begins with a quantifier over all sets:

$$
\forall Y\; \big(Y \text{ is not a descending sequence in } X_n\big).
$$

A formula of this shape, $\forall Y$ followed by an arithmetical formula, is called $\Pi^1_1$. Its
negation has the shape $\exists Y$ followed by an arithmetical formula, and is called $\Sigma^1_1$.
_$\Pi^1_1$ comprehension_ says that every set defined by a $\Pi^1_1$ formula exists:

```lean decl=ReverseMath.Pi11CA₀
```

So $\Pi^1_1\text{-}\mathsf{CA}_0$ gives the set of all $n$ for which $X_n$ is a well-ordering. By
taking complements, it also gives every set that a $\Sigma^1_1$ formula defines.

The proofs below ask the question in a slightly different form. A _tree_ is a set of finite
sequences that contains all initial segments of its elements, and a _path_ is an infinite sequence
all of whose finite initial segments are in the tree. For example, the finite descending sequences
in $X_n$ form a tree, and its paths are the infinite descending sequences. "The tree $T_n$ has a
path" is a $\Sigma^1_1$ statement, and it stands for all of them: $\Pi^1_1$ comprehension is
equivalent to the statement that for every sequence of trees $T_0, T_1, \dots$ the set of all $n$
for which $T_n$ has a path exists ([Simpson2009], Lemma VI.1.1;
`RCA₀.treesWithPath_iff_pi11CA₀`).

## β-models

A family $\mathcal{S}$ of subsets of $\mathbb{N}$ is a _β-model_ if it has the following property:

> If some subset of $\mathbb{N}$ satisfies an arithmetical condition with parameters in
> $\mathcal{S}$, then some set in $\mathcal{S}$ satisfies it.

The parameters are the sets that the condition mentions. The library defines this for any model `𝔐`
in place of $\mathbb{N}$ with all its subsets, and then calls the family `𝓢` a _β-submodel_ of `𝔐`
([Simpson2009], Definition VII.1.11):

```lean decl=ReverseMath.Model.IsBetaSubmodel
```

`Θ` is the condition, and `𝔐.withSets 𝓢` is the model with the numbers of `𝔐` and the sets `𝓢`, so
its parameters come from `𝓢`. A β-model is a β-submodel of `Model.full`, the ω-model of all subsets
of $\mathbb{N}$.

**A β-model is not wrong about well-orderings.** Let $X \in \mathcal{S}$ be a linear ordering with a
descending sequence. "$Y$ is a descending sequence in $X$" is an arithmetical condition on $Y$ with
the parameter $X$, and some $Y$ satisfies it. So some $Y$ in $\mathcal{S}$ satisfies it too.

```lean decl=ReverseMath.Model.IsBetaSubmodel.wo statement
```

**Every β-model satisfies $\mathsf{ATR}_0$.** Let $X \in \mathcal{S}$ be a well-ordering for
$\mathcal{S}$, and $\Theta$ an arithmetical operation with parameters in $\mathcal{S}$.

1. $X$ is a true well-ordering, because $\mathcal{S}$ is not wrong about $X$.
2. So the hierarchy of $\Theta$ along $X$ exists, as a subset of $\mathbb{N}$.
3. "$Y$ is the hierarchy of $\Theta$ along $X$" is an arithmetical condition on $Y$ with parameters in
   $\mathcal{S}$. So some $Y$ in $\mathcal{S}$ satisfies it.

The rest of $\mathsf{ATR}_0$, arithmetical comprehension, holds for the same reason: for an
arithmetical formula $\varphi$, "$Y$ is the set of all $n$ with $\varphi(n)$" is an arithmetical
condition on $Y$.

The theorem in Lean is about any model `𝔐` of $\mathsf{ATR}_0$, and `Model.full` is one:

```lean decl=ReverseMath.Model.IsBetaSubmodel.atr₀ statement
```

**The argument stops at $\Pi^1_1$ comprehension.** Let $D$ be the set of all $n$ for which $X_n$ is a
well-ordering. The condition "$Y = D$" is not arithmetical in general, because to check it one has to
look for descending sequences among all sets. So the definition does not force $D$ into
$\mathcal{S}$. A β-model gives the right answer to each single question "is $X_n$ a well-ordering?",
but it need not contain the set of all the answers.

So it remains to find a β-model in which such a set of answers is missing.

## The plan: a model cannot contain its own code

A set $Z$ has countably many columns $Z_0, Z_1, Z_2, \dots$. So one set can _code_ a countable family
of sets, the family of its columns:

```lean decl=ReverseMath.Model.codedSets
```

**A model of $\mathsf{RCA}_0$ never contains its own code.** This is Cantor's diagonal argument.
Suppose that $Z$ codes the family $\mathcal{S}$ and belongs to it. Then the diagonal set
$\{n \mid n \notin Z_n\}$ can be computed from $Z$, so it belongs to $\mathcal{S}$. Hence it is a column
$Z_e$. But it differs from $Z_e$ at the number $e$.

```lean decl=ReverseMath.Model.notMem_codedSets
```

The countermodel comes from two models, one inside the other.

- $\mathcal{H}$ is the _smallest_ β-model of $\Pi^1_1\text{-}\mathsf{CA}_0$.
- $\mathcal{S}$ is a β-model whose code $Z$ belongs to $\mathcal{H}$.

Such an $\mathcal{S}$ satisfies $\mathsf{ATR}_0$, as every β-model does. If it also satisfied
$\Pi^1_1\text{-}\mathsf{CA}_0$, then it would contain all of $\mathcal{H}$, because $\mathcal{H}$ is the
smallest. In particular it would contain its own code $Z$, which is impossible.

The next two sections explain why $\mathcal{H}$ and $\mathcal{S}$ exist.

## The large model: the smallest β-model of $\Pi^1_1\text{-}\mathsf{CA}_0$

The _hyperjump_ of a set $W$ is a set that answers, for every tree computable from $W$, whether the
tree has a path. It also records, for each finite sequence, whether it is an initial segment of a
path. It is what $\Pi^1_1$ comprehension gives for the trees computable from $W$, when all subsets of
$\mathbb{N}$ are allowed as paths.

Start with the empty set and take hyperjumps again and again:
$\mathrm{HJ}(0) = \emptyset$, and $\mathrm{HJ}(n + 1)$ is the hyperjump of $\mathrm{HJ}(n)$. The model
$\mathcal{H}$ consists of all sets that are computable from some $\mathrm{HJ}(n)$:

```lean decl=ReverseMath.Model.hyperSets
```

**$\mathcal{H}$ is a β-model of $\Pi^1_1\text{-}\mathsf{CA}_0$.** The reason is the same for both
parts. Let $T$ be a tree computable from $\mathrm{HJ}(n)$ that has a path. Then $\mathrm{HJ}(n + 1)$
records which finite sequences are initial segments of paths, so one can compute a path from it: start
with the empty sequence, and extend it by one entry again and again, always to an initial segment of
some path. So a tree in $\mathcal{H}$ that has a path has one in $\mathcal{H}$. Since every
$\Sigma^1_1$ statement with parameters in $\mathcal{H}$ says that some tree in $\mathcal{H}$ has a
path, $\mathcal{H}$ is a β-model. And for a sequence of trees computable from $\mathrm{HJ}(n)$, the
set of those that have a path is computable from $\mathrm{HJ}(n + 1)$, so $\mathcal{H}$ satisfies
$\Pi^1_1$ comprehension (`Model.hyperSets_pi11CA₀`).

**$\mathcal{H}$ is the smallest.** Let $\mathcal{S}$ be any β-model of
$\Pi^1_1\text{-}\mathsf{CA}_0$, and $W \in \mathcal{S}$. By $\Pi^1_1$ comprehension, $\mathcal{S}$
contains the set of answers to "does this tree have a path in $\mathcal{S}$ that starts with this
finite sequence?", for the trees computable from $W$. As $\mathcal{S}$ is a β-model, these are the
true answers. So $\mathcal{S}$ contains the hyperjump of $W$. Hence it contains every
$\mathrm{HJ}(n)$ and all of $\mathcal{H}$.

In Lean ([Simpson2009], Corollary VII.1.10):

```lean decl=ReverseMath.Model.hyperSets_isBetaSubmodel statement
```

```lean decl=ReverseMath.Model.hyperSets_subset_of_isBetaSubmodel statement
```

## The small model: a coded β-model

We need a set $Z$ in $\mathcal{H}$ whose columns form a β-model. $\mathcal{H}$ satisfies
$\Pi^1_1\text{-}\mathsf{CA}_0$, and this is enough: $\Pi^1_1\text{-}\mathsf{CA}_0$ proves that every
set $X$ belongs to a _coded β-model_, a β-submodel that consists of the columns of one set $Z$.

```lean decl=ReverseMath.Model.CodedBetaModels
```

The set $Z$ is built column by column, starting with $X$. Every later step adds one new column, for
one of two purposes:

- **Closure.** The new column is computed from earlier ones, or is the Turing jump of an earlier one
  (the halting problem relative to it). This makes the family a model of $\mathsf{ACA}_0$.
- **Paths.** Earlier columns describe a tree. If the tree has a path, the new column is such a path.
  This makes the family a β-submodel.

The steps are arranged so that each such task has its turn. The question "does the tree have a
path?" at each step is $\Sigma^1_1$, and this is where $\Pi^1_1$ comprehension is used. The library
carries out the construction with a principle that $\Pi^1_1\text{-}\mathsf{CA}_0$ proves, strong
dependent choice (`Pi11CA₀.exists_strongDC_arith`), and obtains `Pi11CA₀.codedBetaModels`.

Applied inside $\mathcal{H}$, this gives $Z \in \mathcal{H}$ whose columns form a β-submodel
$\mathcal{S}$ of $\mathcal{H}$. Then $\mathcal{S}$ is a β-model: a condition with parameters in
$\mathcal{S}$ that some subset of $\mathbb{N}$ satisfies is satisfied by a set in $\mathcal{H}$, and so
by one in $\mathcal{S}$ (`Model.IsBetaSubmodel.trans`).

## The countermodel in Lean

All parts are now in place, and the proof is the plan from above ([Simpson2009], Corollary
VII.2.11):

```lean decl=ReverseMath.Model.exists_isBetaSubmodel_atr₀_not_pi11CA₀
```

| step                                                                                | in Lean                                                    |
| ----------------------------------------------------------------------------------- | ---------------------------------------------------------- |
| $\mathcal{H}$ contains a code $Z$ of a β-submodel $\mathcal{S}$                     | `Pi11CA₀.codedBetaModels`, for the model `omega hyperSets` |
| $\mathcal{S}$ is a β-model                                                          | `hyperSets_isBetaSubmodel.trans hβ`                        |
| $\mathcal{S}$ satisfies $\mathsf{ATR}_0$                                            | `hβ.atr₀`, since $\mathcal{H}$ satisfies $\mathsf{ATR}_0$  |
| with $\Pi^1_1$ comprehension, $\mathcal{S}$ would contain $\mathcal{H}$, and so $Z$ | `hyperSets_subset_of_isBetaSubmodel hβ' hZ`                |
| this is impossible                                                                  | `Model.notMem_codedSets`                                   |

Which set is missing from $\mathcal{S}$? Not all of the sets $\mathrm{HJ}(n)$ can be in $\mathcal{S}$,
because otherwise all of $\mathcal{H}$ would be. But $\mathrm{HJ}(0) = \emptyset$ is. So for some $n$,
$\mathcal{S}$ contains $W = \mathrm{HJ}(n)$ but not its hyperjump. For each single tree computable
from $W$, $\mathcal{S}$ is right about whether the tree has a path. It does not contain the set of
all these answers.

## Coded β-models are $\Pi^1_1$ comprehension

$\Pi^1_1\text{-}\mathsf{CA}_0$ proves that every set belongs to a coded β-model. The converse holds too,
so that over $\mathsf{ACA}_0$ the two are equivalent ([Simpson2009], Theorem VII.2.10):

```lean decl=ReverseMath.ACA₀.codedBetaModels_iff_pi11CA₀ statement
```

**The converse on paper.** Let $T_0, T_1, \dots$ be a sequence of trees. By assumption, some $Z$ codes
a β-model that contains the sequence. If $T_n$ has a path, then it has one in the β-model, that is,
among the columns of $Z$. So

$$
T_n \text{ has a path} \iff \exists e\; \big(\text{column } e \text{ of } Z \text{ is a path through }
T_n\big).
$$

On the left is a quantifier over sets, and on the right only a quantifier over numbers. So the
condition on $n$ is arithmetical, and $\mathsf{ACA}_0$ proves that the set of these $n$ exists. As
said above, this set for every sequence of trees gives $\Pi^1_1$ comprehension.

The equivalence also explains the countermodel. A β-model answers every single question about paths
correctly. To collect the answers to infinitely many questions, one needs the β-model as an object,
coded by a set. $\mathcal{H}$ contains such a code of $\mathcal{S}$, and $\mathcal{S}$ itself does not.

## What to try next

- **One step down.** $\mathsf{ACA}_0$ does not prove $\mathsf{ATR}_0$ (`not_aca₀_entails_atr₀`). The
  countermodel is the family of arithmetical sets. By the section on β-models, it is not a β-model.
- **One step up.** $\mathcal{H}$ shows in turn that $\Pi^1_1\text{-}\mathsf{CA}_0$ does not prove full
  second-order arithmetic (`not_pi11CA₀_entails_z₂`). It contains every $\mathrm{HJ}(n)$, but not the
  sequence of all of them as one set; see
  [`OmegaModel.Hyperjump`](lean:ReverseMath.OmegaModel.Hyperjump).
- **An exercise.** Show that every ω-model of $\mathsf{ACA}_0$ that is not a β-model is wrong about some
  ordering. [`Principles.AnalyticNormalForm`](lean:ReverseMath.Principles.AnalyticNormalForm) has
  what is needed: it turns a $\Sigma^1_1$ statement into the statement that a linear ordering is not a
  well-ordering.
- **Other separations.** [The cone-avoidance page](/examples/cone-avoidance/) builds an ω-model of
  $\mathsf{WKL}_0$ that is not a model of $\mathsf{ACA}_0$.
