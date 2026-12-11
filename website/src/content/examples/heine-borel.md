---
title: Heine–Borel and weak König's lemma
summary: How the library codes the real numbers, proves the Heine–Borel covering lemma for [0, 1] equivalent to weak König's lemma over $\mathsf{RCA}_0$, and shows with the computable sets that $\mathsf{RCA}_0$ alone does not prove it.
order: 3
group: Equivalences
place:
  - system: WKL₀
    says: equivalent to the Heine–Borel covering lemma
    equivalent: true
---

Reverse mathematics asks which set-existence axioms a theorem of ordinary mathematics needs.
Often the answer is exact: the theorem follows from a principle, and over the weak base system
$\mathsf{RCA}_0$ the theorem proves the principle back. That converse is called a reversal. The
Heine–Borel covering lemma is the prototype: it follows from weak König's lemma and proves it
back. This page follows the result through the library: how the real numbers are coded, the
two directions of the equivalence, and the countermodel that shows that $\mathsf{RCA}_0$ alone
does not prove it.

| result                                                             | paper                            | Lean                              |
| ------------------------------------------------------------------ | -------------------------------- | --------------------------------- |
| Heine–Borel $\Leftrightarrow$ $\mathsf{WKL}$ over $\mathsf{RCA}_0$ | [Simpson2009], §IV.1             | `RCA₀.heineBorel_iff_wkl`         |
| $\mathsf{WKL}_0$ is $\mathsf{RCA}_0$ plus Heine–Borel              | [Simpson2009], §IV.1             | `wkl₀_iff_heineBorel`             |
| $\mathsf{RCA}_0$ does not prove Heine–Borel                        | [Simpson2009], §VIII.1 and §IV.1 | `Zoo.not_rca₀_entails_heineBorel` |

## The theorem on paper

- **Heine–Borel covering lemma for $[0,1]$.** If a sequence of open intervals $(a_n, b_n)$ with
  rational endpoints covers $[0,1]$, then finitely many of them already cover $[0,1]$.
- **Weak König's lemma, $\mathsf{WKL}$.** Every infinite tree of finite binary sequences has an
  infinite path. A tree is a set of finite sequences that contains every initial segment of
  each of its members; a path is an infinite sequence all of whose initial segments lie in the
  tree.

> **Theorem** ([Simpson2009], §IV.1). Over $\mathsf{RCA}_0$, the Heine–Borel covering lemma for
> $[0,1]$ is equivalent to $\mathsf{WKL}$. Hence $\mathsf{WKL}_0$, which is $\mathsf{RCA}_0$
> plus $\mathsf{WKL}$, is also $\mathsf{RCA}_0$ plus Heine–Borel.

$\mathsf{RCA}_0$ is the base system. It has basic arithmetic, induction for $\Sigma^0_1$
formulas (one existential number quantifier in front of a formula with only bounded
quantifiers), and comprehension for $\Delta^0_1$ formulas: a set exists if it is defined both
by a $\Sigma^0_1$ formula and by a $\Pi^0_1$ formula (one universal quantifier in front). Its
least ω-model, a model whose numbers are the true natural numbers, consists of the computable
sets, and the computable sets do not satisfy Heine–Borel. That is the separation at the end of
this page.

In Lean, the equivalence reads:

```lean decl=ReverseMath.RCA₀.heineBorel_iff_wkl
```

A theorem in the namespace `RCA₀` is stated for an arbitrary `𝔐 : Model` with an instance
`[RCA₀ 𝔐]`. A [`Model`](lean:ReverseMath.Model) is a structure for the language of
second-order arithmetic: a type `𝔐.N` of numbers, which may be nonstandard, and a family
`𝔐.sets` of subsets of `𝔐.N`. The instance `RCA₀ 𝔐` says that `𝔐` satisfies the axioms of
$\mathsf{RCA}_0$ ([`Theories.Basic`](lean:ReverseMath.Theories.Basic)). So the theorem says: in
every model of $\mathsf{RCA}_0$, Heine–Borel holds if and only if $\mathsf{WKL}$ holds.

This is a statement about models, not about proofs. The completeness theorem for second-order
logic with Henkin semantics, in which set quantifiers range over the model's sets rather than
over all subsets, makes it the same as provability in $\mathsf{RCA}_0$. The library states the
form with models; that completeness theorem is not formalized.

## Real numbers in a model of $\mathsf{RCA}_0$

Second-order arithmetic has only numbers and sets of numbers. Integers, rationals, reals and
functions are coded by them, as in [Simpson2009], §II.4:

| object                               | code                                                                         | Lean                                                                      |
| ------------------------------------ | ---------------------------------------------------------------------------- | ------------------------------------------------------------------------- |
| integer                              | a pair $\langle m, n\rangle$ of numbers, meaning $m - n$                     | [`ZCode`](lean:ReverseMath.ZCode), [module](lean:ReverseMath.Numbers.Int) |
| rational                             | a pair $\langle a, b\rangle$ of integer codes with $b > 0$, meaning $a / b$  | `qValid`, `QCode`, [module](lean:ReverseMath.Numbers.Rat)                 |
| real                                 | a sequence $(q_k)$ of rationals with $\lvert q_k - q_{k+i}\rvert \le 2^{-k}$ | `ModelReal`, [module](lean:ReverseMath.Numbers.Real)                      |
| function $\mathbb{N} \to \mathbb{N}$ | a set of pairs, the graph                                                    | `𝔐.funs`, [module](lean:ReverseMath.RCA0.Functions)                       |

The rationals of a model, `QCode 𝔐.N`, are the valid codes up to equality of fractions, so that
$1/2$ and $2/4$ are the same rational. They form an ordered field, so Mathlib's tactics `ring`,
`field_simp` and `linarith` work on them. A real number is a sequence of rational codes,
bundled with the facts that make it a real:

```lean decl=ReverseMath.ModelReal
```

The field `cauchy` says that the approximations converge at a known rate: $q_k$ is within
$2^{-k}$ of every later one. The field `mem_funs` makes the real an object of the model: the
sequence is a Lean function `𝔐.N → 𝔐.N`, and its graph must be a set of `𝔐`. A quantifier
`∀ x : ModelReal 𝔐` therefore ranges over the reals of the model, not over Lean's `ℝ`. In the
model of computable sets it ranges over the computable reals.

Order and equality are Simpson's. The real `x` is below `y` when at some index $k$ the
approximation $y_k$ exceeds $x_k$ by more than $2 \cdot 2^{-k}$, the sum of their errors:

```lean decl=ReverseMath.ModelReal.lt
```

and `x ≤ y` is `¬ y < x`.

The shape of these definitions decides what $\mathsf{RCA}_0$ can do with them. `x < y` asks
for one index $k$, so it is $\Sigma^0_1$; `x ≤ y` is its negation, so it is $\Pi^0_1$. In
general $\mathsf{RCA}_0$ cannot decide whether a real is below a rational: the test searches for
an approximation far enough from the rational, and if the real equals the rational, none is.
Both directions of the equivalence depend on these classes: step 4 of the first and step 1 of
the second.

The definability tactic [`rm_definability`](lean:ReverseMath.Meta.Definability) proves that a
predicate is defined by a formula of a given class, such as $\Sigma^0_1$. It reads formulas
built from operations on codes, so the library restates the comparisons at the level of codes,
in [`Numbers.RealCode`](lean:ReverseMath.Numbers.RealCode). For example, a real below a
rational:

```lean decl=ReverseMath.ModelReal.lt_ofQ_mk_iff_code statement
```

`ModelReal 𝔐` is not a quotient: two reals are equal when they are `=ℝ`
([`ModelReal.REq`](lean:ReverseMath.ModelReal.REq)), and the field laws hold up to `=ℝ`. The
quotient, a Mathlib ordered field, is [`RealQuot`](lean:ReverseMath.RealQuot).

## The statement in Lean

A sequence of open intervals is a function of the model whose `n`-th value is a pair code of
the two rational endpoints:

```lean decl=ReverseMath.IntervalSeq
```

`c.Covers n x` says that the `n`-th interval contains `x`:

```lean decl=ReverseMath.IntervalSeq.Covers
```

The covering lemma then says: if every real `x` with `0 ≤ x ≤ 1` lies in some interval, then
the intervals with index below some `N` already cover `[0, 1]`.

```lean decl=ReverseMath.HeineBorel
```

A finite subcover is taken to be an initial segment of the sequence. This loses nothing: a
finite set of indices is bounded, and the intervals below the bound include it. Weak König's
lemma, for comparison:

```lean decl=ReverseMath.WKL
```

Here `IsInfinite T` says that `T` is unbounded, and `IsPath T X` that every initial segment of
the characteristic function of `X` is a node of `T`
([`Principles.Trees`](lean:ReverseMath.Principles.Trees)). With both principles stated, the
second form of the theorem says that $\mathsf{WKL}_0$ is $\mathsf{RCA}_0$ plus Heine–Borel:

```lean decl=ReverseMath.wkl₀_iff_heineBorel statement
```

The conjunction is written `∃ _ : RCA₀ 𝔐, …` because its second part uses the first:
`HeineBorel 𝔐` speaks about the reals of `𝔐`, and these are defined only given the instance
`RCA₀ 𝔐`.

## $\mathsf{WKL}$ proves Heine–Borel

### On paper

The idea is to record, in a binary tree, the parts of $[0,1]$ that the cover has not yet
swallowed, revealing one more interval of the cover at each level of the tree. A path would be
a point of $[0,1]$ that no interval contains, so there is none. By $\mathsf{WKL}$ the tree is
then finite, and a tree that stops at level $N$ says that the first $N$ intervals cover
$[0,1]$.

In detail, let $(a_n, b_n)_n$ cover $[0,1]$. Read a binary sequence $\sigma$ of length $j$ as
the dyadic interval $I_\sigma = [v/2^j, (v+1)/2^j]$, where $v$ is the number with binary digits
$\sigma$. Let $T$ be the tree of the $\sigma$ such that for every $j \le |\sigma|$, the interval
of the initial segment of length $j$ lies in none of the intervals $(a_n, b_n)$ with $n < j$.

1. **$T$ is a set.** Membership compares rationals, with bounded quantifiers, so $T$ exists by
   $\Delta^0_1$ comprehension.
2. **$T$ has no path.** A path $b$ gives the real $x = \sum_i b_i 2^{-(i+1)}$ in $[0,1]$. Some
   $(a_n, b_n)$ contains $x$. The dyadic intervals of the initial segments of the path contain
   $x$ and shrink to it, so from some length $k > n$ on they lie in $(a_n, b_n)$. The initial
   segment of length $k$ is then not in $T$.
3. **$T$ is finite.** By $\mathsf{WKL}$, a tree without path is finite, so for some $N$ it has no
   node of length $N$.
4. **The first $N$ intervals cover $[0,1]$.** If $x$ lies in none of them, follow $x$ down the
   tree: at each level, the half of the current dyadic interval that contains $x$ lies in none
   of the first $N$ intervals, since $x$ is in it. This gives a node of length $N$.

Step 4 is an induction on the level. $\mathsf{RCA}_0$ has $\Sigma^0_1$ induction, and hence
$\Pi^0_1$ induction, but not induction for arbitrary statements, so the statement must be shown
to have one of these forms. It reads "there is a node of length $m$ whose interval contains
$x$". The existential quantifier is bounded, since the nodes of length $m$ are bounded, and it
stands in front of the $\Pi^0_1$ statement "$x$ lies in the interval". Over $\mathsf{RCA}_0$
the statement is therefore equivalent to a $\Pi^0_1$ one: moving the bounded quantifier inside
uses $\Sigma^0_1$ bounding, which $\mathsf{RCA}_0$ proves. $\Sigma^0_1$ bounding says that if
each number below a bound has a witness, then all these witnesses lie below one common bound.

### In Lean

The tree of the cover, with `DyCovered c n v j` the code-level test that the dyadic interval
$[v/2^j, (v+1)/2^j]$ lies in the `n`-th interval:

```lean decl=ReverseMath.RCA₀.coverTree
```

Step 1 is a proof of three lines. The first line records that the cover's sequence is a
definable function of the model. The second unfolds the definitions, so that membership in the
tree is a formula about codes. The third applies `RCA₀.setOf_mem`, which is $\Delta^0_1$
comprehension; its two side conditions, a $\Sigma^0_1$ and a $\Pi^0_1$ definition of the
predicate, are proved automatically by `rm_definability`.

```lean decl=ReverseMath.RCA₀.coverTree_mem
```

Step 2. The real of the path is built by
[`ModelReal.ofChain`](lean:ReverseMath.ModelReal.ofChain) from the initial segments of the
path, and its rational approximations are the left ends of their dyadic intervals.

```lean decl=ReverseMath.RCA₀.not_exists_isFunPath_coverTree statement
```

The path here is a function `f ∈ 𝔐.funs`, not a set. Over $\mathsf{RCA}_0$ the two forms of
$\mathsf{WKL}$ are equivalent ([`RCA₀.wkl_iff_wklFun`](lean:ReverseMath.RCA₀.wkl_iff_wklFun)),
and functions are easier to compute with.

Step 4, with the induction hypothesis written out. `InDy 1 x v m` says, at the level of codes,
that `x` lies in the dyadic interval $[v/2^m, (v+1)/2^m]$; `Exp.exp ⟪m, 1⟫` bounds the codes of
the binary sequences of length `m`, which is the bounded quantifier of the paper proof.

```lean decl=ReverseMath.RCA₀.exists_node_of_uncovered statement
```

The proof is `RCA₀.pi01_induction` on `m`. Its side condition, that the predicate is
$\Pi^0_1$, is again proved by `rm_definability`. The induction step is
[`RCA₀.exists_node_succ`](lean:ReverseMath.RCA₀.exists_node_succ): compare `x` with the
midpoint of the interval and append `0` or `1`.

The theorem puts the steps together:

```lean decl=ReverseMath.RCA₀.heineBorel_of_wkl
```

- `hnf`: `wkl_iff_wklFun.1 h` turns $\mathsf{WKL}$ into its form with function paths. Applied
  to the tree of the cover, it would give a path, which step 2 rules out. So the tree is not
  infinite.
- `hN`: `hT.isInfinite_iff` says that a binary tree is infinite iff it has nodes of every
  length, so some length `N` has no node (step 3).
- For a point `x` in none of the first `N` intervals, step 4 gives a node of length `N`, which
  contradicts `hN`.

## Heine–Borel proves $\mathsf{WKL}$

### On paper

The converse turns a tree into a cover. Suppose an infinite binary tree $T$ has no path. Place
the binary sequences on the Cantor set, so that each infinite binary sequence is a point and
each finite one an interval of points. Every infinite sequence leaves $T$ at some finite
length. The cover consists of an interval around each place where that happens, plus the gaps
of the Cantor set, and it covers $[0,1]$. No finite part of it does, because $T$ has nodes of
every length. That contradicts Heine–Borel, so $T$ has a path.

In detail, a binary sequence $\sigma$ of length $m$ gives the interval
$C_\sigma = [c_\sigma, c_\sigma + 3^{-m}]$, where $c_\sigma = \sum_{i<m} 2\sigma_i\, 3^{-(i+1)}$
has the ternary digits $2\sigma_i$. Removing the open middle third of $C_\sigma$ leaves
$C_{\sigma 0}$ and $C_{\sigma 1}$.

Let $T$ be an infinite binary tree, and suppose it has no path. The cover consists of

- for each binary $\sigma$, the open middle third of $C_\sigma$;
- for each binary $\sigma \notin T$, an open interval around $C_\sigma$, enlarged by
  $3^{-m}/2$ on each side.

1. **It covers $[0,1]$.** A point $x$ in no middle third lies in $C_\sigma$ for exactly one
   $\sigma$ of each length, and these $\sigma$ are the initial segments of one binary sequence.
   That sequence is not a path of $T$, so one of its initial segments $\sigma$ is outside $T$,
   and the interval around $C_\sigma$ contains $x$.
2. **No finite part covers $[0,1]$.** Number the intervals by pairs, $\langle\sigma, 0\rangle$
   for middle thirds and $\langle\sigma, 1\rangle$ for the enlarged intervals. An interval with
   index $n < N$ belongs to a sequence $\rho$ with $|\rho| \le 2n < 2N$. Take a node $\sigma$
   of $T$ of length $2N + 1$. Its point $c_\sigma$ is in no middle third of a shorter $\rho$,
   and in no enlarged interval of a $\rho \notin T$: such a $\rho$ is not an initial segment of
   $\sigma \in T$, so $C_\rho$ and the interval $C_{\sigma \restriction |\rho|}$ containing
   $c_\sigma$ are distinct intervals of the same length, at least $3^{-|\rho|}$ apart.

So Heine–Borel fails for this cover, and $T$ must have a path.

Step 1 is where $\mathsf{RCA}_0$ needs care. The binary sequence of $x$ must be a function of
the model, built digit by digit, and each digit says on which side of a middle third $x$ lies.
As explained with the reals above, $\mathsf{RCA}_0$ cannot decide in general whether a real lies
above or below a rational. Here it can: if $x$ is in no middle third, then "$x$ is above the
left end of the middle third" and "$x$ is below its right end" are both $\Sigma^0_1$, and
exactly one of them holds. So the next digit is $\Delta^0_1$, and the sequence exists by
primitive recursion.

### In Lean

The cover, with pair codes `⟪σ, 0⟫` and `⟪σ, 1⟫` as indices. `midLo σ` and `midHi σ` code the
ends of the middle third, and `enlLo σ` and `enlHi σ` those of the enlarged interval; every
other index gets the empty interval `(0, 0)`.

```lean decl=ReverseMath.RCA₀.cantorSeq
```

It is a function of the model as soon as `T` is a set
([`RCA₀.cantorSeq_mem_funs`](lean:ReverseMath.RCA₀.cantorSeq_mem_funs)), which makes it an
[`IntervalSeq`](lean:ReverseMath.IntervalSeq), `cantorCover T hT`.

The digit of step 1 is `pathBit x σ`. That it is a definable function of `σ` when `x` lies in no
middle third is the $\Delta^0_1$ argument above:

```lean decl=ReverseMath.RCA₀.pathBit_definableFn statement
```

Step 1:

```lean decl=ReverseMath.RCA₀.cantorCover_covers statement
```

Step 2, for one interval. The bound `2 * n < lh σ` comes from Foundation's coding of sequences,
in which a sequence with code `ρ` has length at most `2 ρ`, and from `ρ ≤ ⟪ρ, e⟫`.

```lean decl=ReverseMath.RCA₀.not_covers_cantorCover statement
```

The theorem:

```lean decl=ReverseMath.RCA₀.wkl_of_heineBorel
```

- `rw [wkl_iff_wklFun]` switches to function paths; `by_contra hnp` assumes there is none.
- `h (cantorCover T hT) (cantorCover_covers hT hnp)` applies Heine–Borel to the cover and
  returns `N` with the finite subcover property.
- `hbin.isInfinite_iff.1 hinf (2 * N + 1)` gives a node `σ` of length `2 N + 1`.
- The two `have`s show `0 ≤ c_σ ≤ 1`. The finite subcover then gives an interval with index
  `n < N` containing `c_σ`, which `not_covers_cantorCover` rules out; the closing `calc`
  checks its condition `2 n < 2 N + 1`.

## $\mathsf{RCA}_0$ does not prove Heine–Borel

### On paper

An ω-model has the standard natural numbers as its numbers, so it is determined by its family
of sets. The computable sets form an ω-model of $\mathsf{RCA}_0$, called $\mathrm{REC}$
([Simpson2009], §VIII.1). It fails $\mathsf{WKL}$, and so, by the equivalence, Heine–Borel.

The usual witness is Kleene's computable infinite binary tree without a computable path. The
library uses a shorter route, through $\Sigma^0_1$ separation: for any two disjoint $\Sigma^0_1$
sets $A_0$ and $A_1$, there is a set that contains $A_0$ and is disjoint from $A_1$.
$\mathsf{WKL}$ proves $\Sigma^0_1$ separation ([Simpson2009], §IV.4), and $\mathrm{REC}$ fails
it. Write $\varphi_e$ for the $e$-th partial computable function. The computably enumerable
sets $A_0 = \{e \mid \varphi_e(e) = 0\}$ and $A_1 = \{e \mid \varphi_e(e) = 1\}$ are
disjoint. If a computable $X$ contained $A_0$ and missed $A_1$, the index $e$ of its
characteristic function would satisfy
$e \in X \Rightarrow \varphi_e(e) = 1 \Rightarrow e \notin X$ and
$e \notin X \Rightarrow \varphi_e(e) = 0 \Rightarrow e \in X$.

### In Lean

Semantic consequence `T ⊨ₛ P` says that every model of `T` has the property `P`:

```lean decl=ReverseMath.Entails
```

The separation of Heine–Borel from $\mathsf{RCA}_0$:

```lean decl=ReverseMath.Zoo.not_rca₀_entails_heineBorel
```

If every model of $\mathsf{RCA}_0$ satisfied Heine–Borel, then by `RCA₀.heineBorel_iff_wkl`
every model of $\mathsf{RCA}_0$ would be a model of $\mathsf{WKL}_0$, against

```lean decl=ReverseMath.not_rca₀_entails_wkl₀
```

The countermodel is the ω-model of the computable sets, with Mathlib's `ComputablePred`:

```lean decl=ReverseMath.Model.recSets
```

```lean decl=ReverseMath.Model.REC
```

That it satisfies $\mathsf{RCA}_0$ is [`Model.rec_rca₀`](lean:ReverseMath.Model.rec_rca₀): a
$\Sigma^0_1$ formula with computable parameters defines a computably enumerable relation, by
Foundation's representation of these relations by $\Sigma_1$ formulas. The failure of
$\Sigma^0_1$ separation is the diagonal argument above, with Mathlib's codes
`Nat.Partrec.Code` for the $\varphi_e$:

```lean decl=ReverseMath.Model.not_sigma01Sep_rec
```

```lean decl=ReverseMath.Model.not_wkl₀_rec
```

The separation thus rests on three facts of different origin: the reversal of this page, the
implication $\mathsf{WKL} \Rightarrow \Sigma^0_1$ separation
([`WKL₀.sigma01Sep`](lean:ReverseMath.WKL₀.sigma01Sep)), and a theorem of computability
theory about $\mathrm{REC}$. The table of all separations is in
[`Theories.Zoo`](lean:ReverseMath.Theories.Zoo).

## What to try next

- **Other equivalents of $\mathsf{WKL}$** in the library: $\Sigma^0_1$ separation
  ([`RCA₀.wkl_iff_sigma01Sep`](lean:ReverseMath.RCA₀.wkl_iff_sigma01Sep)), bounded König's
  lemma ([`RCA₀.boundedKL_iff_wkl`](lean:ReverseMath.RCA₀.boundedKL_iff_wkl)), and the
  Heine–Borel theorem for compact metric spaces
  ([`RCA₀.compactHeineBorel_iff_wkl`](lean:ReverseMath.RCA₀.compactHeineBorel_iff_wkl)), whose
  reversal uses the one on this page.
- **Continuous functions on $[0,1]$.** $\mathsf{WKL}$ is also equivalent to each of the
  statements that every continuous function $[0,1] \to \mathbb{R}$ is uniformly continuous, is
  bounded, or has a maximum, in
  [`Principles.ContinuousReversals`](lean:ReverseMath.Principles.ContinuousReversals). The
  reversals again turn an infinite binary tree without a path into a counterexample, this time a
  continuous function.
- **Countable algebra.** $\mathsf{WKL}$ is equivalent to the existence of prime ideals in countable
  commutative rings with $0 \ne 1$
  ([`RCA₀.primeIdeal_iff_wkl`](lean:ReverseMath.RCA₀.primeIdeal_iff_wkl)), and to that of
  orderings of countable fields in which $-1$ is not a sum of squares
  ([`RCA₀.realFieldOrderable_iff_wkl`](lean:ReverseMath.RCA₀.realFieldOrderable_iff_wkl)). Both
  reversals go through $\Sigma^0_1$ separation. For maximal ideals in place of prime ideals,
  $\mathsf{WKL}_0$ is too weak: their existence is equivalent to arithmetical comprehension
  ([`RCA₀.maximalIdeal_iff_aca`](lean:ReverseMath.RCA₀.maximalIdeal_iff_aca)).
- **Reals without a rate.** The strength of the theorem depends on the coding of the reals. If a real is
  any Cauchy sequence of rationals, without the rate $2^{-k}$, then Heine–Borel is equivalent to
  $\mathsf{COH} + \mathsf{B}\Sigma^0_2$, a cohesiveness principle together with $\Sigma^0_2$ bounding
  ([`RCA₀.slowHeineBorel_iff`](lean:ReverseMath.RCA₀.slowHeineBorel_iff)), and $\mathsf{WKL}_0$ does not
  prove it, because it does not prove $\mathsf{COH}$
  ([`not_wkl₀_entails_coh`](lean:ReverseMath.not_wkl₀_entails_coh)).
- **Analysis at the level of $\mathsf{ACA}_0$**, with the same reals: monotone convergence
  ([`RCA₀.mct_iff_aca`](lean:ReverseMath.RCA₀.mct_iff_aca)), Cauchy completeness, least upper
  bounds of sequences and Bolzano–Weierstrass
  ([`RCA₀.bolzanoWeierstrass_iff_aca`](lean:ReverseMath.RCA₀.bolzanoWeierstrass_iff_aca)), in
  [`Principles.Analysis`](lean:ReverseMath.Principles.Analysis). The page on
  [least upper bounds](/examples/least-upper-bounds/) compares them with those of arbitrary definable
  classes of reals, which need $\mathsf{Z}_2$.
- **An exercise.** State the covering lemma for a closed interval $[a, b]$ with rational
  endpoints and derive it from `HeineBorel` by the affine map $x \mapsto a + (b - a)x$. The
  arithmetic of `ModelReal` and `QCode` is in
  [`Numbers.Real`](lean:ReverseMath.Numbers.Real) and
  [`Numbers.RealOrder`](lean:ReverseMath.Numbers.RealOrder).
- **Open territory.** Further equivalents of $\mathsf{WKL}$ in [Simpson2009], Chapter IV, are
  still to be formalized, among them: that every continuous function on a closed bounded interval
  has a Riemann integral (§IV.2), the uniqueness of the algebraic closure of a countable field
  (§IV.5), Brouwer's fixed point theorem (§IV.7) and the Hahn–Banach theorem for separable Banach
  spaces (§IV.9).
- **Separations by ω-models in depth:** [$\mathsf{WKL}_0$ does not prove
$\mathsf{ACA}$](/examples/cone-avoidance/) builds an ω-model of $\mathsf{WKL}_0$ that omits
  the halting set.
