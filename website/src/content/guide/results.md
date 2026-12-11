---

title: What is proved
summary: The library's results, system by system and then by theme, each with its Lean name and its place in the literature; what separates the systems, and what is not proved yet.
order: 2
---

Reverse mathematics asks which axioms a theorem needs. This page collects the answers that the
library proves. It first goes through the subsystems of second-order arithmetic from the weakest to
the strongest, and lists for each the theorems that are equivalent to its axiom, and then the
implications between the systems. Three themes that run across the systems follow: Ramsey's theorem,
well-ordering principles, and real numbers without a rate of convergence. The countermodels come
next; they show that a system does _not_ prove a theorem. The last section lists what is missing.

The figure shows how the systems are related, and where Ramsey's theorem for pairs and some of its
consequences lie between $\mathsf{RCA}_0$ and $\mathsf{ACA}_0$. An arrow leads down from a system to
one that it proves. Only the lines compare two systems: a higher box need not be the stronger one.
An outlined box is a principle, taken together with $\mathsf{RCA}_0$; its arrow into
$\mathsf{RCA}_0$ holds by definition and has no proof of its own.

Take $\mathsf{ACA}_0$ and $\mathsf{WKL}_0$. The arrow between them is heavy, because
$\mathsf{ACA}_0$ proves $\mathsf{WKL}_0$, but not conversely. The label says which _countermodel_
shows this: a model of $\mathsf{WKL}_0$ in which $\mathsf{ACA}_0$ fails, because the halting set is
not among its sets. The arrow from $\mathsf{ACA}_0$ to Ramsey's theorem $\mathsf{RT}^2_2$ is light,
because the library does not settle whether $\mathsf{RT}^2_2$ proves $\mathsf{ACA}_0$. This does not
mean that the question is open: by Seetapun's theorem, $\mathsf{RT}^2_2$ does not prove
$\mathsf{ACA}_0$, but the library has [not proved it yet](#not-proved-yet).

Where no path leads down from one box to another, the library proves no implication. For some pairs
it proves that there is none: for example, $\mathsf{WKL}_0$ does not prove $\mathsf{COH}$
(`not_wkl₀_entails_coh`).

In the labels, $\mathsf{REC}$ is the model of the computable sets and $\mathsf{ARITH}$ that of the
arithmetical sets. The [section on separations](#separations-and-their-countermodels) describes all
the countermodels. Boxes link to the sections with their theorems, arrows and labels to the proofs
in Lean.

```figure systems
```

## How to read the tables

Take König's lemma: every infinite, finitely branching tree has an infinite path. The system
$\mathsf{ACA}_0$ proves it. Its axiom is _arithmetical comprehension_, $\mathsf{ACA}$: every set of
numbers that is defined by an arithmetical formula, one without quantifiers over sets, exists. Would
a weaker axiom do? No, because conversely König's lemma proves $\mathsf{ACA}$, in the base system
$\mathsf{RCA}_0$, whose axioms correspond roughly to computable mathematics. Such a proof of an
axiom from a theorem is called a _reversal_. Together, the two directions say that König's lemma and
$\mathsf{ACA}$ are equivalent over $\mathsf{RCA}_0$:

```lean decl=ReverseMath.RCA₀.kl_iff_aca statement
```

Here `𝔐` is an arbitrary model of $\mathsf{RCA}_0$; [How the library is set
up](/guide/library/#reading-a-statement) explains the notation, [the subsystems](/guide/systems/)
gives the axioms of each system, and [an example page](/examples/konig/) goes through this proof.

Four conventions hold for all tables:

- **Base system.** Equivalences and implications between principles hold over $\mathsf{RCA}_0$,
  unless another system is named.
- **Place.** A number without a source, such as "Theorem III.7.2", is from [Simpson2009]. "From" a
  theorem means that the result follows from it, and a dash means that no reference is given.
- **Countable objects.** Second-order arithmetic has only numbers and sets of numbers. So all trees,
  orderings, groups, rings, fields and vector spaces are countable, and a complete separable metric
  space is given by a countable dense set of points. Rings are commutative, with $0 \neq 1$.
- **Standard and nonstandard numbers.** A model can have _nonstandard_ numbers, which are larger
  than each of $0, 1, 2, \dots$. "For each standard $n$" means one result for each of the usual
  numbers $n$. "For every number $n$ of the model" is a single statement that includes the
  nonstandard ones, and it can be stronger.

The module [`ReverseMath`](lean:module:ReverseMath) of the API documentation lists the same results
chapter by chapter.

## $\mathsf{RCA}_0$: the base system

$\mathsf{RCA}_0$ has comprehension for properties that are $\Delta^0_1$, that is, decidable relative
to given sets (`RCA₀.setOf_mem`), and induction for $\Sigma^0_1$ formulas (`RCA₀.induction`). Much
of elementary mathematics needs nothing more. The following theorems are proved in $\mathsf{RCA}_0$.

| theorem                                                                                                                                                               | Lean                                                                                                                                                                 | place                                   |
| --------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -------------------------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------------- |
| Functions can be defined by primitive recursion                                                                                                                       | `RCA₀.primrec`                                                                                                                                                       | Theorem II.3.4                          |
| For a $\Sigma^0_1$ formula $\varphi$ and a number $n$, the numbers $i < n$ with $\varphi(i)$ form a set                                                               | [`bounded_sigma01_comprehension`](lean:ReverseMath.RCA₀.bounded_sigma01_comprehension)                                                                               | Theorem II.3.9                          |
| The rational numbers form an ordered field, and so do the real numbers                                                                                                | `QCode.instField`, `RealQuot.instField`                                                                                                                              | Theorems II.4.2 and II.4.5              |
| The reals are uncountable: every sequence of reals misses some real                                                                                                   | `RCA₀.realUncountable`                                                                                                                                               | Theorem II.4.9                          |
| So are the complete separable metric spaces without isolated points                                                                                                   | `RCA₀.perfectUncountable`                                                                                                                                            | Corollary II.5.9                        |
| Baire category theorem: in a complete separable metric space, the intersection of a sequence of dense open sets is dense                                              | `RCA₀.baireCategory`                                                                                                                                                 | Theorem II.5.8                          |
| A code of a continuous function gives exactly one value at each point of its domain, up to equality of points                                                         | [`Defined.exists_hasValue`](lean:ReverseMath.MetricCode.ContCode.Defined.exists_hasValue), [`HasValue.unique`](lean:ReverseMath.MetricCode.ContCode.HasValue.unique) | §II.6                                   |
| Intermediate value theorem                                                                                                                                            | `RCA₀.intermediateValue`                                                                                                                                             | Theorem II.6.6                          |
| Complete separable metric spaces are paracompact: every open covering $U_0, U_1, \dots$ has a locally finite open covering $V_0, V_1, \dots$ with $V_n \subseteq U_n$ | `RCA₀.paracompactness`                                                                                                                                               | Theorem II.7.2                          |
| Urysohn's lemma: for disjoint closed sets $C_0$ and $C_1$ there is a continuous function to $[0, 1]$ that is $0$ exactly on $C_0$ and $1$ exactly on $C_1$            | `RCA₀.urysohnLemma`                                                                                                                                                  | Lemma II.7.3                            |
| Tietze extension theorem: a continuous function on a closed set extends to the whole space, for values in an interval and for values in $\mathbb{R}$                  | `RCA₀.tietzeExtension`, `RCA₀.realTietzeExtension`                                                                                                                   | Theorem II.7.5                          |
| Extension up to an error: a continuous function from a closed set to $[-1, 1]$ is within $2/3$ of a continuous function from the whole space to $[-1/3, 1/3]$         | `RCA₀.approximateExtension`                                                                                                                                          | Lemma II.7.4                            |
| Every abelian group has a divisible closure (explained [below](#countable-algebra))                                                                                   | `RCA₀.exists_isDivisibleClosure`                                                                                                                                     | Theorem III.6.4                         |
| Every partial ordering extends to a linear ordering of the same elements                                                                                              | `RCA₀.exists_linearExtension`                                                                                                                                        | [DzhafarovMummert2022], Exercise 9.13.1 |

[Working in $\mathsf{RCA}_0$](/examples/first-steps/) shows how such proofs are written.

### Below the base system: $\mathsf{RCA}_0^*$

How much induction do these theorems need? The system $\mathsf{RCA}_0^*$ weakens the induction of
$\mathsf{RCA}_0$ to _bounded_ formulas, whose number quantifiers all have the form $\forall x < t$
or $\exists x < t$, and adds the axiom that $2^x$ exists for every $x$. Together with $\Sigma^0_1$
induction it is $\mathsf{RCA}_0$ again (`rca₀_iff_rca₀Star`; [SimpsonSmith1986], §X.4). Over this
weaker system one can prove reversals to $\mathsf{RCA}_0$ itself.

| theorem                                                                      | strength                                               | Lean                                      | place                             |
| ---------------------------------------------------------------------------- | ------------------------------------------------------ | ----------------------------------------- | --------------------------------- |
| There are infinitely many primes                                             | provable in $\mathsf{RCA}_0^*$                         | `RCA₀Star.exists_prime_gt`                | —                                 |
| Every infinite set of numbers is the range of a strictly increasing function | equivalent to $\mathsf{RCA}_0$ over $\mathsf{RCA}_0^*$ | `RCA₀Star.increasingEnumeration_iff_rca₀` | Lemma II.3.6, in $\mathsf{RCA}_0$ |

[An example page](/examples/primes/) explains both.

## $\mathsf{WKL}_0$: compactness

_Weak König's lemma_, $\mathsf{WKL}$, says that every infinite tree of finite sequences of $0$s and
$1$s has an infinite path. It is the axiom behind compactness arguments. Over $\mathsf{RCA}_0$, each
of the following statements is equivalent to it.

| statement equivalent to $\mathsf{WKL}$                                                                                                                                   | Lean                                 | place                        |
| ------------------------------------------------------------------------------------------------------------------------------------------------------------------------ | ------------------------------------ | ---------------------------- |
| $\Sigma^0_1$ separation: if no number satisfies both of two $\Sigma^0_1$ formulas, some set contains all numbers that satisfy the first and none that satisfy the second | `RCA₀.wkl_iff_sigma01Sep`            | Lemma IV.4.4                 |
| Bounded König's lemma: every infinite tree whose nodes are bounded entry by entry by a function has an infinite path                                                     | `RCA₀.boundedKL_iff_wkl`             | Lemma IV.1.4                 |
| Weak König's lemma with paths as functions instead of sets of nodes                                                                                                      | `RCA₀.wkl_iff_wklFun`                | Definition I.10.1            |
| Heine–Borel: every covering of $[0, 1]$ by a sequence of open intervals with rational endpoints has a finite subcovering                                                 | `RCA₀.heineBorel_iff_wkl`            | Theorem IV.1.2               |
| Every covering of a compact metric space by a sequence of open sets has a finite subcovering                                                                             | `RCA₀.compactHeineBorel_iff_wkl`     | Theorem IV.1.5 ([Brown1987]) |
| Every continuous function on a compact metric space has a modulus of uniform continuity                                                                                  | `RCA₀.compactModulus_iff_wkl`        | Theorem IV.2.2 ([Brown1987]) |
| Every continuous function $[0, 1] \to \mathbb{R}$ is uniformly continuous                                                                                                | `RCA₀.unitUniformContinuity_iff_wkl` | Theorem IV.2.3               |
| Every continuous function $[0, 1] \to \mathbb{R}$ is bounded                                                                                                             | `RCA₀.unitBoundedness_iff_wkl`       | Theorem IV.2.3               |
| Every bounded, uniformly continuous function $[0, 1] \to \mathbb{R}$ has a supremum                                                                                      | `RCA₀.unitSupremum_iff_wkl`          | Theorem IV.2.3               |
| Every such function that has a supremum attains it                                                                                                                       | `RCA₀.unitSupremumAttained_iff_wkl`  | Theorem IV.2.3               |
| Every continuous function $[0, 1] \to \mathbb{R}$ has a maximum                                                                                                          | `RCA₀.unitMaximum_iff_wkl`           | from Theorem IV.2.3          |
| Every field in which $-1$ is not a sum of squares can be ordered                                                                                                         | `RCA₀.realFieldOrderable_iff_wkl`    | Theorem IV.4.5               |
| Every commutative ring has a prime ideal                                                                                                                                 | `RCA₀.primeIdeal_iff_wkl`            | Theorem IV.6.4               |
| Every commutative ring has a radical ideal that does not contain $1$                                                                                                     | `RCA₀.radicalIdeal_iff_wkl`          | Theorem IV.6.4               |

[An example page](/examples/heine-borel/) treats the Heine–Borel theorem.

## $\mathsf{ACA}_0$: arithmetical comprehension

$\mathsf{ACA}_0$ adds $\mathsf{ACA}$, and it proves weak König's lemma (`ACA₀.wkl`). The statements
below are equivalent to $\mathsf{ACA}$ over $\mathsf{RCA}_0$. Many reversals go through the second
one. It is not provable in $\mathsf{RCA}_0$: to decide whether $k$ is a value of a function $f$, one
would have to search through $f(0), f(1), \dots$, and the search does not end if $k$ is not a value.

| statement equivalent to $\mathsf{ACA}$                                         | Lean                     | place              |
| ------------------------------------------------------------------------------ | ------------------------ | ------------------ |
| $\Sigma^0_1$ comprehension: every set defined by a $\Sigma^0_1$ formula exists | `RCA₀.aca_iff_sigma01CA` | Lemma III.1.3      |
| The range of every injective function exists                                   | `RCA₀.aca_iff_rangeInj`  | Lemma III.1.3      |
| Every set has a Turing jump                                                    | `RCA₀.aca_iff_jump_mem`  | Exercise VIII.1.12 |
| König's lemma                                                                  | `RCA₀.kl_iff_aca`        | Theorem III.7.2    |

The _Turing jump_ $X'$ of a set $X$ is the halting problem relative to $X$: it decides every
$\Sigma^0_1$ question about $X$. $\mathsf{RCA}_0$ proves that $X$ is computable from $X'$, and $X'$
is never computable from $X$ (`RCA₀.turingLE_jump`, `RCA₀.not_jump_turingLE`;
[DzhafarovMummert2022], Theorem 2.5.4).

### Sequences of reals and of points

A real number is a sequence of rationals whose $k$-th term is within $2^{-k}$ of all later ones. A
theorem that produces a limit must therefore also produce this rate of convergence, and much of the
strength of the following statements comes from this ([a later
section](#real-numbers-without-a-rate) drops the rate).

| statement equivalent to $\mathsf{ACA}$                                            | Lean                                | place           |
| --------------------------------------------------------------------------------- | ----------------------------------- | --------------- |
| Every bounded monotone sequence of reals converges                                | `RCA₀.mct_iff_aca`                  | Theorem III.2.2 |
| Every Cauchy sequence of reals converges                                          | `RCA₀.cauchyComplete_iff_aca`       | Theorem III.2.2 |
| Every bounded sequence of reals has a least upper bound                           | `RCA₀.seqSup_iff_aca`               | Theorem III.2.2 |
| Bolzano–Weierstrass: every bounded sequence of reals has a convergent subsequence | `RCA₀.bolzanoWeierstrass_iff_aca`   | Theorem III.2.2 |
| Every sequence of points in a compact metric space has a convergent subsequence   | `RCA₀.compactSeqCompact_iff_aca`    | Theorem III.2.7 |
| Every Cauchy sequence of points in a complete separable metric space converges    | `RCA₀.metricCauchyComplete_iff_aca` | Theorem III.2.7 |

So the two usual notions of compactness differ in strength: that coverings have finite subcoverings
is equivalent to $\mathsf{WKL}$, that sequences have convergent subsequences to $\mathsf{ACA}$.

### Countable algebra

An abelian group is _divisible_ if each of its elements can be divided by every $n \geq 1$, as in
the group of the rational numbers. A _divisible closure_ of $A$ is a divisible group that contains a
copy of $A$ and is not larger than necessary: each of its elements other than $0$ has a multiple
that is not $0$ and lies in the copy of $A$. For example, the rational numbers are a divisible
closure of the integers. $\mathsf{RCA}_0$ proves that a divisible closure exists, but more than that
needs $\mathsf{ACA}$.

| statement equivalent to $\mathsf{ACA}$                                                                                            | Lean                                  | place                          |
| --------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------- | ------------------------------ |
| Every vector space has a basis                                                                                                    | `RCA₀.vectorSpaceBasis_iff_aca`       | Theorem III.4.3                |
| Every vector space over the field of the rational numbers has a basis                                                             | `RCA₀.ratVectorSpaceBasis_iff_aca`    | Theorem III.4.3                |
| Every commutative ring has a maximal ideal                                                                                        | `RCA₀.maximalIdeal_iff_aca`           | Theorem III.5.5                |
| Every integral domain has a maximal ideal                                                                                         | `RCA₀.domainMaximalIdeal_iff_aca`     | Theorem III.5.5                |
| The elements of finite order of an abelian group, its torsion elements, form a subgroup that exists as a set                      | `RCA₀.torsionSubgroup_iff_aca`        | Theorem III.6.2                |
| Every divisible abelian group $D$ is _injective_: a homomorphism from $A$ to $D$ extends to every abelian group that contains $A$ | `RCA₀.divisibleInjective_iff_aca`     | Theorem III.6.5                |
| The divisible closure of $A$ is unique, up to isomorphisms that are the identity on $A$                                           | `RCA₀.divisibleClosureUnique_iff_aca` | Theorem III.6.5                |
| Every abelian group $A$ has a divisible closure in which the copy of $A$ exists as a set                                          | `RCA₀.strongDivisibleClosure_iff_aca` | Remark III.6.6 ([Solomon1998]) |

These theorems, and the ones about fields and rings in the section on $\mathsf{WKL}_0$, are due to
[FriedmanSimpsonSmith1983], except for the last one. The converse of the statement about injective
groups needs no further axiom: $\mathsf{RCA}_0$ proves that every injective abelian group is
divisible (`AbGroupCode.IsInjective.isDivisible`). [An example page](/examples/vector-spaces/)
treats bases of vector spaces.

Further equivalents of $\mathsf{ACA}$ are in the sections on [Ramsey's
theorem](#ramsey-s-theorem-and-its-relatives) and on [well-ordering
principles](#well-ordering-principles).

## $\mathsf{ATR}_0$: transfinite recursion

A _well-ordering_ is a linear ordering in which no infinite sequence descends. _Arithmetical
transfinite recursion_, $\mathsf{ATR}$, says that an arithmetical operation, such as the Turing
jump, can be iterated along every countable well-ordering: one set contains the results of all
stages, and each stage is obtained from the earlier ones.

Two of the equivalents below are about $\Sigma^1_1$ formulas, which say that there is a set with an
arithmetical property. Two others are about infinite games. Two players choose numbers in turn,
forever, and a condition on the infinite sequence of their moves says which plays the first player
wins; the second player wins all others. A strategy tells a player the next move in every position,
and it is a winning strategy if it wins against all moves of the opponent. The game is _determined_
if one of the two players has a winning strategy.

| statement equivalent to $\mathsf{ATR}$                                                                                                                                                    | Lean                                   | place         |
| ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | -------------------------------------- | ------------- |
| Comparability of well-orderings: of any two, one is isomorphic to an initial segment of the other                                                                                         | `RCA₀.atr_iff_cwo`                     | Theorem V.6.8 |
| $\Sigma^1_1$ separation: if no number satisfies both of two $\Sigma^1_1$ formulas, some set contains all numbers that satisfy the first and none that satisfy the second                  | `RCA₀.atr_iff_sigma11Sep`              | Theorem V.5.1 |
| $\Sigma^1_1$ bounding: for every $\Sigma^1_1$ class of well-orderings there is one well-ordering such that all of them are isomorphic to initial segments of it                           | `RCA₀.atr_iff_sigma11Bounding`         | Theorem V.6.9 |
| $\Sigma^0_1$ determinacy: every game with a $\Sigma^0_1$ winning condition for the first player is determined. If this player wins a play, then this is certain after finitely many moves | `RCA₀.atr_iff_sigma01Det`              | Theorem V.8.7 |
| $\Delta^0_1$ determinacy: the same for $\Delta^0_1$ conditions, where every play is decided after finitely many moves, whoever wins it                                                    | `RCA₀.atr_iff_delta01Det`              | Theorem V.8.7 |
| A recursion along a well-ordering defines a set if each stage is arithmetical in the earlier ones                                                                                         | `RCA₀.atr_iff_exists_isTransfiniteRec` | —             |

If each stage of the recursion in the last row is even $\Delta^0_1$ in the earlier ones, then
$\mathsf{ACA}_0$ is enough (`ACA₀.etr`; [Freund2020], Theorem 5). This is called _effective
transfinite recursion_.

### Well-orderings and $\Sigma^1_1$ formulas in $\mathsf{ACA}_0$

The proofs of these equivalences rest on facts about well-orderings that the weaker system
$\mathsf{ACA}_0$ proves. In the table, the _Kleene–Brouwer ordering_ of a tree is the linear
ordering that puts a node before its initial segments, and compares other nodes at the first place
where they differ. That no infinite sequence descends is equivalent, already in $\mathsf{RCA}_0$, to
the statement that every nonempty set has a least element (`RCA₀.wo_iff_exists_least`; Definition
V.1.1).

| theorem of $\mathsf{ACA}_0$                                                                                                                                                            | Lean                                                   | place                       |
| -------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------ | --------------------------- |
| Arithmetical transfinite induction along a well-ordering                                                                                                                               | `ACA₀.transfinite_induction`                           | Lemma V.2.1                 |
| The set that arithmetical transfinite recursion asks for, a _hierarchy_, is unique                                                                                                     | `ACA₀.isHierarchy_unique`                              | Lemma V.2.3                 |
| A tree has no infinite path if and only if its Kleene–Brouwer ordering is a well-ordering                                                                                              | `ACA₀.wo_kleeneBrouwer_iff`                            | Lemma V.1.3                 |
| Normal form: every $\Sigma^1_1$ formula says that a tree has an infinite path, or equivalently that a linear ordering is not a well-ordering                                           | `ACA₀.exists_sectionTree`, `ACA₀.exists_lo_iff_not_wo` | Lemma V.1.4, Theorem V.1.7′ |
| No $\Sigma^1_1$ formula says that $X$ is a well-ordering                                                                                                                               | `ACA₀.not_sigma11_wo`                                  | Theorem V.1.9               |
| Pseudohierarchies: if along every well-ordering there is a hierarchy with a given $\Sigma^1_1$ property, then there is also one along some linear ordering that is not a well-ordering | `ACA₀.exists_pseudohierarchy`                          | Lemma V.4.12                |

## $\Pi^1_1\text{-}\mathsf{CA}_0$: one quantifier over sets

A $\Pi^1_1$ formula says that _all_ sets have an arithmetical property, and $\Pi^1_1$ comprehension
says that every set of numbers that such a formula defines exists. Over $\mathsf{RCA}_0$ this is
equivalent to comprehension for $\Sigma^1_1$ formulas, by taking complements. A typical $\Sigma^1_1$
question is whether a given tree has an infinite path, and the first row of the table says that this
question is the general case.

| statement equivalent to $\Pi^1_1$ comprehension                                                                                                                                                      | over             | Lean                                   | place               |
| ---------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- | ---------------- | -------------------------------------- | ------------------- |
| For every sequence of trees $T_0, T_1, \dots$, the set of all $n$ for which $T_n$ has an infinite path exists                                                                                        | $\mathsf{RCA}_0$ | `RCA₀.treesWithPath_iff_pi11CA₀`       | Lemma VI.1.1        |
| Every tree has a _perfect kernel_, a largest subtree that branches above each of its nodes                                                                                                           | $\mathsf{RCA}_0$ | `RCA₀.perfectKernel_iff_pi11CA₀`       | Theorem VI.1.3      |
| The same for trees of sequences of $0$s and $1$s                                                                                                                                                     | $\mathsf{RCA}_0$ | `RCA₀.binaryPerfectKernel_iff_pi11CA₀` | Theorem VI.1.3      |
| Strong $\Sigma^1_1$ dependent choice: sets $Z_0, Z_1, \dots$ can be chosen one after the other such that each meets a $\Sigma^1_1$ demand, which may depend on the earlier ones, if any set meets it | $\mathsf{ACA}_0$ | `ACA₀.pi11CA₀_iff_strongSigma1DC`      | Theorem VII.6.9 (4) |
| Every set belongs to a coded β-model                                                                                                                                                                 | $\mathsf{ACA}_0$ | `ACA₀.codedBetaModels_iff_pi11CA₀`     | Theorem VII.2.10    |

To explain the last row, remove some of the sets of a model and keep its numbers. The smaller model
can be wrong about the larger one: if all descending sequences of an ordering are removed, the
ordering looks like a well-ordering. The sets that are kept form a
[_β-submodel_](lean:ReverseMath.Model.IsBetaSubmodel) if this cannot happen: whenever some set of
the large model satisfies an arithmetical condition with parameters in the smaller one, some set of
the smaller one satisfies it as well. A _coded β-model_ is a β-submodel that is small enough to be
given by a single set, whose columns $\{x \mid (n, x) \in Z\}$ are its sets. Every β-submodel of a
model of $\mathsf{ATR}_0$ satisfies $\mathsf{ATR}_0$ (`Model.IsBetaSubmodel.atr₀`; after Theorem
VII.2.7).

## $\mathsf{Z}_2$: full comprehension

Full second-order arithmetic $\mathsf{Z}_2$ has comprehension for all formulas. It is equivalent to
a statement that every calculus course uses: the least upper bound principle, with "set of reals"
read as a class of reals that a formula defines.

| statement equivalent to $\mathsf{Z}_2$                                                                               | Lean                          | place |
| -------------------------------------------------------------------------------------------------------------------- | ----------------------------- | ----- |
| Every nonempty class of reals that is bounded above and defined by a formula with parameters has a least upper bound | `RCA₀.leastUpperBound_iff_z₂` | —     |
| The same for classes that contain with each real all sequences that represent the same real                          | `RCA₀.leastUpperBound_tfae`   | —     |

For _sequences_ of reals, the principle is equivalent only to $\mathsf{ACA}$. [An example
page](/examples/least-upper-bounds/) explains the difference and the proof.

## Implications between the systems

The systems of the sections above form a chain, in which each proves the next weaker one. Two more
systems lie between $\mathsf{ACA}_0$ and $\mathsf{ATR}_0$. The system $\mathsf{ACA}_0'$
([`ACA₀Prime`](lean:ReverseMath.ACA₀Prime)) says that for every set and every number $n$ of the
model, the first $n$ Turing jumps of the set exist together in one set. The system
$\mathsf{ACA}_0^+$ ([`ACA₀Plus`](lean:ReverseMath.ACA₀Plus)) says the same about the sequence of
_all_ jumps. Altogether:

$$
\mathsf{Z}_2 \Rightarrow \Pi^1_1\text{-}\mathsf{CA}_0 \Rightarrow \mathsf{ATR}_0 \Rightarrow
\mathsf{ACA}_0^+ \Rightarrow \mathsf{ACA}_0' \Rightarrow \mathsf{ACA}_0 \Rightarrow
\mathsf{WKL}_0 \Rightarrow \mathsf{RCA}_0 \Rightarrow \mathsf{RCA}_0^*
$$

Beside the chain stand the choice schemes. $\Sigma^1_k$ _choice_ says: if for every number $n$ there
is a set $X$ with $\theta(n, X)$, where $\theta$ is a $\Sigma^1_k$ formula, then one set $Y$ has
columns $Y_0, Y_1, \dots$ with $\theta(n, Y_n)$ for every $n$. In $\Sigma^1_k$ _dependent choice_,
the condition on $Y_n$ may also depend on the columns before it. Added to $\mathsf{ACA}_0$, they
give the systems $\Sigma^1_k\text{-}\mathsf{AC}_0$ and $\Sigma^1_k\text{-}\mathsf{DC}_0$.

| result                                                                                                                                               | Lean                              | place                      |
| ---------------------------------------------------------------------------------------------------------------------------------------------------- | --------------------------------- | -------------------------- |
| $\Pi^1_1\text{-}\mathsf{CA}_0$ proves $\mathsf{ATR}_0$                                                                                               | `Pi11CA₀.toATR₀`                  | §I.11                      |
| $\mathsf{ATR}_0$ proves $\mathsf{ACA}_0^+$                                                                                                           | `Zoo.atr₀_entails_aca₀Plus`       | proof of Theorem VIII.1.13 |
| $\mathsf{ATR}_0$ proves $\Sigma^1_1$ choice                                                                                                          | `ATR₀.toSigma1AC₀`                | Theorem V.8.3              |
| $\Sigma^1_k\text{-}\mathsf{DC}_0$ proves $\Sigma^1_k\text{-}\mathsf{AC}_0$                                                                           | `Sigma1DC₀.toSigma1AC₀`           | Lemma VII.6.6              |
| $\Sigma^1_k\text{-}\mathsf{AC}_0$ proves $\Delta^1_k$ comprehension: a set exists if it is defined both by a $\Sigma^1_k$ and by a $\Pi^1_k$ formula | `Sigma1AC₀.delta1CA`              | Lemma VII.6.6              |
| $\Sigma^1_{k+1}\text{-}\mathsf{AC}_0$ proves $\Pi^1_k$ comprehension                                                                                 | `Sigma1AC₀.pi1_comprehension`     | from Lemma VII.6.6         |
| Hence $\Sigma^1_2\text{-}\mathsf{AC}_0$ proves $\Pi^1_1\text{-}\mathsf{CA}_0$                                                                        | `Sigma1AC₀.toPi11CA₀`             | from Lemma VII.6.6         |
| $\Pi^1_k$ and $\Sigma^1_k$ comprehension are equivalent over $\mathsf{RCA}_0$                                                                        | `RCA₀.comprehension_pi_iff_sigma` | §I.5                       |

## Ramsey's theorem and its relatives

Color every set of $n$ numbers with one of $k$ colors. Ramsey's theorem $\mathsf{RT}^n_k$ says that
there is then an infinite set $H$ of numbers that is _homogeneous_: all sets of $n$ elements of $H$
have the same color. For $n = 1$ this is the infinite pigeonhole principle.

The strength of the theorem depends on $n$. For each standard $n \geq 3$ it is equivalent to
$\mathsf{ACA}$, but the single statement for all $n$ of the model is stronger. For $n = 1$, the
strength lies in the number of colors. If it may be any number of the model, the theorem is
equivalent to $\Sigma^0_2$ _bounding_, $\mathsf{B}\Sigma^0_2$: if every $x < a$ has some $y$ with
$\theta(x, y)$, for a $\Sigma^0_2$ formula $\theta$, then one bound on $y$ works for all $x < a$.

| statement                                                                      | strength                                                                   | Lean                                                     | place                                              |
| ------------------------------------------------------------------------------ | -------------------------------------------------------------------------- | -------------------------------------------------------- | -------------------------------------------------- |
| $\mathsf{RT}^1_k$, for each standard $k$                                       | provable in $\mathsf{RCA}_0$                                               | `RCA₀.rt1_nat`                                           | [Hirschfeldt2014], Exercise 6.2                    |
| $\mathsf{RT}^1_{<\infty}$: $\mathsf{RT}^1_k$ for every number $k$ of the model | equivalent to $\mathsf{B}\Sigma^0_2$ ([Hirst's theorem](/examples/hirst/)) | `RCA₀.rt1_all_iff_bSigma0_two`                           | [Hirst1987]                                        |
| $\mathsf{RT}^2_k$ for every $k$ of the model                                   | provable in $\mathsf{ACA}_0$, not in $\mathsf{WKL}_0$                      | `ACA₀.rt2`, `not_wkl₀_entails_rt2`                       | Lemma III.7.4; [Hirst1987]                         |
| $\mathsf{RT}^3_2$                                                              | equivalent to $\mathsf{ACA}$                                               | `RCA₀.rt3_iff_aca`                                       | Theorem III.7.6 ([Jockusch1972])                   |
| $\mathsf{RT}^n_2$, for each standard $n \geq 3$                                | equivalent to $\mathsf{ACA}$                                               | `RCA₀.rt_iff_aca`                                        | Theorem III.7.6                                    |
| $\mathsf{RT}^n_k$ for every $k$ of the model, for each standard $n \geq 3$     | equivalent to $\mathsf{ACA}$                                               | `RCA₀.rt_all_iff_aca`                                    | Theorem III.7.6                                    |
| $\mathsf{RT}$: $\mathsf{RT}^n_k$ for all numbers $n$ and $k$ of the model      | equivalent to $\mathsf{ACA}_0'$, not provable in $\mathsf{ACA}_0$          | `RCA₀.rtAll_iff_aca₀Prime`, `Zoo.not_aca₀_entails_rtAll` | [Hirschfeldt2014], Theorem 6.27 and Corollary 6.24 |

### Pairs and two colors

$\mathsf{RT}^2_2$ implies the following statements about orderings and about sequences of sets:

- $\mathsf{CAC}$: every infinite partial ordering has an infinite chain or an infinite antichain.
- $\mathsf{ADS}$: every infinite linear ordering has an infinite ascending or descending sequence.
- $\mathsf{COH}$: for every sequence of sets $R_0, R_1, \dots$ there is an infinite set $C$ that is
  _cohesive_: for each $i$, all but finitely many elements of $C$ are in $R_i$, or all but finitely
  many are outside.

Several of these principles split into two halves. The _stable_ half assumes that the limit behavior
is already settled: a coloring of pairs is stable if, for each $i$, the pairs $\{i, j\}$ have the
same color for all large $j$. The _cohesive_ half provides an infinite set on which it is settled.
The principles in the table are:

- $\mathsf{SRT}^2_2$ is $\mathsf{RT}^2_2$ for stable colorings. $\mathsf{D}^2_2$ says only that for
  a stable coloring there is an infinite set of numbers $i$ with the same limit color.
- $\mathsf{SADS}$ is $\mathsf{ADS}$ for stable linear orderings, in which every element is below
  almost all others or above almost all others. $\mathsf{SCAC}$ is $\mathsf{CAC}$ for stable partial
  orderings, which are defined [in a similar way](lean:ReverseMath.Model.IsStablePO).
- $\mathsf{CADS}$ and $\mathsf{CCAC}$ say that every infinite linear ordering, or partial ordering,
  is stable on an infinite set of its elements.

| result over $\mathsf{RCA}_0$                                                                                                                | Lean                                                    | place                                            |
| ------------------------------------------------------------------------------------------------------------------------------------------- | ------------------------------------------------------- | ------------------------------------------------ |
| $\mathsf{RT}^2_2 \to \mathsf{CAC} \to \mathsf{ADS}$                                                                                         | `RT2.cac`, `CAC.ads`                                    | [HirschfeldtShore2007]                           |
| $\mathsf{ADS} \to \mathsf{COH}$                                                                                                             | `ADS.coh`                                               | [HirschfeldtShore2007]                           |
| $\mathsf{RT}^2_2 \leftrightarrow \mathsf{SRT}^2_2 + \mathsf{COH}$                                                                           | `RCA₀.rt2_iff_srt2_and_coh`                             | [CholakJockuschSlaman2001]                       |
| $\mathsf{ADS} \leftrightarrow \mathsf{SADS} + \mathsf{CADS}$                                                                                | `RCA₀.ads_iff_sads_and_cads`                            | [HirschfeldtShore2007]                           |
| $\mathsf{CAC} \leftrightarrow \mathsf{SCAC} + \mathsf{ADS}$, and $\mathsf{ADS} \leftrightarrow \mathsf{CCAC}$                               | `RCA₀.cac_iff_scac_and_ads`, `RCA₀.ads_iff_ccac`        | [HirschfeldtShore2007]                           |
| $\mathsf{SRT}^2_2 \to \mathsf{SCAC} \to \mathsf{SADS}$, and $\mathsf{COH} \to \mathsf{CADS}$                                                | `SRT2.scac`, `SCAC.sads`, `COH.cads`                    | [HirschfeldtShore2007]                           |
| $\mathsf{SRT}^2_2 \leftrightarrow \mathsf{D}^2_2$                                                                                           | `RCA₀.srt2_iff_d2`                                      | [CholakJockuschSlaman2001]; [ChongLemppYang2010] |
| $\mathsf{ADS}$ with the sequence as a set is equivalent to $\mathsf{ADS}$ with the sequence as a function                                   | `RCA₀.ads_iff_adsFun`                                   | [HirschfeldtShore2007]                           |
| $\mathsf{D}^2_2 \to \mathsf{B}\Sigma^0_2$, hence $\mathsf{SRT}^2_2 \to \mathsf{B}\Sigma^0_2$ and $\mathsf{RT}^2_2 \to \mathsf{B}\Sigma^0_2$ | `D2.bSigma0_two`, `SRT2.bSigma0_two`, `RT2.bSigma0_two` | [ChongLemppYang2010]                             |

$\mathsf{WKL}_0$ does not prove $\mathsf{COH}$ (`not_wkl₀_entails_coh`), and hence none of
$\mathsf{ADS}$, $\mathsf{CAC}$ and $\mathsf{RT}^2_2$.

## Well-ordering principles

A _well-ordering principle_ says that an operation on linear orderings takes well-orderings to
well-orderings. The basic operation is the ordinal power. For a linear ordering $X$, let $\omega^X$
be the ordering of the finite sequences $x_0 \geq x_1 \geq \cdots$ in $X$, compared at the first
place where they differ; such a sequence stands for the ordinal
$\omega^{x_0} + \omega^{x_1} + \cdots$. Iterating the operation gives $\omega_0^X = X$ and
$\omega_{n+1}^X = \omega^{\omega_n^X}$.

Related statements concern [_well quasi-orderings_](lean:ReverseMath.Model.WQO), reflexive and
transitive relations $Q$ in which every infinite sequence has an element that is $\leq$ a later one.
_Higman's lemma_ says that if $Q$ is a well quasi-ordering, then so is the ordering of the finite
sequences in $Q$, where $\sigma \leq \tau$ if the entries of $\sigma$ can be mapped, in order, to
different entries of $\tau$ that are at least as large. The _generalized Higman lemma_ says the same
for the [better quasi-orderings](lean:ReverseMath.Model.BQO) of Nash-Williams, a stronger notion
that uses families of finite sets as indices in place of numbers.

| statement                                                                            | strength                                                       | Lean                              | place                                |
| ------------------------------------------------------------------------------------ | -------------------------------------------------------------- | --------------------------------- | ------------------------------------ |
| If $X$ is a well-ordering, then so is $\omega^X$                                     | equivalent to $\mathsf{ACA}$                                   | `RCA₀.omegaPowWO_iff_aca`         | [Girard1987]; [Hirst1994]            |
| If $X$ is a well-ordering, then so is $\omega_n^X$ for every number $n$ of the model | equivalent to $\mathsf{ACA}_0'$, and so to $\mathsf{RT}$       | `RCA₀.iterOmegaPowWO_iff_rtAll`   | [MarconeMontalban2011], Theorem 5.22 |
| Higman's lemma                                                                       | implies $\mathsf{ACA}$                                         | `RCA₀.aca_of_higmanLemma`         | half of Theorem X.3.22               |
| The generalized Higman lemma                                                         | implies $\mathsf{ACA}_0'$, so not provable in $\mathsf{ACA}_0$ | `RCA₀.rtAll_of_generalizedHigman` | [Freund2024], Corollary 7            |

The proof of the second row goes through a third equivalent of $\mathsf{RT}$, a statement about
_arrays_, which are indexed by increasing sequences of numbers instead of numbers. Let $X$ be a
well-ordering, $n$ a number of the model, and $F$ a map from the increasing sequences of $n + 1$
numbers to $\mathbb{N}^n \times X$. Then there are numbers $u_0 < \dots < u_{n+1}$ with
$F(u_0, \dots, u_n) \leq F(u_1, \dots, u_{n+1})$ in every component (`RCA₀.goodArrays_iff_rtAll`;
after [Freund2024], Theorem 6). The generalized Higman lemma implies $\mathsf{RT}$ through this
statement.

The definition of a well-ordering mentions descending sequences. One can also ask that no initial
segment of $X$ embeds in a proper initial segment of itself; then $X$ is called a _weak
well-ordering_. $\mathsf{RCA}_0$ proves that $X$ is a well-ordering if and only if $\omega^X$ is a
weak well-ordering (`RCA₀.weakWO_omegaPow_iff`; [FreundManca2025], Theorem 3.1). It follows that the
statement "every weak well-ordering is a well-ordering" implies $\mathsf{ACA}$
(`RCA₀.aca_of_weakWOImpWO`; [FreundManca2025], Corollary 3.3).

## Real numbers without a rate

In an analysis course, a real number is [any Cauchy sequence of
rationals](lean:ReverseMath.SlowReal). Simpson's real numbers have in addition the rate of
convergence $2^{-k}$. Over $\mathsf{RCA}_0$ the two notions differ: that every real without a rate
is equal to one with a rate is equivalent to $\mathsf{ACA}$ (`RCA₀.slowRealRate_iff_aca`;
[FreundPischkeUftring2026], Remark 2.2). $\mathsf{RCA}_0$ proves that the reals without a rate form
an ordered field too, but the strength of the theorems about them changes, in both directions. A
theorem that produces a real has less to show, because it need not give a rate. A theorem that is
applied to given reals has less to work with.

In the table, an entry $\mathsf{RCA}_0$ means that the theorem is provable there, and any other
entry that the theorem is equivalent to it over $\mathsf{RCA}_0$. The Lean names are those of the
theorems for reals without a rate, and the numbers in the last column are from
[FreundPischkeUftring2026].

| theorem                                                   | with a rate      | without a rate                        | Lean                                                                                                   | place                      |
| --------------------------------------------------------- | ---------------- | ------------------------------------- | ------------------------------------------------------------------------------------------------------ | -------------------------- |
| Cauchy sequences converge                                 | $\mathsf{ACA}$   | $\mathsf{RCA}_0$                      | [`Cauchy.exists_converges`](lean:ReverseMath.SlowRealSeq.Cauchy.exists_converges)                      | Proposition 7.4            |
| Bounded sequences have suprema                            | $\mathsf{ACA}$   | $\mathsf{RCA}_0$                      | [`BoundedAbove.exists_isSup`](lean:ReverseMath.SlowRealSeq.BoundedAbove.exists_isSup)                  | Proposition 7.5            |
| Bounded monotone sequences converge                       | $\mathsf{ACA}$   | $\mathsf{RCA}_0$                      | [`exists_converges_of_monotone`](lean:ReverseMath.SlowRealSeq.Bounded.exists_converges_of_monotone)    | Corollary 7.6              |
| Bolzano–Weierstrass                                       | $\mathsf{ACA}$   | $\mathsf{COH} + \mathsf{B}\Sigma^0_2$ | [`slowBolzanoWeierstrass_iff`](lean:ReverseMath.RCA₀.slowBolzanoWeierstrass_iff)                       | Theorem 7.9; [Kreuzer2011] |
| Intermediate value theorem                                | $\mathsf{RCA}_0$ | $\mathsf{B}\Sigma^0_2$                | [`slowIntermediateValue_iff_bSigma0_two`](lean:ReverseMath.RCA₀.slowIntermediateValue_iff_bSigma0_two) | Theorem 3.8                |
| Heine–Borel                                               | $\mathsf{WKL}$   | $\mathsf{COH} + \mathsf{B}\Sigma^0_2$ | [`slowHeineBorel_iff`](lean:ReverseMath.RCA₀.slowHeineBorel_iff)                                       | Theorem 5.15               |
| Continuous functions on $[0, 1]$ are uniformly continuous | $\mathsf{WKL}$   | $\mathsf{COH} + \mathsf{B}\Sigma^0_2$ | [`slowUniformContinuity_iff`](lean:ReverseMath.RCA₀.slowUniformContinuity_iff)                         | Theorem 6.1                |
| They are bounded                                          | $\mathsf{WKL}$   | $\mathsf{COH} + \mathsf{B}\Sigma^0_2$ | [`slowBoundedness_iff`](lean:ReverseMath.RCA₀.slowBoundedness_iff)                                     | Theorem 6.1                |
| They have a maximum and a minimum                         | $\mathsf{WKL}$   | $\mathsf{COH} + \mathsf{B}\Sigma^0_2$ | [`slowExtremeValue_iff`](lean:ReverseMath.RCA₀.slowExtremeValue_iff)                                   | Theorem 6.1                |

Since $\mathsf{WKL}_0$ does not prove $\mathsf{COH}$, it does not prove the last four theorems for
reals without a rate. $\mathsf{B}\Sigma^0_2$ is also equivalent to the
statement that finite sets of reals without a rate are bounded
(`RCA₀.finiteSlowRealsBounded_iff_bSigma0_two`; [FreundPischkeUftring2026], Lemma 2.13).

## Separations and their countermodels

That a system $T$ does not prove a statement $P$, written $T \nvdash P$, is shown by a
_countermodel_: a model of $T$ in which $P$ fails. In most cases it is an _ω-model_. Its numbers are
the standard natural numbers, so it is given by a family of subsets of $\mathbb{N}$.

| separation                                                                                                              | sets of the countermodel                                                          | Lean                                                          | place                                             |
| ----------------------------------------------------------------------------------------------------------------------- | --------------------------------------------------------------------------------- | ------------------------------------------------------------- | ------------------------------------------------- |
| $\mathsf{RCA}_0 \nvdash \mathsf{WKL}_0$                                                                                 | the computable sets                                                               | `not_rca₀_entails_wkl₀`                                       | [Friedman1975]; Remark I.10.2                     |
| $\mathsf{RCA}_0 \nvdash \mathsf{SADS}$                                                                                  | the computable sets                                                               | `Zoo.not_rca₀_entails_sads`                                   | [Hirschfeldt2014], Theorem 9.11 and Exercise 9.12 |
| $\mathsf{RCA}_0 \nvdash \mathsf{CADS}$                                                                                  | the computable sets                                                               | `Zoo.not_rca₀_entails_cads`                                   | [Hirschfeldt2014], Exercise 9.13                  |
| $\mathsf{WKL}_0 \nvdash \mathsf{ACA}_0$                                                                                 | a family that omits the halting set ([cone avoidance](/examples/cone-avoidance/)) | `not_wkl₀_entails_aca`                                        | [Friedman1975]; from Corollary VIII.2.25          |
| $\mathsf{WKL}_0 \nvdash \mathsf{COH}$                                                                                   | a family of low sets                                                              | `not_wkl₀_entails_coh`                                        | [CholakJockuschSlaman2001]                        |
| $\mathsf{ACA}_0' \nvdash \mathsf{ACA}_0^+$                                                                              | the arithmetical sets                                                             | `not_aca₀Prime_entails_aca₀Plus`                              | [DzhafarovMummert2022], Proposition 5.6.9         |
| $\mathsf{ACA}_0 \nvdash \mathsf{ATR}_0$                                                                                 | the arithmetical sets                                                             | `not_aca₀_entails_atr₀`                                       | Proposition V.2.5                                 |
| $\mathsf{ACA}_0 \nvdash \Sigma^1_k\text{-}\mathsf{AC}_0$, for every $k$                                                 | the arithmetical sets                                                             | `not_aca₀_entails_sigma1AC₀`                                  | from Corollary VIII.4.17                          |
| $\mathsf{ACA}_0^+ \nvdash \mathsf{ATR}_0$, and $\mathsf{ACA}_0^+ \nvdash \Sigma^1_k\text{-}\mathsf{AC}_0$ for every $k$ | the sets computable from an iterated $\omega$-jump of $\emptyset$                 | `not_aca₀Plus_entails_atr₀`, `not_aca₀Plus_entails_sigma1AC₀` | —                                                 |
| $\mathsf{ATR}_0 \nvdash \Pi^1_1\text{-}\mathsf{CA}_0$                                                                   | a [coded β-model](/examples/beta-models/)                                         | `not_atr₀_entails_pi11CA₀`                                    | Corollary VII.2.11                                |
| $\Pi^1_1\text{-}\mathsf{CA}_0$ does not prove $\Delta^1_2$ comprehension                                                | the sets computable from an iterated hyperjump of $\emptyset$                     | `not_pi11CA₀_entails_delta1CA_two`                            | from Corollary VII.1.10                           |
| Hence $\Pi^1_1\text{-}\mathsf{CA}_0 \nvdash \Sigma^1_2\text{-}\mathsf{AC}_0$                                            | the same                                                                          | `not_pi11CA₀_entails_sigma1AC₀_two`                           | from Corollary VII.1.10                           |
| Hence $\Pi^1_1\text{-}\mathsf{CA}_0 \nvdash \mathsf{Z}_2$                                                               | the same                                                                          | `not_pi11CA₀_entails_z₂`                                      | from Corollary VII.1.10                           |

The ideas behind the countermodels:

- **Computable orderings.** Tennenbaum's ordering is a computable linear ordering of $\mathbb{N}$
  of type $\omega + \omega^*$: a copy of $\mathbb{N}$ followed by a reversed copy. It is stable but
  has no infinite computable ascending or descending sequence, so $\mathsf{SADS}$ fails among the
  computable sets. Lerman's ordering is a computable linear ordering that is stable on no infinite
  computable set, so $\mathsf{CADS}$ fails there too. Both are built in stages, diagonalizing
  against every computably enumerable set, and hence against every computable one.
- **Low sets.** A set is _low_ if its Turing jump is computable from the halting set. There is a
  computable sequence of sets that has no low cohesive set, so $\mathsf{COH}$ fails.
- **Iterated jumps.** The _$\omega$-jump_ of $X$ is the sequence of all its Turing jumps
  $X, X', X'', \dots$, coded as one set. The family contains the $\omega$-jump of each of its sets,
  and this gives $\mathsf{ACA}_0^+$. It contains each iterate of the $\omega$-jump of $\emptyset$,
  but not the sequence of all of them. $\Sigma^1_1$ choice, even for an arithmetical condition,
  would put this sequence together from its finite parts, which are in the family. So choice fails,
  and with it $\mathsf{ATR}_0$, which proves it.
- **Iterated hyperjumps.** The [_hyperjump_](lean:ReverseMath.Model.hyperjump) of $X$ decides, for
  every tree computable in $X$, whether the tree has an infinite path. It is to $\Sigma^1_1$
  formulas what the Turing jump is to $\Sigma^0_1$ formulas. The family contains each iterate of the
  hyperjump of $\emptyset$, and this gives $\Pi^1_1$ comprehension. The sequence of all iterates is
  missing again, although both a $\Sigma^1_2$ and a $\Pi^1_2$ formula define it over the model.
- **A small β-model.** The same family, of the sets computable from an iterated hyperjump, is the
  smallest β-model of $\Pi^1_1\text{-}\mathsf{CA}_0$ (`Model.hyperSets_subset_of_isBetaSubmodel`;
  Corollary VII.1.10), where a _β-model_ is a β-submodel of $\mathbb{N}$ with all its subsets. Some
  set in this family codes a still smaller β-model, which satisfies $\mathsf{ATR}_0$ and therefore
  cannot satisfy $\Pi^1_1\text{-}\mathsf{CA}_0$.

Each separation carries over to the equivalents of the axiom that fails. For example,
$\mathsf{RCA}_0$ does not prove the Heine–Borel theorem (`Zoo.not_rca₀_entails_heineBorel`).
$\mathsf{WKL}_0$ proves that every countable commutative ring has a prime ideal, but not that every
such ring has a maximal ideal (`Zoo.not_wkl₀_entails_maximalIdeal`). $\mathsf{ACA}_0$ does not prove
$\Delta^0_1$ determinacy (`Zoo.not_aca₀_entails_delta01Det`), so in the model of the arithmetical
sets there is a game with a $\Delta^0_1$ winning condition in which neither player has a winning
strategy. And $\Sigma^1_1\text{-}\mathsf{AC}_0$ does not prove $\Sigma^1_2\text{-}\mathsf{AC}_0$
(`Zoo.not_sigma1AC₀_one_entails_sigma1AC₀_two`), because $\mathsf{ATR}_0$ proves the first but not
the second. [`Theories.Zoo`](lean:ReverseMath.Theories.Zoo) has the complete tables.

### Consistency statements and induction: nonstandard models

Some separations cannot be shown with an ω-model. The sentence $\mathrm{Con}(\mathsf{I}\Sigma_1)$
says that first-order arithmetic with $\Sigma_1$ induction is consistent. It is true in the standard
numbers, hence in every ω-model, and yet $\mathsf{RCA}_0$ does not prove it. The countermodels below
have nonstandard numbers.

| separation                                                | countermodel                                                                                                             | Lean                           | place                                     |
| --------------------------------------------------------- | ------------------------------------------------------------------------------------------------------------------------ | ------------------------------ | ----------------------------------------- |
| $\mathsf{RCA}_0 \nvdash \mathrm{Con}(\mathsf{I}\Sigma_1)$ | a model of $\mathsf{I}\Sigma_1$ in which $\mathrm{Con}(\mathsf{I}\Sigma_1)$ is false, with its $\Delta_1$-definable sets | `not_rca₀_entails_con_isigma1` | from Corollary IX.1.11                    |
| $\mathsf{ACA}_0 \nvdash \mathrm{Con}(\mathsf{PA})$        | a model of $\mathsf{PA}$ in which $\mathrm{Con}(\mathsf{PA})$ is false, with all its definable sets                      | `not_aca₀_entails_con_peano`   | from Corollary IX.1.6                     |
| $\mathsf{ACA}_0 \nvdash \mathsf{ACA}_0'$                  | a nonstandard model of $\mathsf{PA}$ with all its definable sets                                                         | `not_aca₀_entails_aca₀Prime`   | [DzhafarovMummert2022], Proposition 5.6.6 |
| $\mathsf{RCA}_0^* \nvdash \mathsf{RCA}_0$                 | an initial segment of a nonstandard model of $\mathsf{RCA}_0$, closed under $2^x$ (an _exponential cut_)                 | `not_rca₀Star_entails_rca₀`    | [SimpsonSmith1986]; §X.4                  |
| $\mathsf{RCA}_0 \nvdash \mathsf{B}\Sigma^0_2$ | the $\Sigma_2$-definable elements of a model of $\mathsf{PA}$ in which $\mathrm{Con}(\mathsf{PA})$ is false, with their $\Delta_1$-definable sets | `Zoo.not_rca₀_entails_bSigma0_two` | [ParisKirby1978]; [DzhafarovMummert2022], Theorem 6.3.4 |

The models in the first two rows exist by Gödel's second incompleteness theorem ([an example
page](/examples/nonstandard/) explains the construction). The two systems in each of the last three
rows have the same ω-models. In the third row this is because for each standard $n$ the first $n$
jumps exist by $\mathsf{ACA}_0$, so the two systems can differ only at a nonstandard $n$. In the
last two rows it is because the systems differ only in induction or bounding, and in the standard
numbers every instance of induction and of bounding holds.

For the fourth row, take a nonstandard number $a$ and keep the numbers below one of
$a, 2^a, 2^{2^a}, \dots$, for a tower of any standard height. In the new model, "the tower of height
$n$ exists" is a $\Sigma^0_1$ property that holds for $n = 0$ and passes from $n$ to $n + 1$, but
fails for $n = a$. So $\Sigma^0_1$ induction fails.

For the last row, call an element of a model $M$ of $\mathsf{PA}$ _$\Sigma_2$-definable_ if some
$\Sigma_2$ formula without parameters holds of it and of no other element of $M$. The
$\Sigma_2$-definable elements form a model of $\mathsf{I}\Sigma_1$, and a formula that is both
$\Sigma_2$ and $\Pi_2$ is true among them exactly when it is true in $M$. The sentence
$\mathrm{Con}(\mathsf{PA})$ is $\Pi_1$ and false in $M$, so it is false among them too, and one of
them, $c$, is nonstandard. Each $\Sigma_2$-definable $x$ is defined by a formula
$\exists z\, \pi(y, z)$ with $\pi$ a $\Pi_1$ formula, and the Gödel number of $\pi$, a _code_ of
$x$, is standard, hence below $c$. If $\Sigma^0_2$ bounding held among the $\Sigma_2$-definable
elements, one bound $b$ would serve for all $x < 2^c$: each would have a code $w < c$ whose formula
holds of $x$ and some $z < b$. This statement has only bounded quantifiers in front of a formula
that is both $\Sigma_2$ and $\Pi_2$, so it would be true in $M$ as well. In $M$ it is false, by a
diagonal argument. Read the numbers below $2^c$ as the subsets of $\{0, \dots, c - 1\}$. The set of
all $i < c$ that do not belong to the number with code $i$ has no code below $c$. (The library
takes for each code the least pair $(x, z)$ that satisfies its formula, so that a code names at
most one number, also in $M$.)

### Smallest ω-models

ω-models also measure a system directly: which sets belong to all of its ω-models?

| result                                                                                                                         | Lean                                          | place                                |
| ------------------------------------------------------------------------------------------------------------------------------ | --------------------------------------------- | ------------------------------------ |
| The computable sets are the smallest ω-model of $\mathsf{RCA}_0$                                                               | `Model.recSets_subset_of_rca₀`                | Corollary II.1.8                     |
| The arithmetical sets are the smallest ω-model of $\mathsf{ACA}_0$                                                             | `Model.arithSets_subset_of_aca₀`              | Corollary VIII.1.11                  |
| A set is computable if and only if it belongs to every ω-model of $\mathsf{WKL}_0$                                             | `Model.recSets_eq_sInter_wkl₀`                | Corollary VIII.2.27                  |
| Hence $\mathsf{WKL}_0$ has no smallest ω-model                                                                                 | `Model.not_exists_minimum_wkl₀`               | from Corollary VIII.2.8              |
| Low basis theorem: every infinite tree of sequences of $0$s and $1$s that is computable in $A$ has a path that is low over $A$ | `Model.exists_isPath_low_of_mem_deltaClosure` | [JockuschSoare1972]; Lemma VIII.2.16 |
| Hence $\mathsf{WKL}_0$ has an ω-model in which all sets are low                                                                | `Model.exists_wkl₀_low`                       | Corollary VIII.2.18                  |
| The model of all subsets of $\mathbb{N}$ satisfies $\Sigma^1_k$ choice and $\Sigma^1_k$ dependent choice for every $k$         | `Model.sigma1AC_full`, `Model.sigma1DC_full`  | —                                    |

## A proof calculus

All results above speak about models. For $\mathsf{RCA}_0$ and $\mathsf{ACA}_0$ the library also has
the axioms as sets of sentences, proves that these have the same models (`rca₀_iff_models_rca₀`,
`aca₀_iff_models_aca₀`), and proves a calculus of formal derivations from them sound
(`Deduction.rca₀_sound`, `Deduction.aca₀_sound`): whatever can be derived holds in every model. So a
countermodel shows that a sentence cannot be derived. For example, the calculus for $\mathsf{RCA}_0$
does not derive $\Sigma^0_1$ comprehension for the halting set
(`Deduction.rca₀_not_proves_haltingComprehension`). [Why the results mean what they
say](/guide/trust/) explains the connection.

## Not proved yet

- **Completeness of the proof calculus.** It would turn "holds in every model of $T$" into "is
  derivable from $T$" inside Lean.
- **Further equivalents.**
  - For $\mathsf{WKL}_0$: the uniqueness of algebraic closures, and the existence of real closures
    of formally real fields. Both need that $\mathsf{RCA}_0$ proves the existence of algebraic
    closures, and of real closures of ordered fields.
  - For $\mathsf{ATR}_0$: the perfect set theorem, Ulm's theorem, and the statement that every weak
    well-ordering is a well-ordering, of which only "implies $\mathsf{ACA}$" is proved.
  - In $\mathsf{ACA}_0$: a proof of Higman's lemma.
  - In analysis: the Ascoli lemma, the fixed point theorems, the Hahn–Banach theorem and the Riemann
    integral.
- **Separations of systems.** $\Sigma^1_1\text{-}\mathsf{AC}_0 \nvdash \mathsf{ATR}_0$, and
  $\Sigma^1_k\text{-}\mathsf{AC}_0 \nvdash \Sigma^1_{k+1}\text{-}\mathsf{AC}_0$ for $k \geq 2$.
- **Ramsey's theorem for pairs.** That $\mathsf{RT}^2_2$ does not imply $\mathsf{ACA}$ (Seetapun's
  theorem), and the separations among $\mathsf{RT}^2_2$, $\mathsf{SRT}^2_2$, $\mathsf{COH}$,
  $\mathsf{ADS}$ and $\mathsf{CAC}$.
- **The hierarchy of induction and bounding.** The implications are proved ([the
  subsystems](/guide/systems/#induction-and-bounding)), but only two are proved to be strict: over
  $\mathsf{RCA}_0^*$, bounding for $\Sigma^0_1$ formulas does not imply induction for them
  (`not_rca₀Star_and_bSigma0_one_entails_iSigma0_one`), and $\mathsf{RCA}_0$, which has
  $\Sigma^0_1$ induction, does not prove $\Sigma^0_2$ bounding (`Zoo.not_rca₀_entails_bSigma0_two`).

The [roadmap](https://github.com/flgrubm/revmat/blob/main/DESIGN.md#8-roadmap) says what each item
needs.
