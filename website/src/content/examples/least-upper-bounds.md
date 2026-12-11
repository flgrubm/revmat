---
title: Least upper bounds, for sequences and for classes of reals
summary: Over $\mathsf{RCA}_0$, least upper bounds of bounded sequences of reals are equivalent to arithmetical comprehension, and least upper bounds of all classes of reals that a formula defines are equivalent to $\mathsf{Z}_2$, full second-order arithmetic.
order: 6
group: Equivalences
place:
  - system: Z₂
    says: equivalent, for definable classes of reals
    equivalent: true
  - system: ACA₀
    says: equivalent, for sequences of reals
    equivalent: true
---

Analysis begins with the least upper bound principle: every nonempty set of real numbers that is
bounded above has a least upper bound. How strong is it? The answer depends on what "set" means. For
the terms of a _sequence_ of reals, the principle is equivalent over $\mathsf{RCA}_0$ to arithmetical
comprehension: the axiom that a formula defines a set of numbers if it quantifies over numbers only.
For every collection of reals that some _formula_ defines, it is equivalent to comprehension for all
formulas, that is, to the system $\mathsf{Z}_2$ of full second-order arithmetic.

| least upper bounds exist for                          | equivalent over $\mathsf{RCA}_0$ to | paper                          | Lean                          |
| ----------------------------------------------------- | ----------------------------------- | ------------------------------ | ----------------------------- |
| bounded sequences of reals                            | arithmetical comprehension          | [Simpson2009], Theorem III.2.2 | `RCA₀.seqSup_iff_aca`         |
| nonempty, bounded classes of reals given by a formula | $\mathsf{Z}_2$                      | —                              | `RCA₀.leastUpperBound_iff_z₂` |

This page explains the difference. Most of it is about the second row, and there about the reversal:
how a least upper bound can decide an arbitrary formula.

## Sequences and classes

**Sequences.** A real number of a model `𝔐` is a sequence of rationals that converges at a known rate;
[Heine–Borel and weak König's lemma](/examples/heine-borel/) explains this coding. It is a function of
the model, so it can be coded by a set. A sequence of reals is also a single object of the model
([`RealSeq`](lean:ReverseMath.RealSeq)), because one function can list the rationals of all its terms.
So "every bounded sequence of reals has a least upper bound" is one statement about the objects of the
model:

```lean decl=ReverseMath.SeqSup
```

```lean decl=ReverseMath.RealSeq.IsSup
```

**Classes.** An arbitrary collection of reals is a set of sets of numbers, and a model has no such
objects. But a formula $\varphi(X)$ with a free set variable $X$ describes one: the reals $x$ for which
$\varphi(x)$ holds. Such a collection is called a _class_, and the class is _definable_ if there is
such a formula, which may mention fixed numbers and sets of the model:

```lean decl=ReverseMath.ModelReal.DefinableClass
```

For example, the reals $x \le 1$ form a definable class, and so do the irrational reals. The formula may
also quantify over sets, and so over reals. The least upper bound principle for classes is then a scheme,
with one instance for each formula:

```lean decl=ReverseMath.LeastUpperBound
```

`C.Nonempty` and `BddAbove C` say that `C` is nonempty and bounded above, and `IsLUB C s` that `s` is a
least upper bound of `C`, all for the order `≤` of the reals of the model. The result:

```lean decl=ReverseMath.RCA₀.leastUpperBound_iff_z₂
```

## Why sequences need less

To find the least upper bound of a bounded sequence $x_0, x_1, \dots$, divide the line into steps of
length $2^{-k}$ and ask for the last step that some term reaches. The question "is there an $n$ such
that $x_n$ reaches this step?" quantifies over the _number_ $n$. So it is arithmetical, and
arithmetical comprehension answers it for all steps and all $k$ at once. The last steps reached
converge to the least upper bound (`RCA₀.seqSup_of_aca`).

For a class $C$ the question becomes "is there an $x$ in $C$ that reaches this step?". It quantifies
over reals, so over _sets_, and the formula that defines $C$ may contain further set quantifiers.
Arithmetical comprehension does not answer such questions. Comprehension for all formulas does, and
the rest of the proof can then go back to sequences.

**$\mathsf{Z}_2$ proves the principle.** Let $C$ be a nonempty class that is bounded above.

1. The rationals $q$ with $q \le x$ for some $x$ in $C$ form a set $D$, by comprehension for all
   formulas.
2. $D$ is a nonempty, bounded set of rationals. Its elements can be listed in a sequence, so $D$ has a
   least upper bound $s$, by the result for sequences.
3. $s$ is also the least upper bound of $C$. If $s < x$ for some $x$ in $C$, there is a rational $q$
   with $s < q < x$. Then $q$ is in $D$, so $q \le s$, a contradiction. And every upper bound of $C$ is
   an upper bound of $D$, so it is at least $s$.

In Lean this is `Z₂.leastUpperBound`.

## A least upper bound decides a formula

For the reversal, let $P(i)$ be a property of numbers, defined by any formula. The least upper bound
principle has to show that $\{i \mid P(i)\}$ is a set. The idea is to write the truth values
$P(0), P(1), \dots$ into the digits of a real $s$, to obtain $s$ as a least upper bound, and to read
the digits back.

### Which digits

The obvious choice is base $2$, with digit $1$ at the places where $P$ holds. It fails, because two
different properties can give the same real: if $P$ holds only for $0$, the real is
$\tfrac12 = 0.1000\ldots$, and if $P$ holds for every number except $0$, it is
$0.0111\ldots = \tfrac12$ as well.

So use base $4$, with digit $3$ where $P$ holds and digit $0$ where it does not:

$$s = \sum_{i \,:\, P(i)} \frac{3}{4^{i+1}}.$$

Two such sums whose digits first differ at place $i$ cannot be equal. The digits after place $i$ add at most
$4^{-(i+1)}$ in total, while the digit at place $i$ contributes either $0$ or $3 \cdot 4^{-(i+1)}$.

As an example for the rest of the page, let $P$ hold for $0$ and $2$ only. Then

$$s = 0.303 \text{ in base } 4 = \frac34 + \frac{3}{64} = \frac{51}{64}.$$

### The real as a least upper bound

The sum over all $i$ with $P(i)$ cannot be formed directly, because the model is not yet known to
contain the set $\{i \mid P(i)\}$. But a _finite_ set of numbers is coded by a single number, so for
every finite set $F$ of numbers with property $P$ the model has the rational sum over $F$.

Let $C$ be the class of the reals $x$ that satisfy $x \le \sigma$ for one of these finite sums $\sigma$.
It is definable, because the formula for $P$ may be used in the formula for $C$: "there is a finite set $F$, all of whose
elements have property $P$, with $x \le$ the sum over $F$". It contains $0$, the sum over the empty set,
and $1$ is an upper bound. So it has a least upper bound $s$. In the example the finite sums are

| $F$ | $\varnothing$ | $\{2\}$         | $\{0\}$          | $\{0, 2\}$       |
| --- | ------------- | --------------- | ---------------- | ---------------- |
| sum | $0$           | $\tfrac{3}{64}$ | $\tfrac{48}{64}$ | $\tfrac{51}{64}$ |

and $s$ is the largest of them. If $P$ holds for infinitely many numbers, there is no largest finite
sum, and $s$ is the limit.

### Reading the digits back

Let $i$ be a number and $p = 4^{-(i+1)}$, the value of one unit at place $i$. Every sequence $t$ of
$i+1$ digits $0$ and $3$ has a value $l$, a multiple of $p$. If $s$ starts with the digits $t$, then
$l \le s \le l + p$, because the later digits add at most $p$. To find these digits, look for a $t$ with

$$l - p < s < l + 2p.$$

In the example, let $i = 1$, so that $p = \tfrac{1}{16}$ and $s = \tfrac{51}{64} = 12.75\,p$:

| digits $t$ | value $l$ | interval $(l - p,\; l + 2p)$ | contains $s = 12.75\,p$ |
| ---------- | --------- | ---------------------------- | ----------------------- |
| $00$       | $0$       | $(-p,\; 2p)$                 | no                      |
| $03$       | $3p$      | $(2p,\; 5p)$                 | no                      |
| $30$       | $12p$     | $(11p,\; 14p)$               | yes                     |
| $33$       | $15p$     | $(14p,\; 17p)$               | no                      |

So the digits are $30$, and the digit at place $1$ is $0$: $P(1)$ fails.

Two things make this a decision procedure in $\mathsf{RCA}_0$:

- **Only one $t$ fits.** The values of different digit sequences are at least $3p$ apart, and the
  intervals have length $3p$, so they do not overlap.
- **The right $t$ is found by a search.** $\mathsf{RCA}_0$ cannot decide in general whether a real is
  below a rational, because the two may be equal and no approximation shows that. But if a strict
  inequality $s < q$ holds, a good enough approximation of $s$ confirms it. The interval has some room on
  both sides of $[l, l + p]$, so both inequalities are strict for the right $t$, even when $s = l$ or
  $s = l + p$.

So "some $t$ with digit $3$ at place $i$ fits" and "some $t$ with digit $0$ at place $i$ fits" are both
$\Sigma^0_1$, and exactly one of them is true. The first one is equivalent to $P(i)$, and
$\{i \mid P(i)\}$ exists by $\Delta^0_1$ comprehension. The formula for $P$, however complicated, was
used only to define the class.

### Why the digit is right

It remains to check that the digit at place $i$ is $3$ exactly when $P(i)$ holds. One cannot argue "let
$F$ be the set of the $j \le i$ with $P(j)$", because the model is not yet known to contain this set. But
$s$ is a _least_ upper bound, so $s - p$ is not an upper bound of $C$, and some finite set $F$ of numbers
with property $P$ has a sum above $s - p$. Let $t$ be the first $i + 1$ digits of this sum and $l$ their value. Then
$l \le s < l + 2p$, since the sum over $F$ is at most $l + p$.

- If the digit of $t$ at place $i$ is $3$, then $i$ is in $F$, so $P(i)$ holds.
- If the digit is $0$ and $P(i)$ held, then the elements of $F$ below $i$ together with $i$ would form a
  finite set of numbers with property $P$. Its sum is $l + 3p$, which is more than $s$, although $s$ is
  an upper bound. So $P(i)$ fails.

In the example with $i = 1$, the bound is $s - p = \tfrac{47}{64}$. The set $F = \{0\}$ has the sum
$\tfrac{48}{64}$, which is above it, and its digits are $30$. If $P(1)$ held, $\{0, 1\}$ would have the
sum $\tfrac{60}{64} > s$.

### In Lean

```lean decl=ReverseMath.RCA₀.comprehension_of_leastUpperBoundREq
```

The conclusion `𝔐.ComprehensionScheme .all` is comprehension for all formulas. The hypothesis
`LeastUpperBoundREq` is the principle for fewer classes. Two sequences of rationals can represent the
same real, and a formula may hold for one of them and not for the other. `LeastUpperBoundREq` speaks only
about classes that contain with a real also every representation of it, which are the sets of reals in the
usual sense. The class $C$ of the proof is of this kind, so the restricted principle is strong enough.

| step                                      | in Lean                                                                                                                    |
| ----------------------------------------- | -------------------------------------------------------------------------------------------------------------------------- |
| the class $C$                             | `belowSums P`; `belowSums_definable hP` proves that it is definable                                                        |
| the value of $k$ digits of $t$            | `dyad 3 t k`, where `t` is a sequence of `0` and `1` that marks the digits `3`                                             |
| the least upper bound                     | `obtain ⟨s, hs⟩ := h (belowSums P) …`, with proofs that $C$ respects equality of reals, contains $0$ and is bounded by $1$ |
| the digit of $s$ at place $i$ is right    | `exists_approx hs i`                                                                                                       |
| some $t$ with entry `e` at place $i$ fits | `ApproxCode s e i`; it is $\Sigma^0_1$ by `approxCode_definable`                                                           |
| only one $t$ fits                         | `approxCode_unique`                                                                                                        |
| $P(i)$ iff the digit is $3$               | `h1`: `P i ↔ ApproxCode s 1 i`, and `h0`: `P i ↔ ¬ApproxCode s 0 i`                                                        |
| $\Delta^0_1$ comprehension                | `RCA₀.setOf_mem`, with the $\Sigma^0_1$ definition from `h1` and the $\Pi^0_1$ definition from `h0`                        |

Most of these lemmas are private to
[`Principles.LeastUpperBound`](lean:ReverseMath.Principles.LeastUpperBound). The values of digit sequences
are in [`Numbers.Expansion`](lean:ReverseMath.Numbers.Expansion), for any base: the same module serves the
binary and ternary expansions in the proof of the Heine–Borel theorem.

Together with the first direction, this gives three equivalent statements over $\mathsf{RCA}_0$:

```lean decl=ReverseMath.RCA₀.leastUpperBound_tfae
```

## What the result says

The least upper bound principle of a first analysis course, read for all definable classes of reals,
proves everything that second-order arithmetic can prove. Even $\Pi^1_1\text{-}\mathsf{CA}_0$, the
strongest of the five systems that classify most theorems of ordinary mathematics, does not prove it
(`Zoo.not_pi11CA₀_entails_leastUpperBound`). Most theorems of analysis need much less, because they use least upper bounds only of sequences.

## What to try next

- **Sequences, by the same trick.** Let $P(i)$ be $\exists m\, \theta(i, m)$ with $\theta$ bounded.
  Show in $\mathsf{RCA}_0$ that the finite sums for $P$ can be listed in a sequence of rationals. Then
  the argument of this page derives $\Sigma^0_1$ comprehension from least upper bounds of sequences, and
  $\Sigma^0_1$ comprehension is equivalent to arithmetical comprehension
  (`RCA₀.aca_iff_sigma01CA`). The library takes another route, through the monotone convergence theorem
  and the sums $\sum_n 2^{-f(n)}$ for a one-to-one function $f$ (`RCA₀.rangeInj_of_mct`).
- **Reals without a rate.** If a real is any Cauchy sequence of rationals, without a known rate of
  convergence, $\mathsf{RCA}_0$ itself proves that bounded sequences of reals have least upper bounds
  (`SlowRealSeq.BoundedAbove.exists_isSup`). The strength in the first row of the table lies in the rate.
- **Less comprehension.** In $\Pi^1_1\text{-}\mathsf{CA}_0$, comprehension is restricted to $\Pi^1_1$
  formulas: one universal set quantifier in front of an arithmetical formula. The page on
  [β-models](/examples/beta-models/) shows that even this much is more than $\mathsf{ATR}_0$ proves.
