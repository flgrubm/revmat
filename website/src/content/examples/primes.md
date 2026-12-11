---
title: 'Below $\mathsf{RCA}_0$: infinitely many primes, and lists of infinite sets'
summary: A system with less induction than $\mathsf{RCA}_0$ still proves that there are infinitely many primes, but not that every infinite set can be listed in increasing order; with a model in which such a list is missing.
order: 9
group: Separations by countermodels
place:
  - system: RCA₀
    says: fails in the model
    open: true
  - system: RCA₀*
    says: holds in the model
---

Reverse mathematics usually starts from the base system $\mathsf{RCA}_0$ and asks which axioms a
theorem needs on top of it. This page asks the question one level down: which theorems use the
full strength of $\mathsf{RCA}_0$ itself? Two statements that look equally harmless turn out to
differ.

- **There are infinitely many primes.** The weaker system $\mathsf{RCA}_0^*$ proves this.
- **Every infinite set of numbers is the range of a strictly increasing function**, so it can be
  listed in increasing order. $\mathsf{RCA}_0^*$ does not prove this. Over $\mathsf{RCA}_0^*$ it is
  equivalent to $\mathsf{RCA}_0$.

What separates them is induction: the first proof can be given a bound in advance, and the second
cannot.

```lean decl=ReverseMath.RCA₀Star.isInfinite_setOf_prime statement
```

```lean decl=ReverseMath.RCA₀Star.increasingEnumeration_iff_rca₀ statement
```

## Two strengths of induction

To prove a property $P(n)$ for all $n$ by induction, one needs the induction axiom for $P$. The
two systems differ in the properties for which they have it.

A _bounded_ formula, also called $\Sigma^0_0$, searches only below a bound that is known in
advance. "$m$ divides $N$" is bounded: $\exists q \le N\,(N = m \cdot q)$. A $\Sigma^0_1$ formula may
also search without a bound, as in "there is a number $N$ that all of $1, \dots, k$ divide".

$\mathsf{RCA}_0$ has induction for all $\Sigma^0_1$ formulas. $\mathsf{RCA}_0^*$
([SimpsonSmith1986]; [Simpson2009], Definition X.4.1) has it for bounded formulas only, and adds
the axiom that $2^x$ exists for every $x$, which $\mathsf{RCA}_0$ proves. Both have the same basic
axioms of arithmetic and the same set existence axiom, $\Delta^0_1$ comprehension: a set exists if a
$\Sigma^0_1$ formula defines it and another one defines its complement.

```lean decl=ReverseMath.RCA₀Star
```

Here `𝔐` is a model, with numbers `𝔐.N` and sets `𝔐.sets`. `RCA₀Star.Base` contains the basic
axioms and bounded induction, and `Exponential x y` is a bounded formula for $y = 2^x$. A proof "in
$\mathsf{RCA}_0^*$" is a proof about an arbitrary model `𝔐` with `[RCA₀Star 𝔐]`. Adding
$\Sigma^0_1$ induction, written `ISigma0 1 𝔐`, gives $\mathsf{RCA}_0$ back:

```lean decl=ReverseMath.rca₀_iff_rca₀Star statement
```

## Euclid's proof with a bound

**On paper.** Given $n$, we look for a prime greater than $n$.

1. Some $N > 0$ is divisible by all of $1, \dots, n$, for example $n!$.
2. Some prime $p$ divides $N + 1$: its least divisor greater than $1$.
3. $p > n$, because otherwise $p$ divides $N$ and $N + 1$, and hence $1$.

For $n = 5$ this gives $N = 120$ and $N + 1 = 121 = 11^2$, so $p = 11$.

Steps 2 and 3 are no problem for $\mathsf{RCA}_0^*$. The search for the least divisor never goes
beyond $N + 1$, so bounded induction is enough.

Step 1 is an induction. Starting from $1$, multiply by $1$, by $2$, and so on up to $n$. The
statement proved by induction on $k$ is "there is an $N > 0$ that all of $1, \dots, k$ divide". It
does not say how large $N$ is, so it is $\Sigma^0_1$, and $\mathsf{RCA}_0^*$ has no induction axiom
for it.

The repair is to say in advance how large $N$ can become. We need only $k \le n$, and every factor
is at most $n \le 2^n$. So after $k$ factors the product is at most

$$
(2^n)^k = 2^{nk} \le 2^{n^2}.
$$

The number $B = 2^{n^2}$ depends on $n$ but not on $k$, and it exists by the axiom on
exponentiation. The induction now proves

$$
k \le n \;\rightarrow\; \exists N \le 2^{nk}\,\big(N > 0 \text{ and all of } 1, \dots, k
\text{ divide } N\big).
$$

All numbers it mentions are at most $B$, so the formula is bounded. For $n = 5$ the products are
$1, 2, 6, 24, 120$, far below $B = 2^{25} = 33\,554\,432$.

**In Lean.** The proof has the same three steps:

```lean decl=ReverseMath.RCA₀Star.exists_prime_gt
```

- `exists_pos_forall_dvd n` is step 1, a private lemma of
  [`Principles.InfinitelyManyPrimes`](lean:ReverseMath.Principles.InfinitelyManyPrimes). It
  obtains $B$ from `exp_total (n * n)` and then uses `RCA₀Star.induction`, the induction axiom for
  bounded formulas.
- `RCA₀Star.exists_prime_dvd` is step 2.
- The rest is step 3.

`Prime` is Mathlib's notion, applied to the numbers of the model. `RCA₀Star.prime_iff` shows that it
means what it should: $p > 1$, and the only divisors of $p$ are $1$ and $p$. This is a bounded
formula, so the primes form a set of the model (`RCA₀Star.setOf_prime_mem`). This set is infinite,
as the statement quoted at the top says. In arithmetic, _infinite_ (`IsInfinite`) means unbounded:
above every number there is an element of the set.

## Listing an infinite set

Now let $X$ be any infinite set. To list it in increasing order, let $g(0)$ be its least element,
and let $g(n + 1)$ be the least element of $X$ above $g(n)$. Each step is harmless, since $X$ has
an element above $g(n)$. But to have $g(n)$ for _every_ $n$ is again an induction, on the
statement "the first $n$ steps can be carried out". It asks for a number $g(n)$ without saying how
large it is, so it is $\Sigma^0_1$.

In $\mathsf{RCA}_0$ this is fine ([Simpson2009], Lemma II.3.6; `RCA₀.increasingEnumeration`). In
$\mathsf{RCA}_0^*$ one would want a bound as for the primes. But nothing is known about $X$ except
that it has an element above every number, and the gaps between its elements may be large. The next
section shows a model in which they are too large.

The statement in Lean says of a model that each of its infinite sets has such a list:

```lean decl=ReverseMath.IncreasingEnumeration
```

The condition `{p | ∃ n, p = ⟪n, f n⟫} ∈ 𝔐.sets` says that the list itself belongs to the model:
the set of pairs $\langle n, f(n)\rangle$ is one of its sets.

## A model with a set that cannot be listed

In the true natural numbers induction holds for every property. So a model of $\mathsf{RCA}_0^*$
without $\Sigma^0_1$ induction must have _nonstandard_ numbers, numbers larger than each of
$0, 1, 2, \dots$. [The page on nonstandard models](/examples/nonstandard/) explains how such models arise.
We start with a model $M$ of $\mathsf{RCA}_0$ that has a nonstandard number $a$, and cut off its
upper part.

**The cut.** In $M$, primitive recursion gives the function

$$
f(0) = a, \qquad f(n + 1) = 2^{f(n)},
$$

whose values are $a,\ 2^a,\ 2^{2^a},\ \dots$. It is defined for every number $n$ of $M$,
also for $n = a$. Let $I$ consist of the numbers below $f(n)$ for some _standard_ $n$, one of the
true natural numbers:

$$
0 < 1 < 2 < \dots < a < 2^a < 2^{2^a} < \dots < f(a).
$$

All numbers in this line except the last are in $I$. The number $f(a)$ is not, because $a$ is larger
than every standard $n$, so that $f(a) \ge f(n)$. The new model has the numbers $I$ and, for each
set of $M$, the part of it that lies in $I$.

**$\Sigma^0_1$ induction fails.** Consider the property "$f(n)$ exists" of the numbers $n$ of the
new model.

- It holds for $n = 0$, as $a$ is in $I$.
- If it holds for $n$, then it holds for $n + 1$: if $f(n)$ is below $f(m)$ for a standard $m$,
  then $2^{f(n)}$ is below $f(m + 1)$.
- It fails for $n = a$. The number $a$ is in $I$, but $f(a)$ is not.

**A set that cannot be listed.** Let $S = \{a,\ 2^a,\ 2^{2^a},\ \dots\}$ be the set of those values
of $f$ that lie in $I$, which are the $f(n)$ with $n$ standard. It is a set of the new model, as the
part in $I$ of the range of $f$. (The range is a set of $M$: since $n \le f(n)$, whether $y$ is a
value of $f$ is decided by $f(0), \dots, f(y)$.) For the new model $S$ is infinite, because every
number of $I$ is below some element of $S$.

Suppose that $g$ is a strictly increasing function from $I$ to $S$. The value $g(a)$ is an element
of $S$, so $g(a) = f(n)$ for a standard $n$. Exactly $n$ elements of $S$ are smaller:
$f(0), \dots, f(n-1)$. But $n < a$, so the $n + 1$ elements $g(0) < g(1) < \dots < g(n)$ of $S$ are
all smaller than $g(a)$, a contradiction.

In short, below each element of $S$ there are only finitely many others, but $g(a)$ would have one
below it for each of the infinitely many numbers smaller than $a$.

**$\mathsf{RCA}_0^*$ still holds.** The set $I$ is an _exponential cut_: with each number it
contains all smaller ones, and with $x$ also $2^x$. This is enough. A bounded formula searches only
below numbers of $I$, so it says the same in $I$ as in $M$, and bounded induction carries over.
$\Delta^0_1$ comprehension takes more work, which the module
[`NonstandardModel.ExponentialCut`](lean:ReverseMath.NonstandardModel.ExponentialCut) explains. In
Lean, for any exponential cut that omits some number `b`:

```lean decl=ReverseMath.Model.IsExpCut.rca₀Star statement
```

The particular cut above gives the countermodel to $\Sigma^0_1$ induction:

```lean decl=ReverseMath.Model.exists_rca₀Star_not_iSigma0_one statement
```

The hypothesis `ha` says that `a` is nonstandard. The middle condition `BSigma0 1 𝔑` is
$\Sigma^0_1$ bounding, a principle weaker than $\Sigma^0_1$ induction, which the cut satisfies.

## The equivalence

The library does not argue with the set $S$. It proves more: in _every_ model of $\mathsf{RCA}_0^*$
where $\Sigma^0_1$ induction fails, some infinite set has no increasing list. The proof turns the
example into a general argument.

**On paper.** Assume that every infinite set can be listed. Let $P(x)$ be the formula
$\exists y\, \theta(x, y)$ with $\theta$ bounded, and assume $P(0)$ and that $P(x)$ implies
$P(x + 1)$. We want $P(a)$ for a given $a$. In the example, $\theta(x, y)$ is "$y = f(x)$".

1. Let $X$ be the set of pairs $\langle x, y\rangle$ such that $y$ is the least number with the
   following property: each of $0, \dots, x$ has a witness for $\theta$ that is at most $y$. This is
   a bounded condition, so $X$ exists. In the example, $X$ consists of the pairs
   $\langle n, f(n)\rangle$ that lie in the cut. Pairs are coded by numbers, and along $X$ the codes
   increase with $x$.
2. $X$ is infinite. Suppose that some $m$ is at least as large as every element of $X$. Then the
   bounded statement "each of $0, \dots, x$ has a witness that is at most $m$" passes from $x$ to
   $x + 1$, and by bounded induction it holds for every $x$. So $X$ has an element with first
   component $m + 1$. Its code is larger than $m$, a contradiction.
3. Let $g$ list $X$ in increasing order. The first components of $g(0), g(1), \dots$ increase too,
   so the first component of $g(a)$ is at least $a$. Its second component therefore bounds a
   witness for $a$, and $P(a)$ holds.

So the list does the recursion that $\mathsf{RCA}_0^*$ cannot do by itself.

**In Lean.**

```lean decl=ReverseMath.RCA₀Star.increasingEnumeration_iff_iSigma0_one
```

The argument above is `RCA₀Star.iSigma0_one_of_exists_strictMono`. The library's $\Sigma^0_1$
formulas may have bounded quantifiers in front of the unbounded one. To bring them into the form
$\exists y\, \theta(x, y)$, the proof uses the argument a first time to obtain $\Sigma^0_1$
bounding, and then a second time for induction. The equivalence with $\mathsf{RCA}_0$, quoted at the
top, follows by `rca₀_iff_rca₀Star`.

With the countermodel, this gives the separation:

```lean decl=ReverseMath.Zoo.not_rca₀Star_entails_increasingEnumeration
```

`T ⊨ₛ P` says that every model of `T` has the property `P`. The part `∃ _ : RCA₀Star 𝔐` is only
needed for Lean to accept the statement: pairs, and with them `IncreasingEnumeration 𝔐`, are
defined for models with bounded induction, and this part provides it.

So "there are infinitely many primes" holds already in $\mathsf{RCA}_0^*$, because
exponentiation bounds the search, while "every infinite set can be listed in increasing order" is
$\Sigma^0_1$ induction in another form.

## What to try next

- **Is exponentiation needed for the primes?** Whether bounded induction alone proves that there
  are infinitely many primes is, as far as is known, an open question. [ParisWilkieWoods1988] show
  that a weak pigeonhole principle for bounded formulas suffices; the introduction of
  [`Principles.InfinitelyManyPrimes`](lean:ReverseMath.Principles.InfinitelyManyPrimes) says more.
- **An exercise.** Formalize the argument about the set $S$: in the model of an exponential cut
  given by the tower $f$, no strictly increasing function takes all its values in $S$. The cut is
  `Model.isExpCut_tower`.
- **One level up.** [Hirst's theorem](/examples/hirst/) is about induction too: over
  $\mathsf{RCA}_0$, a form of the pigeonhole principle is equivalent to $\Sigma^0_2$ bounding.
