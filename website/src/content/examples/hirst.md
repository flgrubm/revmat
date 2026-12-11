---
title: 'Hirst''s theorem: $\mathsf{RT}^1_{<\infty}$ is $\mathsf{B}\Sigma^0_2$'
summary: Over $\mathsf{RCA}_0$, Ramsey's theorem for colorings of numbers with any number of colors of the model is equivalent to $\Sigma^0_2$ bounding; both directions, following the paper proof.
order: 5
group: Equivalences
place:
  - axiom: '$\mathsf{B}\Sigma^0_2$'
    says: equivalent to $\mathsf{RT}^1_{<\infty}$
    equivalent: true
    open: true
  - system: RCA₀
    says: proves neither
---

Ramsey's theorem for singletons is the infinite pigeonhole principle: if the numbers are colored
with finitely many colors, infinitely many of them get the same color. With unboundedly many
colors, written $\mathsf{RT}^1_{<\infty}$, it is equivalent over $\mathsf{RCA}_0$ to the bounding
scheme $\mathsf{B}\Sigma^0_2$, a scheme with only number quantifiers ([Hirst1987];
[Hirschfeldt2014]). In the library this is
[`RCA₀.rt1_all_iff_bSigma0_two`](lean:ReverseMath.RCA₀.rt1_all_iff_bSigma0_two).

The theorem is unusual among reverse-mathematical equivalences. Most of them measure a principle
by which sets it makes exist. This one measures a combinatorial principle about sets by a scheme
that quantifies only over numbers (its formulas may mention sets as parameters), and that
strength is invisible in ω-models, the models whose numbers are the standard natural numbers.
This page states both principles, explains why only nonstandard models see the theorem, and goes
through both directions of the proof as they are in Lean.

## The statement on paper

- $\mathsf{RT}^1_k$: for every coloring $c : \mathbb{N} \to k$ there is an infinite set $H$ on
  which $c$ is constant (a _homogeneous_ set).
- $\mathsf{RT}^1_{<\infty}$: $\forall k\, \mathsf{RT}^1_k$, a single statement that quantifies
  over the number of colors $k$.
- $\mathsf{B}\Sigma^0_2$, $\Sigma^0_2$ bounding (also called collection): for every $\Sigma^0_2$
  formula $\varphi(x, y)$ with parameters,
  $$\forall x < a\; \exists y\; \varphi(x, y) \;\to\; \exists b\; \forall x < a\; \exists y < b\; \varphi(x, y).$$
  If each of the numbers below $a$ has a witness, then all of them have witnesses below one
  common bound $b$.

**Hirst's theorem.** Over $\mathsf{RCA}_0$, $\mathsf{RT}^1_{<\infty} \leftrightarrow \mathsf{B}\Sigma^0_2$.

## Why only nonstandard models see it

In $\mathbb{N}$ both sides are trivial. $\mathsf{RT}^1_k$ for a natural number $k$ is the infinite
pigeonhole principle, and bounding for $x < a$ takes the largest of the $a$ witnesses. The same
holds in every ω-model, a model whose numbers are $\mathbb{N}$ and whose sets are some family
`𝓢 : Set (Set ℕ)` ([`Model.omega 𝓢`](lean:ReverseMath.Model.omega)). Induction holds there for
every formula ([`Model.omega_inductionScheme`](lean:ReverseMath.Model.omega_inductionScheme)),
and induction gives bounding ([`ISigma0.bSigma0`](lean:ReverseMath.ISigma0.bSigma0)). So both
sides of Hirst's theorem hold in every ω-model of $\mathsf{RCA}_0$, and no ω-model can tell them
apart.

The content of the theorem lies in nonstandard models, whose numbers include elements beyond all
of $0, 1, 2, \dots$. There the number of colors $k$ may be nonstandard, and the interval $[0, a)$
in the bounding scheme may be infinite from outside while the model regards it as finite.

For each _standard_ $k$, $\mathsf{RCA}_0$ proves $\mathsf{RT}^1_k$
([`RCA₀.rt1_nat`](lean:ReverseMath.RCA₀.rt1_nat)). The proof is an induction on $k$ outside the
model, so it is one proof for each $k$. Inside the model it would be an induction on a statement
that quantifies over sets, which $\mathsf{RCA}_0$ does not have. For a nonstandard $k$, the
pigeonhole argument has to collect $k$ bounds, one for each color that occurs only finitely
often, under a single bound. That is an instance of bounding.

Bounding sits between two levels of induction:
$\mathsf{I}\Sigma^0_2 \to \mathsf{B}\Sigma^0_2 \to \mathsf{I}\Sigma^0_1$. Both implications are
strict, and $\mathsf{RCA}_0$, whose induction is $\mathsf{I}\Sigma^0_1$, does not prove
$\mathsf{B}\Sigma^0_2$: $\mathsf{I}\Sigma_1$ does not prove $\mathsf{B}\Sigma_2$
([HajekPudlak1993]), and a model of $\mathsf{I}\Sigma_1$ expands to a model of $\mathsf{RCA}_0$
with the same numbers ([Simpson2009], §IX.1). The implications are in the library
([`Theories.Collection`](lean:ReverseMath.Theories.Collection)); their strictness needs
nonstandard models and is not formalized.

Hirst's theorem places $\mathsf{RT}^1_{<\infty}$ exactly at $\mathsf{B}\Sigma^0_2$ in this
hierarchy. Its strength is measured by induction and bounding, not by which sets exist.

## The statement in Lean

```lean decl=ReverseMath.RCA₀.rt1_all_iff_bSigma0_two
```

`[RCA₀ 𝔐]` makes `𝔐` an arbitrary model of $\mathsf{RCA}_0$, possibly nonstandard
([The subsystems](/guide/systems/)). In
`∀ k, RT1 𝔐 k` the variable `k` ranges over the numbers `𝔐.N` of the model, nonstandard ones
included; this is $\mathsf{RT}^1_{<\infty}$. For a standard number of colors,
[`RCA₀.rt1_nat`](lean:ReverseMath.RCA₀.rt1_nat) takes `k : ℕ` and casts it into `𝔐.N`; a test of
the library uses it for three colors:

```lean
example (𝔐 : Model) [RCA₀ 𝔐] : RT1 𝔐 3 := RCA₀.rt1_nat 3
```

### Ramsey's theorem for singletons

```lean decl=ReverseMath.RT1
```

[`RT1 𝔐 k`](lean:ReverseMath.RT1): every function `c` of the model (`c ∈ 𝔐.funs`, a function
whose graph is a set of the model, [`Model.funs`](lean:ReverseMath.Model.funs)) with values below
`k` is constant ([`Model.ConstOn`](lean:ReverseMath.Model.ConstOn)) on an infinite set `H` of the
model. "Infinite" is [`IsInfinite`](lean:ReverseMath.IsInfinite): unbounded, `∀ n, ∃ s ∈ H, n < s`.
The definition assumes that the first-order part satisfies `𝗜𝚺₁`, which every model of
$\mathsf{RCA}_0$ does ([`RCA₀.models_ISigma1`](lean:ReverseMath.RCA₀.models_ISigma1)).

### Bounding

```lean decl=ReverseMath.Model.BoundingScheme
```

```lean decl=ReverseMath.BSigma0
```

```lean decl=ReverseMath.BPi0
```

[`Model.BoundingScheme c`](lean:ReverseMath.Model.BoundingScheme) is bounding for every relation
`R` defined in `𝔐` by a formula of class `c` with parameters
([`DefinableRel`](lean:ReverseMath.Model.DefinableRel)). [`BSigma0 2`](lean:ReverseMath.BSigma0)
is $\mathsf{B}\Sigma^0_2$ and [`BPi0 1`](lean:ReverseMath.BPi0) is $\mathsf{B}\Pi^0_1$.

One convention differs from the usual one. On paper a $\Sigma^0_2$ formula is often taken to be
$\exists m\, \forall t\, \theta$ with $\theta$ bounded. The classes $\Sigma^0_n$, $\Pi^0_n$ of the
library also allow bounded quantifiers anywhere in the formula, for example in front of an
unbounded one ([`Syntax.Hierarchy`](lean:ReverseMath.Syntax.Hierarchy)), so they are in general
larger. Under $\mathsf{B}\Pi^0_1$ every $\Sigma^0_2$ formula of the library is equivalent to one
of the form $\exists m\, \theta$ with $\theta$ in $\Pi^0_1$
([`Model.SigmaNormalForm.of_definable`](lean:ReverseMath.Model.SigmaNormalForm.of_definable)),
so in the presence of bounding the two conventions agree.

## Σ⁰₂ bounding is Π⁰₁ bounding

Both directions go through $\mathsf{B}\Pi^0_1$, bounding for $\Pi^0_1$ relations, which is
equivalent to $\mathsf{B}\Sigma^0_2$ ([HajekPudlak1993], Ch. I.2):

```lean decl=ReverseMath.bSigma0_succ_iff_bPi0 statement
```

The case used here is [`bSigma0_succ_iff_bPi0`](lean:ReverseMath.bSigma0_succ_iff_bPi0) at
`n = 1`. From left to right there is nothing to do, because every $\Pi^0_1$ relation is also
$\Sigma^0_2$. From right to left, the normal form writes a $\Sigma^0_2$ relation $\varphi(x, y)$
as $\exists z\, \theta(x, y, z)$ with $\theta$ in $\Pi^0_1$. Bounding needs a single witness, so
the two witnesses $y, z$ are contracted into one number $m$ that bounds both: the relation
"$\exists y < m\, \exists z < m\, \theta(x, y, z)$" is $\Pi^0_1$ in the library's convention, and
$\mathsf{B}\Pi^0_1$ applies to it.

## The easy direction: BΣ⁰₂ implies RT¹<∞

**Paper proof.** Let $c$ be a coloring with $k$ colors and suppose no color class
$\{n \mid c(n) = i\}$ is infinite. Then for each $i < k$ there is a bound $m$ beyond which color
$i$ does not occur. The relation "$\forall n > m,\ c(n) \neq i$" is $\Pi^0_1$, so by
$\mathsf{B}\Pi^0_1$ there is a single $b$ such that every color $i < k$ has its bound below $b$.
Now look at the color $c(b)$ of $b$ itself. It is one of the $k$ colors, so it has a bound
$m < b$, and color $c(b)$ does not occur beyond $m$. But $b > m$ has color $c(b)$, a
contradiction.

**Lean proof.**

```lean decl=ReverseMath.BSigma0.rt1
```

Line by line:

1. `intro c hc hck`: a coloring `c`, the fact that it is a function of the model, and
   `∀ n, c n < k`.
2. `hBPi`: $\mathsf{B}\Pi^0_1$, from $\mathsf{B}\Sigma^0_2$ by `bSigma0_succ_iff_bPi0`.
3. `by_contra hno`: suppose there is no infinite homogeneous set.
4. `hbd`: every color `i < k` has a bound `m`. Otherwise `{n | c n = i}` is unbounded; it is a
   set of the model by $\Delta^0_1$ comprehension ([`RCA₀.setOf_mem`](lean:ReverseMath.RCA₀.setOf_mem)),
   and homogeneous with color `i`, contrary to `hno`.
5. `hBPi … (by rm_definability) k hbd` applies $\mathsf{B}\Pi^0_1$. The side condition, that
   `fun i m ↦ ∀ n, m < n → c n ≠ i` is $\Pi^0_1$, is found by the tactic `rm_definability`
   ([`Meta.Definability`](lean:ReverseMath.Meta.Definability)). The result is the common bound `b`.
6. The color `c b` has a bound `m < b`; applied to `n = b` it says `c b ≠ c b`.

## The hard direction: RT¹<∞ implies BΣ⁰₂

By `bSigma0_succ_iff_bPi0` it suffices to prove $\mathsf{B}\Pi^0_1$.

**Paper proof.** Let $R(i, m)$ be a $\Pi^0_1$ relation, $R(i, m) \leftrightarrow \forall t\,
\Theta(i, m, t)$ with $\Theta$ bounded, such that every $i < a$ has a witness $m$. Suppose that
the witnesses are not bounded: for every $b$ some $i < a$ has no witness below $b$. Build a
coloring with $a$ colors that has no infinite homogeneous set, which contradicts
$\mathsf{RT}^1_a$.

The natural coloring would give $s$ the least $i < a$ that has no witness below $s$. That
coloring is in general only $\Delta^0_2$ ("no witness below $s$" is $\Sigma^0_1$, "every smaller
$i$ has one" is $\Pi^0_1$), so it need not be a function of the model. The proof instead uses
approximations to the least witnesses that stage $s$ finds by bounded search, and these are
functions of the model.

1. **Approximations.** At stage $s$, let $\mu(s, i)$ be the least $m \le s$ such that $m = s$ or
   $\Theta(i, m, t)$ holds for all $t < s$: the least witness for $i$ as far as stage $s$ can
   see. Then $\mu(s, i) \le s$, $\mu$ is nondecreasing in $s$, and $\mu(s, i) \le m$ for every
   witness $m$ of $R(i, \cdot)$. It is defined by bounded search, so its graph is $\Sigma^0_0$.
2. **Leader coloring.** Color stage $s$ by the least $i < a$ for which $\mu(s, i)$ is maximal
   among the $\mu(s, j)$, $j < a$. Because $\mu$ has a $\Sigma^0_0$ graph, this coloring is a
   function of the model.
3. **A homogeneous set gives a bound.** Suppose $H$ is infinite with color $i_0$, and let $m_0$ be
   a witness for $i_0$. For any stage $s$ and $j < a$ pick $s' > s$ in $H$; then
   $$\mu(s, j) \le \mu(s', j) \le \mu(s', i_0) \le m_0.$$
   The first inequality holds because $\mu$ is nondecreasing, the second because $s'$ has color
   $i_0$, so $i_0$ leads at stage $s'$, and the third because $m_0$ is a witness for $i_0$. So
   all approximations stay at most $m_0$.
4. **Contradiction.** The witnesses are not bounded, so for $b = m_0 + 1$ some $j < a$ has no
   witness below $m_0 + 1$. Each $m \le m_0$ is then refuted at some stage: some $t$ has
   $\neg\Theta(j, m, t)$. By $\Sigma^0_1$ bounding, which $\mathsf{RCA}_0$ proves, all these
   stages lie below one $T$. At a stage $s$ later than $T$ and $m_0$, no $m \le m_0$ is a
   candidate any more, so $\mu(s, j)$ is larger than $m_0$, contrary to step 3.

Only $\mathsf{RT}^1_a$ for the length $a$ of the given interval is used. A nonstandard $a$ needs a
coloring with nonstandard many colors, which is why the theorem needs
$\mathsf{RT}^1_{<\infty}$ and not only the standard instances.

**Lean proof.**

```lean decl=ReverseMath.RT1.bPi0_one
```

[`RT1.bPi0_one`](lean:ReverseMath.RT1.bPi0_one) follows the paper proof step by step. Each step is
a lemma private to the module [`Principles.RamseyBounding`](lean:ReverseMath.Principles.RamseyBounding);
the source link of the declaration above shows them.

- `intro R hR a htot; by_contra hne; push Not at hne`: the $\Pi^0_1$ relation `R`, its
  definability `hR`, totality `htot` on `[0, a)`, and the negated conclusion `hne`: for every `b`
  some `i < a` has no witness below `b`.
- `exists_pi01_normalForm` writes `R i m ↔ ∀ t, Θ i m t` with `Θ` bounded, from
  [`RCA₀.pi01_normalForm`](lean:ReverseMath.RCA₀.pi01_normalForm).
- `exists_approx` is step 1. It builds `μ` from the $\Sigma^0_1$ least number principle
  ([`RCA₀.least_number`](lean:ReverseMath.RCA₀.least_number)) and returns its $\Sigma^0_0$ graph
  `G`, `μ s i ≤ s` (`hμle`), the defining property (`hμspec`), monotonicity (`hmono`) and the
  bound by witnesses (`hwit`).
- `hapos`: `0 < a`, since `hne 0` gives some `i < a`.
- `exists_leader` is step 2. A leader exists at every stage by the helper `exists_max_index`.
  The coloring `c` is a function of the model by
  [`RCA₀.definableFn_of_least`](lean:ReverseMath.RCA₀.definableFn_of_least) and
  [`RCA₀.fun_mem`](lean:ReverseMath.RCA₀.fun_mem); `hlead` says that `c s` is a leader.
- `h a c hcmem hclt` applies $\mathsf{RT}^1_a$: an infinite set `H` of color `i0`. Then
  `i0 < a`, and `htot` gives a witness `m0`.
- `hbd` is step 3, the chain of inequalities `hmono`, `hlead`, `hwit`.
- `exists_late_large` is step 4. Applied to `hne (m0 + 1)`, it uses $\Sigma^0_1$ bounding
  ([`RCA₀.bounding`](lean:ReverseMath.RCA₀.bounding)) and returns `j < a` and a stage `s` with
  `m0 < μ s j`, which contradicts `hbd s j hj`.

The last step turns $\mathsf{B}\Pi^0_1$ into $\mathsf{B}\Sigma^0_2$ with
`bSigma0_succ_iff_bPi0`:

```lean decl=ReverseMath.RT1.bSigma0_two
```

## As entailments

The two directions are also stated with `⊨ₛ` ([`Entails`](lean:ReverseMath.Entails)), "every model
of the left side has the property on the right":

```lean decl=ReverseMath.bSigma0_two_entails_rt1 statement
```

```lean decl=ReverseMath.rt1_all_entails_bSigma0_two statement
```

The statement `RT1 𝔐 k` can only be written once Lean knows that the first-order part of `𝔐`
satisfies `𝗜𝚺₁`, and that knowledge comes from a proof of `RCA₀ 𝔐`. So the property
`∃ _ : RCA₀ 𝔐, ∀ k, RT1 𝔐 k` carries that proof with it, and `∀ k, RT1 𝔐 k` is stated using it.

## Hirst's theorem among the Ramsey results of the library

| result                                                                                        | over             | Lean                                                                                                                |
| --------------------------------------------------------------------------------------------- | ---------------- | ------------------------------------------------------------------------------------------------------------------- |
| $\mathsf{RT}^1_k$ for each standard $k$                                                       | $\mathsf{RCA}_0$ | [`RCA₀.rt1_nat`](lean:ReverseMath.RCA₀.rt1_nat)                                                                     |
| $\mathsf{RT}^1_{<\infty} \leftrightarrow \mathsf{B}\Sigma^0_2$                                | $\mathsf{RCA}_0$ | [`RCA₀.rt1_all_iff_bSigma0_two`](lean:ReverseMath.RCA₀.rt1_all_iff_bSigma0_two)                                     |
| $\mathsf{RT}^2_k \to \mathsf{RT}^1_k$, $\mathsf{RT}^3_k \to \mathsf{RT}^2_k$                  | $\mathsf{RCA}_0$ | [`RT2.rt1`](lean:ReverseMath.RT2.rt1), [`RT3.rt2`](lean:ReverseMath.RT3.rt2)                                        |
| $\mathsf{SRT}^2_2 \to \mathsf{B}\Sigma^0_2$, hence $\mathsf{RT}^2_2 \to \mathsf{B}\Sigma^0_2$ | $\mathsf{RCA}_0$ | [`SRT2.bSigma0_two`](lean:ReverseMath.SRT2.bSigma0_two), [`RT2.bSigma0_two`](lean:ReverseMath.RT2.bSigma0_two)      |
| $\mathsf{RT}^2_k$ for every $k$ of the model                                                  | $\mathsf{ACA}_0$ | [`ACA₀.rt2`](lean:ReverseMath.ACA₀.rt2)                                                                             |
| $\mathsf{RT}^n_k$ for each standard $n$ and every $k$ of the model                            | $\mathsf{ACA}_0$ | [`ACA₀.rt`](lean:ReverseMath.ACA₀.rt)                                                                               |
| $\mathsf{RT}^n_2 \leftrightarrow \mathsf{ACA}$ for each standard $n \ge 3$                    | $\mathsf{RCA}_0$ | [`RCA₀.rt_iff_aca`](lean:ReverseMath.RCA₀.rt_iff_aca)                                                               |
| $\mathsf{RT}^n_k$ for all $n$ and $k$ of the model $\leftrightarrow \mathsf{ACA}_0'$          | $\mathsf{RCA}_0$ | [`RCA₀.rtAll_iff_aca₀Prime`](lean:ReverseMath.RCA₀.rtAll_iff_aca₀Prime)                                             |
| $\mathsf{RT}^2_2 \to \mathsf{CAC} \to \mathsf{ADS} \to \mathsf{COH}$                          | $\mathsf{RCA}_0$ | [`RT2.cac`](lean:ReverseMath.RT2.cac), [`CAC.ads`](lean:ReverseMath.CAC.ads), [`ADS.coh`](lean:ReverseMath.ADS.coh) |
| $\mathsf{RT}^2_2 \leftrightarrow \mathsf{SRT}^2_2 + \mathsf{COH}$                             | $\mathsf{RCA}_0$ | [`RCA₀.rt2_iff_srt2_and_coh`](lean:ReverseMath.RCA₀.rt2_iff_srt2_and_coh)                                           |
| $\mathsf{ADS} \leftrightarrow \mathsf{SADS} + \mathsf{CADS}$                                  | $\mathsf{RCA}_0$ | [`RCA₀.ads_iff_sads_and_cads`](lean:ReverseMath.RCA₀.ads_iff_sads_and_cads)                                         |
| $\mathsf{CAC} \leftrightarrow \mathsf{SCAC} + \mathsf{ADS}$                                   | $\mathsf{RCA}_0$ | [`RCA₀.cac_iff_scac_and_ads`](lean:ReverseMath.RCA₀.cac_iff_scac_and_ads)                                           |

The system $\mathsf{ACA}_0'$ is $\mathsf{ACA}_0$ plus the statement that for every set $X$ and every
number $n$ of the model, the first $n$ Turing jumps of $X$ exist together, as the columns of one set
([The subsystems](/guide/systems/) explains the jump). As in Hirst's theorem, the strength comes from
nonstandard numbers. $\mathsf{ACA}_0$ proves $\mathsf{RT}^n_k$ for each standard $n$, but not the
single statement for all $n$ of the model
([`Zoo.not_aca₀_entails_rtAll`](lean:ReverseMath.Zoo.not_aca₀_entails_rtAll)), and no ω-model shows
the difference.

In the rows about pairs, $\mathsf{CAC}$ is the chain–antichain principle and $\mathsf{ADS}$ the
ascending–descending sequence principle ([`Principles.ADS`](lean:ReverseMath.Principles.ADS));
$\mathsf{COH}$ says that for every sequence of sets there is an infinite set $C$ such that, for
each set $R$ of the sequence, all but finitely many elements of $C$ lie in $R$, or all but
finitely many lie outside $R$; and $\mathsf{SRT}^2_2$ is $\mathsf{RT}^2_2$ for stable colorings,
those in which, for each $i$, the pairs $\{i, j\}$ have the same color for all large $j$
([`Principles.Ramsey`](lean:ReverseMath.Principles.Ramsey)).

$\mathsf{ADS}$ and $\mathsf{CAC}$ split in the same way as $\mathsf{RT}^2_2$. An infinite linear
ordering is stable if each element is below all but finitely many others, or above all but finitely
many others, as in $0 < 2 < 4 < \cdots < 5 < 3 < 1$. $\mathsf{SADS}$ is $\mathsf{ADS}$ for stable
linear orderings, and $\mathsf{CADS}$ says that every infinite linear ordering is stable on some
infinite set of its elements. $\mathsf{SCAC}$ is $\mathsf{CAC}$ for stable partial orderings, which
[`Principles.StableOrdering`](lean:ReverseMath.Principles.StableOrdering) defines. The corresponding
statement for partial orderings in place of $\mathsf{CADS}$ is equivalent to $\mathsf{ADS}$
([`RCA₀.ads_iff_ccac`](lean:ReverseMath.RCA₀.ads_iff_ccac)).

The easy direction is used inside the proof of $\mathsf{ACA}_0 \vdash \mathsf{RT}^2_k$. There
$\mathsf{RT}^1_k$ is applied to a coloring with $k$ colors for a $k$ of the model, possibly
nonstandard, and [`BSigma0.rt1`](lean:ReverseMath.BSigma0.rt1) supplies it because
$\mathsf{ACA}_0$ proves $\mathsf{B}\Sigma^0_2$ ([`bSigma0_of_aca₀`](lean:ReverseMath.bSigma0_of_aca₀)).

## What to try next

- **Pairs.** For pairs, two colors are enough to obtain $\mathsf{B}\Sigma^0_2$. Given a coloring $c$ of
  the numbers with $k$ colors, color the pair $\{x, y\}$ by whether $c(x) = c(y)$. On an infinite
  homogeneous set for this coloring of pairs, the values of $c$ are all equal or pairwise different.
  Pairwise different is impossible, because there are only $k$ colors. So $\mathsf{RT}^2_2$ implies
  $\mathsf{RT}^1_{<\infty}$. Write out the proof, then compare it with
  [`SRT2.rt1`](lean:ReverseMath.SRT2.rt1), which shows that $\mathsf{RT}^2_2$ for stable colorings is
  enough.
- **Other equivalents of $\mathsf{B}\Sigma^0_2$.** If a real is any Cauchy sequence of rationals, without a
  known rate of convergence, then the intermediate value theorem is equivalent to
  $\mathsf{B}\Sigma^0_2$ over $\mathsf{RCA}_0$
  ([`RCA₀.slowIntermediateValue_iff_bSigma0_two`](lean:ReverseMath.RCA₀.slowIntermediateValue_iff_bSigma0_two)).
  With the rate $2^{-k}$, $\mathsf{RCA}_0$ proves it
  ([`RCA₀.intermediateValue`](lean:ReverseMath.RCA₀.intermediateValue)).
- **A fixed number of colors.** The hard direction uses $\mathsf{RT}^1_a$ only for the length $a$
  of the interval. State bounding for $\Pi^0_1$ relations on $[0, a)$ for a fixed $a$ and derive it
  from `RT1 𝔐 a` alone, by the proof of `RT1.bPi0_one`.
- **The separation.** $\mathsf{RCA}_0$ does not prove $\mathsf{RT}^1_{<\infty}$, because it does
  not prove $\mathsf{B}\Sigma^0_2$. A countermodel is [`Model.ofFirstOrder M`](lean:ReverseMath.Model.ofFirstOrder)
  for a model `M` of $\mathsf{I}\Sigma_1$ in which $\mathsf{B}\Sigma_2$ fails: it satisfies
  $\mathsf{RCA}_0$ ([`Model.ofFirstOrder_rca₀`](lean:ReverseMath.Model.ofFirstOrder_rca₀)), and a
  failure of bounding in `M` is one in the model
  ([`Model.Definable.of_firstOrder`](lean:ReverseMath.Model.Definable.of_firstOrder)). The missing
  piece is the construction of `M`, which is not formalized.
