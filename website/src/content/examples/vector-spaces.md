---
title: Bases of vector spaces are arithmetical comprehension
summary: Over $\mathsf{RCA}_0$, the theorem that every countable vector space has a basis is equivalent to arithmetical comprehension; how a vector space is coded in a model, and a space whose bases compute the range of an injection.
order: 4
group: Equivalences
place:
  - system: ACA₀
    says: equivalent to the existence of bases
    equivalent: true
---

Every vector space has a basis. For a countable space the textbook proof needs no axiom of choice:
go through the vectors one after another, and keep a vector if it is not a linear combination of
earlier ones. But the proof asks infinitely many questions of the form "is this vector a linear
combination of earlier ones?", and no algorithm answers them for all spaces. Reverse mathematics
measures this: over $\mathsf{RCA}_0$, whose axioms roughly say that the computable sets exist, the
theorem is equivalent to arithmetical comprehension ([Simpson2009], Theorem III.4.3).

```lean decl=ReverseMath.RCA₀.vectorSpaceBasis_iff_aca statement
```

Here `𝔐` is an arbitrary model of $\mathsf{RCA}_0$, with numbers `𝔐.N` and sets `𝔐.sets`, and
`ACA 𝔐` says that every set of numbers that an arithmetical formula defines (a formula with
quantifiers over numbers only) is a set of `𝔐`. The equivalence already holds for vector spaces over
the rational numbers (`RCA₀.ratVectorSpaceBasis_iff_aca`). The proof is in
[`Principles.Basis`](lean:ReverseMath.Principles.Basis):

- **$\mathsf{ACA}_0$ proves the theorem** (`ACA₀.vectorSpaceBasis`): the textbook basis is
  arithmetically definable.
- **The theorem implies arithmetical comprehension** (`RCA₀.rangeInj_of_ratVectorSpaceBasis`): for a
  one-to-one function $f$ there is a vector space such that every basis of it computes the range
  of $f$. The existence of these ranges gives arithmetical comprehension ([Simpson2009], Lemma
  III.1.3).

## A vector space in a model

**On paper.** A model has only numbers and sets of numbers, so the vectors of a countable vector
space must be numbers. Take a small example, which the rest of the page uses: the space $V$ over
$\mathbb{Q}$ with generators $x_0, x_1, x_2, x_3$ and one relation

$$x_2 + 7 x_3 = 0.$$

A finite sequence of rationals names a vector of $V$: the sequence $\langle 0, 0, 2, 1\rangle$ names
$2x_2 + x_3$. Finite sequences are coded by numbers, so these names are numbers. But one vector has
many names: $\langle 0, 0, 1\rangle$ and $\langle 0, 0, 0, -7\rangle$ name the same vector, because
$x_2 = -7x_3$. To get one number for each vector, take the least of its names and call it the _code_
of the vector.

The codes must form a set of the model. In $\mathsf{RCA}_0$ this requires that one can decide
whether two sequences name the same vector, or, after subtracting them, whether a sequence names
$0$. In $V$ this is easy: $\langle a_0, a_1, p, q\rangle$ names $0$ exactly when $a_0 = a_1 = 0$ and
$q = 7p$.

**In Lean.** A coded vector space is a set of numbers, the `carrier`, with functions of the model for
the operations:

```lean decl=ReverseMath.VectorSpaceCode
```

It extends [`AbGroupCode`](lean:ReverseMath.AbGroupCode), a coded abelian group, which provides the
carrier, the addition and the vector $0$. The scalars come from a coded field `K`
([`FieldCode`](lean:ReverseMath.FieldCode)); the rational numbers of the model are `ratField 𝔐`. The
elements of the carrier form a Lean type `V.Elem`, on which Mathlib's theory of vector spaces applies
(`VectorSpaceCode.instModule`).

Building such a code by hand is laborious. The library defines the space as an ordinary Lean
quotient and obtains the code from a [`Presentation`](lean:ReverseMath.Presentation): a naming of the
elements by numbers for which equality is decidable in the model.

```lean decl=ReverseMath.Presentation
```

The field `eq_mem` is the condition found above: the pairs of numbers that name the same element form
a set of the model. [`Algebra.FiniteSupport`](lean:ReverseMath.Algebra.FiniteSupport) provides the
names by finite sequences.

**Bases.** A basis is a set of vectors such that every vector is a linear combination of its elements
in exactly one way. Since vectors are numbers, a linear combination is given by a function `c` from
numbers to scalars, the _coefficients_, where `c e` is the coefficient of the vector `e` and only
finitely many are not $0$:

```lean decl=ReverseMath.VectorSpaceCode.IsBasis
```

`IsCoeff E n c` says that `c` is a function of the model that is $0$ except at elements of `E` below
`n`, and `V.lin c n` is the linear combination $\sum_{e < n} c(e)\, e$. "Finite" means bounded by a
number `n` of the model. The theorem asks for a basis among the sets of the model:

```lean decl=ReverseMath.VectorSpaceBasis
```

## $\mathsf{ACA}_0$ proves that bases exist

**On paper.** Let $E$ be the set of the vectors that are not linear combinations of vectors with
smaller codes. Suppose that in the example the codes list the vectors in the order

$$0,\; x_0,\; 2x_0,\; x_1,\; x_3,\; x_2,\; \dots$$

The vector $0$ is the empty combination, so it is not in $E$. The vector $x_0$ is in $E$, and $2x_0$
is not. Then $x_1$ and $x_3$ are in $E$, and $x_2 = -7x_3$ is not. Every later vector is a
combination of these, so $E = \{x_0, x_1, x_3\}$. In general:

1. **$E$ is a set.** "$v$ is a linear combination of vectors with smaller codes" says that there is a
   finite sequence of coefficients, which is a number. So the definition of $E$ is arithmetical, and
   $E$ exists by arithmetical comprehension.
2. **$E$ spans the space,** by induction on the codes. A vector outside $E$ is a combination of
   vectors with smaller codes, and these are combinations of elements of $E$.
3. **$E$ is linearly independent.** In a nontrivial combination of elements of $E$ with value $0$,
   take the vector with the greatest code among those with a nonzero coefficient. It is a combination
   of the others, which have smaller codes, so it is not in $E$.

Arithmetical comprehension is used in step 1. The search for coefficients finds them if they exist,
but if there are none it never ends, so it does not decide whether $v \in E$.

**In Lean.**

```lean decl=ReverseMath.ACA₀.vectorSpaceBasis
```

The three steps are lemmas private to the module, so they cannot be quoted here:

| step            | private declaration                        | proof                                                                         |
| --------------- | ------------------------------------------ | ----------------------------------------------------------------------------- |
| the set $E$     | `greedyBasis V`                            | the vectors `v` without a sequence `s` of length `v` whose combination is `v` |
| 1. $E$ is a set | `greedyBasis_mem`                          | `ACA₀.setOf_mem`, arithmetical comprehension                                  |
| 2. spanning     | `inSpan_greedyBasis`                       | `RCA₀.strong_induction` on the code of the vector                             |
| 3. independence | `eq_zero_of_lin_greedyBasis`               | `RCA₀.least_number` finds the greatest code with a nonzero coefficient        |
| $E$ is a basis  | `VectorSpaceCode.isBasis_of_span_of_indep` | public: a spanning, linearly independent set is a basis                       |

## The existence of bases implies arithmetical comprehension

### On paper

Let $f$ be a one-to-one function. The task is to show, in $\mathsf{RCA}_0$ and with the help of a
basis, that the range of $f$ is a set. $\mathsf{RCA}_0$ can list the range, $f(0), f(1), \dots$, but
it cannot decide in general whether a number $k$ ever appears. The plan is to build a vector space in
which the answer is a question of linear algebra.

**A first attempt fails.** Take generators $x_0, x_1, \dots$ and the relation $x_k = 0$ for every $k$
in the range. Then $x_k = 0$ exactly when $k$ is in the range. But to code this space,
$\mathsf{RCA}_0$ would have to decide which names name $0$, so it would have to know the range
already.

**The repair** is to put the place $m$ at which $k = f(m)$ appears into the relation. Let $V_f$ be the
vector space over $\mathbb{Q}$ with generators $x_0, x_1, \dots$ and the relations

$$x_{2k} + m\,x_{2k+1} = 0 \quad\text{whenever } k = f(m).$$

For example, let $f(0) = 2$, $f(1) = 0$, $f(2) = 5$ and $f(7) = 1$, and let the other values of $f$ be
larger than $5$. The relations for $k = 2, 0, 5, 1$ are

$$x_4 = 0, \qquad x_0 + x_1 = 0, \qquad x_{10} + 2x_{11} = 0, \qquad x_2 + 7x_3 = 0.$$

The last one is the relation of the small example above: the coefficient $7$ records that $f(7) = 1$.
There is no relation for $x_6$ and $x_7$, because $3$ is not in the range.

1. **$\mathsf{RCA}_0$ can code $V_f$.** It must decide whether $p\,x_{2k} + q\,x_{2k+1} = 0$. If
   $p = 0$, this holds only for $q = 0$. If $p \ne 0$, the only possible $m$ is $q/p$, so it is enough
   to check whether $q/p$ is a natural number $m$ with $f(m) = k$. In the example,
   $2x_2 + 14x_3 = 0$, because $14/2 = 7$ and $f(7) = 1$. But $2x_2 + 3x_3 \ne 0$, because $3/2$ is
   not a natural number. No search through the range is needed. A longer sequence names $0$ exactly
   when this test succeeds for each of its pairs of entries $2k$, $2k+1$.
2. **The range has become linear dependence.** The vectors $x_{2k}$ and $x_{2k+1}$ are linearly
   dependent exactly when $k$ is in the range of $f$.
3. **A basis recognizes independence.** Let $E$ be a basis of $V_f$. Let $c$ and $d$ be the
   coefficients of $x_{2k}$ and $x_{2k+1}$ over $E$. The two vectors are linearly independent exactly
   when some $2 \times 2$ determinant $c_i d_j - c_j d_i$ is not $0$.
4. **So the range is a set.** To decide whether $k$ is in the range, run two searches at once: one for
   an $m$ with $f(m) = k$, the other for coefficients of $x_{2k}$ and $x_{2k+1}$ over $E$ with a
   nonzero determinant. Exactly one of them succeeds. In the terms of the axioms, both "$k$ is in the
   range" and its negation are $\Sigma^0_1$, so the range exists by $\Delta^0_1$ comprehension.

In the example, take $k = 1$ and a basis that contains $x_3$. The coefficient of $x_3$ is $-7$ in
$x_2 = -7x_3$ and $1$ in $x_3$, and all other coefficients are $0$, so every determinant is $0$. The
second search never ends, and the first one finds $m = 7$. Now take $k = 3$ and a basis that contains
$u = x_6 + x_7$ and $w = x_6 - x_7$. Then $x_6 = \tfrac12 u + \tfrac12 w$ and
$x_7 = \tfrac12 u - \tfrac12 w$, and the determinant is
$\tfrac12 \cdot (-\tfrac12) - \tfrac12 \cdot \tfrac12 = -\tfrac12 \ne 0$. So $3$ is not in the range.

Without a basis, $\mathsf{RCA}_0$ can confirm that two vectors are dependent, by finding a relation
between them. The basis adds a way to confirm that they are independent.

### In Lean

The principle that the range of every one-to-one function exists, and its proof from bases:

```lean decl=ReverseMath.RangeInj
```

```lean decl=ReverseMath.RCA₀.rangeInj_of_ratVectorSpaceBasis
```

- `exists_vectorSpace hf hf'` is step 1. It returns the coded space `V`, its vectors `x n`, the fact
  `hx` that `n ↦ x n` is definable, and `hrel`: the combination `p • x (2 * k) + q • x (2 * k + 1)` is
  `0` iff `IsRel f k p q` holds, that is, iff `p` and `q` are both `0` or `q = m p` for an `m` with
  `f m = k`.
- `h V` applies the theorem on bases. It returns the basis `E`.
- `hiff` combines steps 2 and 3. `HasMinor V E v w` says that `v` and `w` have coefficients over `E`
  with a nonzero determinant, and `hasMinor_iff` that this means linear independence.
- `hdef`: `HasMinor` is $\Sigma^0_1$, proved by the tactic `rm_definability`.
- The last step is $\Delta^0_1$ comprehension, `RCA₀.setOf_mem`. Its first side condition is that the
  range is $\Sigma^0_1$. The second is that it is $\Pi^0_1$, as the negation of `HasMinor`.

The names without a link are private to the module. The proof in [Simpson2009] uses the same space
$V_f$ but computes the range from a basis in a different way; the
[module's description](lean:ReverseMath.Principles.Basis) compares the two.

## What to try next

- **No weaker system suffices.** $\mathsf{WKL}_0$ does not prove that countable vector spaces have
  bases (`Zoo.not_wkl₀_entails_vectorSpaceBasis`). In the ω-model of the computable sets
  ([`Model.REC`](lean:ReverseMath.Model.REC)) the equivalence says: there is a computable vector space
  over $\mathbb{Q}$ without a computable basis.
- **An exercise.** Show in $\mathsf{RCA}_0$ that a countable vector space spanned by finitely many
  given vectors has a basis. Take a shortest subsequence that still spans the space. It exists by the
  $\Sigma^0_1$ least number principle, once "spans the space" is shown to be $\Sigma^0_1$.
- **The same idea in other theorems.** The torsion elements of an abelian group are those with a
  nonzero multiple equal to $0$. That they form a set is also equivalent to arithmetical comprehension
  (`RCA₀.torsionSubgroup_iff_aca`). Its reversal uses the relations $(m+1)x_k = 0$ for $k = f(m)$, so
  again the place $m$ appears as a coefficient. Maximal ideals of countable commutative rings are a
  further example (`RCA₀.maximalIdeal_iff_aca`).
- **Another reversal through ranges.** [König's lemma](/examples/konig/) gives the range of $f$ as a
  path through a tree.
