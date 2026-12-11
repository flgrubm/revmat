---
title: König's lemma is arithmetical comprehension
summary: Over $\mathsf{RCA}_0$, König's lemma for finitely branching trees is equivalent to arithmetical comprehension; both directions, on paper and in Lean.
order: 2
group: Equivalences
place:
  - system: ACA₀
    says: equivalent to König's lemma
    equivalent: true
---

König's lemma says that every infinite, finitely branching tree has a path. Over
$\mathsf{RCA}_0$ it is equivalent to arithmetical comprehension ([Simpson2009], Theorem III.7.2):
a theorem of ordinary mathematics turns out to be exactly as strong as one of the comprehension
axioms. The library proves both directions:

```lean decl=ReverseMath.RCA₀.kl_iff_aca
```

- **$\mathsf{ACA}_0$ proves König's lemma** (`ACA₀.kl`): the nodes with extensions of every
  length form a set by arithmetical comprehension, and the leftmost path through them is built
  by primitive recursion.
- **König's lemma implies arithmetical comprehension** (`RCA₀.rangeInj_of_kl`): for a one-to-one
  function $f$, König's lemma gives a path through a tree whose nodes record preimages under
  $f$, and the path computes the range of $f$. By Lemma III.1.3 of [Simpson2009], the existence
  of the ranges of one-to-one functions gives arithmetical comprehension.

The statement is in [`Principles.KL`](lean:ReverseMath.Principles.KL), trees and paths in
[`Principles.Trees`](lean:ReverseMath.Principles.Trees), ranges of injections in
[`Principles.ACA`](lean:ReverseMath.Principles.ACA).

```figure strata
```

## Reading the Lean statements

`[RCA₀ 𝔐]` says that `𝔐` is a model of $\mathsf{RCA}_0$. A proof "in $\mathsf{RCA}_0$" is a
proof about an arbitrary such model, whose numbers `𝔐.N` may be nonstandard. `𝔐.sets` are its
sets, and `𝔐.funs` its functions: the Lean functions `𝔐.N → 𝔐.N` whose graph is a set of the
model. `P ↔ Q` is "if and only if". A principle such as `KL 𝔐` or `ACA 𝔐` is a statement about
`𝔐`. Arithmetical comprehension is the comprehension scheme for arithmetical formulas (formulas
whose quantifiers range over numbers only) with parameters:

```lean decl=ReverseMath.ACA
```

## Trees and paths

**On paper.** A tree is a set $T \subseteq \mathbb{N}^{<\mathbb{N}}$ of finite sequences closed
under initial segments. The immediate successors, or _children_, of a node $\sigma$ are the
nodes $\sigma^\frown x$ that extend it by one entry $x$. The tree is _finitely branching_ if every
node has finitely many children, and _infinite_ if it is infinite as a set, which in second-order
arithmetic means unbounded. A _path_ is a function $f$ such that
$\langle f(0), \dots, f(n-1)\rangle \in T$ for every $n$.

**In Lean.** A finite sequence is represented by the number that codes it, in Foundation's coding:
[`Seq s`](lean:FFL.FirstOrder.Arithmetic.Seq) says that `s` codes a sequence,
[`lh s`](lean:FFL.FirstOrder.Arithmetic.lh) is its length,
[`znth s i`](lean:FFL.FirstOrder.Arithmetic.znth) its `i`-th entry,
[`s ⁀' x`](lean:FFL.FirstOrder.Arithmetic.seqCons) appends `x`, `∅` is the empty sequence, and
for sequences `t ⊆ s` says that `t` is an initial segment of `s`. The definitions are stated for
any model `V` of $\mathsf{I}\Sigma_1$, the first-order theory that provides this coding; for a
model `𝔐` of $\mathsf{RCA}_0$ they are used with `V = 𝔐.N`.

```lean decl=ReverseMath.IsTree
```

```lean decl=ReverseMath.IsFinitelyBranching
```

```lean decl=ReverseMath.IsInfinite
```

```lean decl=ReverseMath.IsFunPath
```

Read as paper definitions:

- `IsTree T`: every element of `T` codes a sequence, and every initial segment of an element is
  in `T`.
- `IsFinitelyBranching T`: every node `s` has a number `b` that bounds the last entries of its
  children: every child `s ⁀' x` in `T` has `x < b`.
- `IsInfinite T`: above every number `n` there is a node of `T`; this is unboundedness.
- `IsFunPath T f`: for every `n` the tree has a node of length `n` whose entries are
  `f 0, …, f (n - 1)`.

König's lemma quantifies over the trees of the model and asks for a path among its functions:

```lean decl=ReverseMath.KL
```

The hypothesis `[𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]` says that the first-order part of `𝔐` satisfies
$\mathsf{I}\Sigma_1$, so that `Seq`, `lh` and `znth` make sense; every model of `RCA₀` provides
it (`RCA₀.models_ISigma1`).

## $\mathsf{ACA}_0$ proves König's lemma

**On paper.** Let $T$ be an infinite, finitely branching tree. Call a node _extendible_ if it has
extensions in $T$ of every length. The proof walks down the extendible nodes, always taking the
least extendible child.

1. The extendible nodes form a set $E$, by arithmetical comprehension: "$\sigma$ is extendible"
   is $\forall m\, \exists \tau \in T\, (\sigma \subseteq \tau \wedge m \le \mathrm{lh}(\tau))$, a
   $\Pi^0_2$ formula.
2. The root is extendible: $T$ has nodes of every length.
3. Every extendible node $\sigma$ has an extendible child. Otherwise each of its finitely many
   children $\sigma^\frown x$, $x < c$, has a bound $m_x$ on the lengths of its extensions. By
   arithmetical bounding a common bound $M$ exists. An extension of $\sigma$ of length
   $M + \mathrm{lh}(\sigma) + 1$ passes through a child and is longer than $M$, a contradiction.
4. Define $f(n)$ as the least $x$ with
   $\langle f(0), \dots, f(n-1)\rangle^\frown x \in E$, by primitive recursion. Then $f$ is a
   path through $E$, hence through $T$.

**In Lean.**

```lean decl=ReverseMath.ACA₀.kl
```

| step                                            | in Lean                                                                                                                       |
| ----------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------- |
| let $T$ be an infinite, finitely branching tree | `intro T hTs hT hfb hinf`: `T` with `hTs : T ∈ 𝔐.sets`, `hT : IsTree T`, `hfb : IsFinitelyBranching T`, `hinf : IsInfinite T` |
| 1. the set $E$                                  | `ACA₀.setOf_mem (P := fun s ↦ Seq s ∧ ∀ m, ∃ t ∈ T, s ⊆ t ∧ m ≤ lh t)`, the definition of `Extendible` written out            |
| 2. the root is in $E$                           | `hT.extendible_empty hTs hfb hinf`                                                                                            |
| 3. children in $E$                              | `hT.exists_extendible_seqCons hTs hfb hs`                                                                                     |
| 4. the path through $E$                         | `RCA₀.exists_isFunPath`                                                                                                       |
| a path through $E$ is a path through $T$        | `hpath.mono fun _ hs ↦ hs.mem hT`, since extendible nodes lie in $T$                                                          |

`ACA₀.setOf_mem` is comprehension for arithmetical predicates, with the side condition proved
by `rm_definability`: the tactic reads the $\Pi^0_2$ formula and finds it arithmetical, using
`hTs` for the atomic formula `t ∈ T`. The predicate is the definition of `Extendible`:

```lean decl=ReverseMath.Extendible
```

**Step 4 holds in $\mathsf{RCA}_0$.** Once $E$ is a set that contains the root and gives every
node a child, the path needs only $\mathsf{RCA}_0$:

```lean decl=ReverseMath.RCA₀.exists_isFunPath
```

The proof follows step 4:

- For `s ∈ E`, the least `x` with `s ⁀' x ∈ E` exists by `RCA₀.least_number`. `choose` turns
  these least children into a Lean function `μ`.
- `RCA₀.definableFn_of_least` shows that the graph of `μ` is $\Sigma^0_1$, because "`x` is the
  least child of `s`" is.
- `RCA₀.exists_primrecPath` defines by primitive recursion the node `p n` of length `n`, the
  first `n` steps of the walk, and induction shows that `p n ∈ E`.
- The path is `fun i ↦ μ (p i)`, a function of the model by `RCA₀.fun_mem`.

**Steps 2 and 3 use arithmetical induction and bounding.** Arithmetical bounding says: if every
$x < a$ has some $y$ with $R(x, y)$, for an arithmetical $R$, then a single $b$ works for all of
them, in that every $x < a$ has such a $y$ below $b$. Step 2 is this lemma:

```lean decl=ReverseMath.IsTree.exists_le_lh statement
```

"Infinite" means unbounded, and turning that into "nodes of every length" takes an induction.
Suppose all nodes were shorter than `n`. Induction on `l` shows that the nodes shorter than `l`
are bounded, for every `l`: the induction formula
$\exists b\, \forall t \in T\, (\mathrm{lh}(t) < l \rightarrow t < b)$ is $\Sigma^0_2$. In the
induction step, the nodes of length `l` are children of nodes shorter than `l`, which all lie
below `b`; arithmetical bounding gives a common bound on the children of these boundedly many
nodes. For `l = n` this bounds every node of `T`, against `IsInfinite T`. The proof uses
`ACA₀.induction` and `ACA₀.bounding`, the $\mathsf{RCA}_0$ toolkit for arithmetical predicates:
in $\mathsf{ACA}_0$ every arithmetical predicate is $\Delta^0_1$ with parameters
(`ACA₀.deltaDefinable`).

Step 3 is this lemma:

```lean decl=ReverseMath.IsTree.exists_extendible_seqCons statement
```

It is proved by contradiction, as on paper, with `ACA₀.bounding` for the $\Pi^0_1$ relation
"every extension of `s ⁀' x` is shorter than `m`".

So arithmetical comprehension enters the proof in three places: the set of extendible nodes,
the induction of `IsTree.exists_le_lh`, and arithmetical bounding in both lemmas. Everything else
is $\mathsf{RCA}_0$.

## König's lemma implies arithmetical comprehension

**On paper.** By [Simpson2009], Lemma III.1.3, arithmetical comprehension is equivalent over
$\mathsf{RCA}_0$ to the statement that the range of every one-to-one function exists. So let $f$
be one-to-one. The tree $T_f$ is built so that a path through it answers, for every $i$, whether
$i$ is in the range of $f$. A node $\sigma$ records, for each $i < \mathrm{lh}(\sigma)$, a
preimage $j$ of $i$ as $\sigma(i) = j + 1$, or $\sigma(i) = 0$ if no $j < \mathrm{lh}(\sigma)$
is one:

$$\sigma \in T_f \iff \forall i < \mathrm{lh}(\sigma)\,\big[(\sigma(i) = 0 \wedge \forall j < \mathrm{lh}(\sigma)\, f(j) \ne i) \vee \exists j < \sigma(i)\,(\sigma(i) = j + 1 \wedge f(j) = i)\big].$$

An example shows how the tree works. Let $f(0) = 2$, $f(1) = 0$, $f(2) = 5$ and $f(7) = 1$, and
let the other values of $f$ be larger than $5$. The nodes of length $3$ are
$\langle 2, 0, 1\rangle$ and $\langle 2, 8, 1\rangle$:

- entry $0$ must be $2$, because the preimage $1$ of $0$ is below the length $3$;
- entry $1$ may be $0$, because the preimage $7$ of $1$ is not below $3$, or $8$;
- entry $2$ must be $1$, for the preimage $0$ of $2$.

The node $\langle 2, 0, 1\rangle$ guesses wrongly that $1$ is not in the range, and it has no
extension of length $8$: there the preimage $7$ is below the length, so entry $1$ must be $8$.
A single node can guess wrongly; a path, which has nodes of every length, cannot.

The proof has five steps.

1. $T_f$ exists by $\Delta^0_1$ comprehension: all quantifiers are bounded.
2. $T_f$ is a tree: an initial segment satisfies the condition for fewer $i$, with fewer $j$ to
   rule out.
3. $T_f$ is finitely branching: a child $\sigma^\frown x$ has $x = 0$ or $x = j + 1$ with
   $f(j) = \mathrm{lh}(\sigma)$, and since $f$ is one-to-one there is at most one such $j$. So
   every node has at most two children.
4. $T_f$ is infinite: for every $l$, the sequence of length $l$ whose entry $i$ is $j + 1$ if
   $f(j) = i$ for some $j < l$, and $0$ otherwise, is a node.
5. Let $g$ be a path. Then $i$ is in the range of $f$ iff $g(i) \ne 0$. If $f(j) = i$, the node
   of $g$ of length $i + j + 1$ cannot have entry $0$ at $i$, because $j$ is below its length.
   If $g(i) = j + 1$, then $f(j) = i$. So the range of $f$ is $\{i \mid g(i) \ne 0\}$, a set by
   $\Delta^0_1$ comprehension.

**In Lean.** The principle "the range of every one-to-one function exists":

```lean decl=ReverseMath.RangeInj
```

The reversal follows steps 1 to 5:

```lean decl=ReverseMath.RCA₀.rangeInj_of_kl
```

- `h _ (rangeTree_mem hf) …` applies König's lemma to $T_f$, with the four lemmas for steps 1
  to 4. It returns the path `g`, with `hg : g ∈ 𝔐.funs` and
  `hpath : IsFunPath (rangeTree f) g`.
- `hrange` is step 5. Its two directions use the nodes `hpath (f j + j + 1)` and
  `hpath (i + 1)` of the path.
- The final `RCA₀.setOf_mem` is $\Delta^0_1$ comprehension for `g i ≠ 0`, with the side
  condition proved by `rm_definability` from `hg`.

The tree and the lemmas about it are private to the module, so they cannot be quoted here; the
source of [`Principles.KL`](lean:ReverseMath.Principles.KL) shows them.

| step                  | private declaration                            | proof                                                                                                                                                                                                                                                                                                                                     |
| --------------------- | ---------------------------------------------- | ----------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------------- |
| the tree $T_f$        | `rangeTree f`                                  | the formula above, with `Seq σ` added                                                                                                                                                                                                                                                                                                     |
| 1. $T_f$ is a set     | `rangeTree_mem`                                | one line, `RCA₀.setOf_mem`: Lean unfolds `rangeTree f` to the set of `σ` satisfying the formula, and `rm_definability` reads its bounded quantifiers and treats `f j` as a term, using `hf : f ∈ 𝔐.funs`                                                                                                                                  |
| 2. a tree             | `isTree_rangeTree`                             | for any model of $\mathsf{I}\Sigma_1$: a first-order fact                                                                                                                                                                                                                                                                                 |
| 3. finitely branching | `isFinitelyBranching_rangeTree`                | for any model of $\mathsf{I}\Sigma_1$; bound $j + 2$ if $f(j) = \mathrm{lh}(s)$, bound $1$ if no such $j$ exists                                                                                                                                                                                                                          |
| 4. infinite           | `exists_mem_rangeTree`, `isInfinite_rangeTree` | the entries `w i` use Lean's `Function.invFun` (a preimage picked by choice); their graph is a $\Sigma^0_1$ relation, so `RCA₀.exists_seq` collects them into a node of length `l`; a node of length $2n + 1$ is above $n$, as the code of a sequence is at least half its length ([`lh_bound`](lean:FFL.FirstOrder.Arithmetic.lh_bound)) |

Step 4 repeats a pattern of the library. The Lean function `w` is defined with choice, which the
model knows nothing about; it enters the model once its graph is shown to agree with a definable
relation.

**From ranges to arithmetical comprehension.** The library's `RCA₀.aca_iff_rangeInj`
([Simpson2009], Lemma III.1.3) closes the chain:

```lean decl=ReverseMath.RCA₀.aca_iff_rangeInj
```

The forward direction is one line: the range $\{x \mid \exists m\, f(m) = x\}$ is $\Sigma^0_1$.
The reverse direction passes through $\Sigma^0_1$ comprehension:

- **Ranges give $\Sigma^0_1$ comprehension.** Write a $\Sigma^0_1$ formula as
  $\exists m\, \theta(n, m)$ with $\theta$ bounded (`RCA₀.sigma01_normalForm₁`). The function
  that sends a pair $p = \langle n, m\rangle$ to $2n + 1$ if $m$ is the least witness for $n$,
  and to $2p$ otherwise, is one-to-one, and $\exists m\, \theta(n, m)$ holds iff $2n + 1$ is in
  its range. `Tutorial.sigma01CA_of_rangeInj` in
  [`Examples.Tutorial`](lean:ReverseMath.Examples.Tutorial) sets this proof beside its paper
  version, step by step.
- **$\Sigma^0_1$ comprehension gives arithmetical comprehension** (`RCA₀.aca_iff_sigma01CA`).
  By induction on the formula, every arithmetical formula is $\Delta^0_1$: a quantifier over a
  $\Delta^0_1$ formula gives a $\Sigma^0_1$ or $\Pi^0_1$ formula, and with $\Sigma^0_1$
  comprehension such a formula is equivalent to membership in a set, hence $\Delta^0_1$.

## The equivalence

The two directions combine into `RCA₀.kl_iff_aca`, quoted at the top. Its reverse direction is
`ACA₀.kl` once `𝔐` is known to be a model of $\mathsf{ACA}_0$: `have : ACA₀ 𝔐 := …` records this
fact for Lean, which then finds it by itself wherever `ACA₀.kl` needs it. As a statement about
systems, $\mathsf{ACA}_0$ is $\mathsf{RCA}_0$ plus König's lemma:

```lean decl=ReverseMath.Tutorial.aca₀_iff_kl
```

## What to try next

- **Two children suffice.** The tree $T_f$ has at most two children per node. State König's
  lemma for such trees and show, following `RCA₀.rangeInj_of_kl`, that it is still equivalent
  to `ACA`.
- **Weak König's lemma.** For binary trees the leftmost path is arithmetical too, so
  $\mathsf{ACA}_0$ proves weak König's lemma (`ACA₀.wkl`, in
  [`Principles.WKL`](lean:ReverseMath.Principles.WKL)), but $\mathsf{WKL}_0$ does not prove
  `ACA` (`not_wkl₀_entails_aca`). Bounded König's lemma asks for a path only through trees with
  a function `g` of the model such that every node has $\sigma(i) \le g(i)$; it is equivalent to
  weak König's lemma (`RCA₀.boundedKL_iff_wkl`, in
  [`Principles.BoundedKL`](lean:ReverseMath.Principles.BoundedKL)). A finitely branching tree has
  a bound at every node, but in general no such `g`: otherwise König's lemma would follow from
  weak König's lemma, against `not_wkl₀_entails_aca` and `RCA₀.kl_iff_aca`.
- **Other reversals through ranges.** The monotone convergence theorem (`RCA₀.mct_iff_aca`, with
  the series of [`Principles.RangeSeries`](lean:ReverseMath.Principles.RangeSeries)) and Ramsey's
  theorem for triples (`RCA₀.rt3_iff_aca`) reach `ACA` through `RangeInj` in the same way. So do the
  theorems of countable algebra; [Bases of vector spaces](/examples/vector-spaces/) goes through one.
- **A separation.** $\mathsf{RCA}_0$ does not prove `ACA` (`not_rca₀_entails_aca`, with the
  computable sets as countermodel), so it does not prove König's lemma either. The tutorial's
  `Tutorial.not_rca₀_entails_of_implies_aca` turns any principle that implies `ACA` over
  $\mathsf{RCA}_0$ into such a separation.
- **First steps.** [Working in RCA₀](/examples/first-steps/) introduces the toolkit used here:
  comprehension, the least number principle and primitive recursion.
