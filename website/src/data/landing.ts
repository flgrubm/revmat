/**
 * The landing page's text, in the site's Markdown (website/CONTENT.md), so
 * that names are checked against the API docs and formulas set like every
 * page's. The facts are the README's ("What is proved", "What you can
 * trust", "Not yet") and the landing module's (ReverseMath.lean, "Headline
 * results"); the code under "A taste" is read from the README itself when
 * the site is built (src/pages/index.astro).
 */

export const SENTENCE =
  "A Lean 4 library for reverse mathematics, which asks which axioms a theorem needs: it proves theorems in subsystems of second-order arithmetic, proves many of them equivalent to the axioms their proofs need, and shows by countermodels that weaker subsystems do not prove them.";

export const WAYS = [
  {
    href: "/guide/",
    title: "Guide",
    text: "How the library is built: the subsystems as Lean definitions, how a Lean proof becomes a proof about formulas of second-order arithmetic, and what a reader has to check by hand.",
  },
  {
    href: "/examples/",
    title: "Examples",
    text: "Six results, each with its paper proof beside its Lean proof: working in $\\mathsf{RCA}_0$, König’s lemma, Heine–Borel, cone avoidance ($\\mathsf{WKL}_0 \\nvdash \\mathsf{ACA}_0$), nonstandard models ($\\mathsf{RCA}_0 \\nvdash \\mathrm{Con}(\\mathsf{I}\\Sigma_1)$) and Hirst’s theorem.",
  },
  {
    href: "/docs/ReverseMath.html",
    title: "API docs",
    text: "Every definition and theorem, with its source. The start page lists the headline results with their places in Simpson’s book; a tutorial introduces Lean to readers of the book.",
  },
] as const;

export const TASTE_AFTER = `The \`variable\` line fixes an arbitrary model \`𝔐\` of $\\mathsf{RCA}_0$: its numbers \`𝔐.N\`
may be nonstandard, and its sets \`𝔐.sets\` need not be all subsets of \`𝔐.N\`. \`X\` and \`Y\` are
arbitrary subsets of \`𝔐.N\`; a hypothesis \`hX : X ∈ 𝔐.sets\` says that \`X\` is a set of the
model. Each \`example\` names its hypotheses in parentheses, then states its conclusion after the
last colon and gives its proof after \`:=\`; most proofs here apply one theorem of the library.

A statement proved for every such model holds in every model of $\\mathsf{RCA}_0$. When the
statement is a sentence of $L_2$, the language of second-order arithmetic, Gödel's completeness
theorem (applied outside Lean; see [What to trust](#trust)) turns this into "$\\mathsf{RCA}_0$
proves it". \`T ⊨ₛ P\` says that every model of \`T\` satisfies \`P\`, so \`¬(T ⊨ₛ P)\` says that
some model of \`T\` fails \`P\`.

Lean compiles these lines in \`ReverseMathTest.lean\`. The worked examples explain them:
[Working in $\\mathsf{RCA}_0$](/examples/first-steps/) the first three,
[König's lemma](/examples/konig/) the reversal, and [cone avoidance](/examples/cone-avoidance/)
the last separation.`;

export const PROVED = `The results span Chapters II to X of [Simpson2009].

- **Mathematics in $\\mathsf{RCA}_0$.** Comprehension, induction, the least number principle,
  bounding and primitive recursion; the integers, rationals and reals as ordered rings and fields;
  complete separable metric spaces, continuous functions and the intermediate value theorem; the
  Baire category theorem, the uncountability of the reals, and the Tietze extension theorem;
  countable abelian groups, commutative rings, fields and vector spaces (Chapters II and III).
  $\\mathsf{RCA}_0$ is equivalent to $\\mathsf{RCA}_0^*$ ($\\mathsf{RCA}_0$ with $\\Sigma^0_1$
  induction weakened to $\\Sigma^0_0$ induction plus exponentiation) together with $\\Sigma^0_1$
  induction (Chapter X). $\\mathsf{RCA}_0^*$ proves that there are infinitely many primes. Over
  $\\mathsf{RCA}_0^*$, the statement that every infinite set is the range of a strictly increasing
  function is equivalent to $\\mathsf{RCA}_0$.
- **Reversals.** A reversal shows that a theorem is equivalent, over $\\mathsf{RCA}_0$, to the axiom
  used to prove it. Arithmetical comprehension is equivalent to $\\Sigma^0_1$ comprehension, to
  the existence of the range of every injection, to that of the Turing jump of every set (the
  halting problem relative to the set), and to König's lemma, monotone convergence, Cauchy
  completeness, least upper bounds of bounded sequences, Bolzano–Weierstrass, sequential
  compactness of compact metric spaces and Ramsey's theorem for $n$-element sets, for each
  standard $n \\ge 3$. Weak König's lemma is equivalent to $\\Sigma^0_1$ separation, to bounded
  König's lemma, to the Heine–Borel theorem, for $[0, 1]$ or for compact metric spaces, and to
  each of the statements that every continuous function $[0, 1] \\to \\mathbb{R}$ is uniformly
  continuous, is bounded, or has a maximum. In countable algebra, arithmetical comprehension is
  equivalent to the existence of bases of vector spaces, to that of maximal ideals in commutative
  rings with $0 \\ne 1$, and to that of torsion subgroups of abelian groups; weak König's lemma is
  equivalent to the existence of prime ideals in such rings, and to that of orderings of formally
  real fields, those in which $-1$ is not a sum of squares. $\\mathsf{RCA}_0$ proves that every
  countable abelian group has a *divisible closure*: a group that contains it, in which every
  element can be divided by every $n \\ge 1$, and that is not larger than necessary. That the
  divisible closure is unique is equivalent to arithmetical comprehension (Chapters III and IV).
- **Reversals to $\\mathsf{ATR}_0$.** Arithmetical transfinite recursion, the axiom of
  $\\mathsf{ATR}_0$, iterates arithmetical operations along countable well-orderings. Over
  $\\mathsf{RCA}_0$ it is equivalent to each of five statements (Chapter V). *Comparability of
  countable well-orderings*: of any two, one is isomorphic to an initial segment of the other. Two
  concern $\\Sigma^1_1$ formulas, which say that a set with an arithmetical property exists.
  *$\\Sigma^1_1$ separation*: if no number satisfies both of two $\\Sigma^1_1$ formulas, then some set
  contains all numbers that satisfy the first and none that satisfy the second. *$\\Sigma^1_1$
  bounding*: for every $\\Sigma^1_1$ class of countable well-orderings there is one well-ordering such
  that all of them are isomorphic to initial segments of it. The last two concern infinite games, in
  which two players choose numbers in turn. *$\\Sigma^0_1$ determinacy*: if the plays that the first
  player wins are given by a $\\Sigma^0_1$ formula, then one of the players has a winning strategy.
  *$\\Delta^0_1$ determinacy*: the same for $\\Delta^0_1$ conditions, where every play is decided
  after finitely many moves.
- **Reversals to the strongest systems.** $\\Pi^1_1$ comprehension is equivalent to the statement
  that every tree has a perfect kernel, a largest subtree that branches above each of its nodes
  (Chapter VI), and over $\\mathsf{ACA}_0$ to the statement that every set belongs to a coded
  *β-model*, a family of sets, coded by one set, in which the same $\\Sigma^1_1$ sentences with
  parameters in the family are true as in the whole model (Chapter VII). Full second-order
  arithmetic $\\mathsf{Z}_2$ is equivalent to the least upper bound principle: every nonempty class
  of reals that is bounded above and defined by a formula has a least upper bound.
- **Between the systems.** $\\Pi^1_1\\text{-}\\mathsf{CA}_0$ proves $\\mathsf{ATR}_0$, and
  $\\mathsf{ATR}_0$ proves $\\Sigma^1_1$ choice: if for every number $n$ there is a set $X$ with
  $\\theta(n, X)$, where $\\theta$ is a $\\Sigma^1_1$ formula, then one set has such sets $X$ for all
  $n$ as its columns (Chapter V). Two systems between $\\mathsf{ACA}_0$ and $\\mathsf{ATR}_0$
  iterate the Turing jump: $\\mathsf{ACA}_0'$ says that for every set and every number $n$ of the
  model, nonstandard ones included, the first $n$ jumps of the set exist together, and
  $\\mathsf{ACA}_0^+$ that all its jumps exist together.
  $\\mathsf{ATR}_0$ proves $\\mathsf{ACA}_0^+$, which proves $\\mathsf{ACA}_0'$.
  $\\Sigma^1_2\\text{-}\\mathsf{AC}_0$ proves $\\Pi^1_1\\text{-}\\mathsf{CA}_0$, and $\\Sigma^1_k$
  dependent choice proves $\\Sigma^1_k$ choice (Chapter VII). Over $\\mathsf{RCA}_0$, $\\Pi^1_k$
  and $\\Sigma^1_k$ comprehension are equivalent. In $\\mathsf{ACA}_0$, every $\\Sigma^1_1$
  formula says that a tree has a path, a tree has no path exactly when its Kleene–Brouwer ordering
  is a well-ordering, and no $\\Sigma^1_1$ formula defines the well-orderings (Chapter V).
- **Separations by countermodels.** That $T$ does not prove $P$, written $T \\nvdash P$, is shown by
  a model of $T$ in which $P$ fails. These countermodels are $\\omega$-models, whose numbers are the
  standard natural numbers: the computable sets for $\\mathsf{RCA}_0 \\nvdash \\mathsf{WKL}_0$, a
  model built by cone avoidance that omits the halting set for
  $\\mathsf{WKL}_0 \\nvdash \\mathsf{ACA}_0$, the arithmetical sets for
  $\\mathsf{ACA}_0' \\nvdash \\mathsf{ACA}_0^+$, $\\mathsf{ACA}_0 \\nvdash \\mathsf{ATR}_0$ and
  $\\mathsf{ACA}_0 \\nvdash \\Sigma^1_k\\text{-}\\mathsf{AC}_0$, a coded β-model for
  $\\mathsf{ATR}_0 \\nvdash \\Pi^1_1\\text{-}\\mathsf{CA}_0$, and the sets computable from some
  iterated hyperjump of $\\emptyset$ for $\\Pi^1_1\\text{-}\\mathsf{CA}_0 \\nvdash \\mathsf{Z}_2$
  and $\\Pi^1_1\\text{-}\\mathsf{CA}_0 \\nvdash \\Sigma^1_2\\text{-}\\mathsf{AC}_0$ (Chapter VII).
  The hyperjump of a set decides which trees computable in the set have an infinite path. In this
  model even $\\Delta^1_2$ comprehension fails. Also proved: the low basis theorem, an
  $\\omega$-model of $\\mathsf{WKL}_0$ whose sets are all low, and that a set is computable exactly
  when it lies in every $\\omega$-model of $\\mathsf{WKL}_0$ (Chapter VIII).
- **Nonstandard models.** $\\mathsf{RCA}_0 \\nvdash \\mathrm{Con}(\\mathsf{I}\\Sigma_1)$ and
  $\\mathsf{ACA}_0 \\nvdash \\mathrm{Con}(\\mathsf{PA})$ (Chapter IX). Here the countermodel cannot
  be an $\\omega$-model, because both consistency statements are true in every $\\omega$-model. The
  same holds for $\\mathsf{ACA}_0 \\nvdash \\mathsf{ACA}_0'$: in an $\\omega$-model every $n$ is
  standard, and $\\mathsf{ACA}_0$ proves for each standard $n$ that the first $n$ jumps exist, so
  the two systems have the same $\\omega$-models. So do $\\mathsf{RCA}_0^*$ and $\\mathsf{RCA}_0$,
  which differ only in induction, and induction holds for every formula in an $\\omega$-model. The
  countermodel for $\\mathsf{RCA}_0^* \\nvdash \\mathsf{RCA}_0$ is an exponential cut: a proper
  initial segment, closed under $2^x$, of a nonstandard model of $\\mathsf{RCA}_0$ (Chapter X).
- **Ramsey's theorem.** $\\mathsf{RT}^n_k$ says that every coloring of the $n$-element sets of
  numbers with $k$ colors has an infinite set on which the color is constant. $\\mathsf{RCA}_0$
  proves $\\mathsf{RT}^1_k$ for each standard $k$; over $\\mathsf{RCA}_0$, $\\mathsf{RT}^1_{<\\infty}$
  ($k$ colors for every number $k$ of the model, nonstandard ones included) is equivalent to
  $\\Sigma^0_2$ bounding, $\\mathsf{B}\\Sigma^0_2$ (Hirst's theorem); $\\mathsf{ACA}_0$ proves
  $\\mathsf{RT}^n_k$ for each standard $n$, and $\\mathsf{RT}^n_2$ is equivalent to arithmetical
  comprehension for each standard $n \\ge 3$. The single statement $\\mathsf{RT}^n_k$ for all $n$ and
  $k$ of the model, nonstandard ones included, is equivalent to $\\mathsf{ACA}_0'$, so
  $\\mathsf{ACA}_0$ does not prove it. For pairs, $\\mathsf{RT}^2_2$ implies the
  chain–antichain principle, which implies the ascending–descending sequence principle, which
  implies the cohesive set principle $\\mathsf{COH}$; and $\\mathsf{RT}^2_2$ is equivalent to
  $\\mathsf{COH}$ together with $\\mathsf{SRT}^2_2$, its restriction to stable colorings (those in
  which, for each $i$, the pairs $\\{i, j\\}$ have the same color for all large $j$).
  $\\mathsf{WKL}_0$ proves neither $\\mathsf{COH}$ nor $\\mathsf{RT}^2_2$.
- **Proof calculus.** $\\mathsf{RCA}_0$ and $\\mathsf{ACA}_0$ are also given as sets of
  sentences, with a proof calculus proved sound, so a countermodel shows that a sentence cannot
  be derived: $\\mathsf{RCA}_0$ does not derive $\\Sigma^0_1$ comprehension for the halting set.

[\`Theories.Zoo\`](lean:ReverseMath.Theories.Zoo) has the tables of all implications and separations
between the systems, and the [module \`ReverseMath\`](lean:module:ReverseMath) every headline result
with its place in Simpson's book. Not yet proved: the perfect set theorem and its equivalence to
$\\mathsf{ATR}_0$, completeness of the proof calculus, and algebraic and real closures of
countable fields; the
[roadmap](https://github.com/flgrubm/revmat/blob/main/DESIGN.md#8-roadmap) lists the rest.`;

export const TRUST = `- **Lean checks every proof.** Lean's kernel, a small program, checks each proof down to the
  rules of Lean's logic. The library has no \`sorry\` (Lean's placeholder for a missing proof), and
  the test run (\`lake test\`) checks that each headline result uses only Lean's three standard
  axioms, \`propext\`, \`Classical.choice\` and \`Quot.sound\`.
- **A reader checks the definitions.** Lean checks that a proof proves its statement, not that
  the statement means what Simpson means. The statements rest on a few short definitions: the
  systems ([\`Theories.Basic\`](lean:module:ReverseMath.Theories.Basic),
  [\`Principles.WKL\`](lean:module:ReverseMath.Principles.WKL),
  [\`Principles.ATR\`](lean:module:ReverseMath.Principles.ATR)) and the formula classes
  ([\`Syntax.Hierarchy\`](lean:module:ReverseMath.Syntax.Hierarchy)). The docstring of each names
  the result of Simpson's book it formalizes.
- **\`T ⊨ₛ P\` is truth in every model.** For an $L_2$ theory $T$ and an $L_2$ sentence or scheme
  $P$, this is Simpson's "$T$ proves $P$" by Gödel's completeness theorem for two-sorted
  first-order logic, whose models (Henkin models) need not contain all subsets of their numbers.
  That theorem is not formalized.

[Why the results mean what they say](/guide/trust/) goes through each point and lists what a
reader should check by hand.`;
