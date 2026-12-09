/**
 * The landing page's text, in the site's Markdown (website/CONTENT.md), so
 * that names are checked against the API docs and formulas set like every
 * page's. The facts are the README's ("What is proved", "What you can
 * trust") and the landing module's (ReverseMath.lean, "Headline results");
 * the code under "A taste" is read from the README itself when the site is
 * built (src/pages/index.astro).
 */

export const SENTENCE =
  "Reverse mathematics in Lean 4: theorems over the subsystems of second-order arithmetic, their reversals and separations, checked by Lean's kernel.";

export const WAYS = [
  {
    href: "/guide/",
    title: "Guide",
    text: "The systems, how they are embedded in Lean, and what to trust.",
  },
  {
    href: "/examples/",
    title: "Examples",
    text: "Theorems of the book, each beside its proof in the library.",
  },
  {
    href: "/docs/",
    title: "API docs",
    text: "Every definition and theorem, with its source.",
  },
] as const;

export const TASTE_AFTER = `A model \`𝔐\` of $\\mathsf{RCA}_0$ may have nonstandard numbers, so a proof
about an arbitrary such \`𝔐\` is a proof in $\\mathsf{RCA}_0$. \`T ⊨ₛ P\` says that every model of
\`T\` satisfies \`P\`. These lines are compiled in \`ReverseMathTest.lean\`; the
[first example](/examples/first-steps/) explains them.`;

export const PROVED = `- **The base system.** In $\\mathsf{RCA}_0$: comprehension, induction, the least number
  principle, bounding and primitive recursion; the integers, rationals and reals as ordered rings
  and fields ([Simpson2009], Chapter II).
- **Reversals.** Over $\\mathsf{RCA}_0$, weak König's lemma is equivalent to $\\Sigma^0_1$
  separation, to the Heine–Borel covering lemma for $[0, 1]$ and to bounded König's lemma.
  Arithmetical comprehension is equivalent to $\\Sigma^0_1$ comprehension, ranges of injections,
  König's lemma, monotone convergence, Cauchy completeness, least upper bounds,
  Bolzano–Weierstrass and Ramsey's theorem for triples (Chapters III and IV).
- **Between the systems.** $\\Pi^1_1\\text{-}\\mathsf{CA}_0$ proves $\\mathsf{ATR}_0$;
  $\\mathsf{ATR}_0$ proves that countable well-orderings are comparable; the $\\Sigma^1_k$ choice
  schemes, and $\\Sigma^1_2\\text{-}\\mathsf{AC}_0$ proves $\\Pi^1_1\\text{-}\\mathsf{CA}_0$.
- **Separations, by countermodels.** $\\mathsf{RCA}_0 \\nvdash \\mathsf{WKL}_0$ (the computable
  sets), $\\mathsf{WKL}_0 \\nvdash \\mathsf{ACA}_0$ (an $\\omega$-model built by cone avoidance),
  $\\mathsf{ACA}_0 \\nvdash \\mathsf{ATR}_0$ and $\\mathsf{ACA}_0 \\nvdash \\Sigma^1_k\\text{-}\\mathsf{AC}_0$
  (the arithmetical sets); with nonstandard models, $\\mathsf{RCA}_0 \\nvdash \\mathrm{Con}(\\mathsf{I}\\Sigma_1)$
  and $\\mathsf{ACA}_0 \\nvdash \\mathrm{Con}(\\mathsf{PA})$.
- **Ramsey's theorem.** $\\mathsf{RT}^1_k$ in $\\mathsf{RCA}_0$, Hirst's theorem
  $\\mathsf{RT}^1_{<\\infty} \\leftrightarrow \\mathsf{B}\\Sigma^0_2$, and $\\mathsf{RT}^2_k$ in
  $\\mathsf{ACA}_0$.

The module [\`Theories.Zoo\`](lean:ReverseMath.Theories.Zoo) has every implication and
separation between the systems, and the [landing module](lean:module:ReverseMath) every headline
result with its place in Simpson's book.`;

export const TRUST = `- **Lean's kernel checks every proof.** There is no \`sorry\`, and \`lake test\` checks that each
  headline result uses only the axioms \`propext\`, \`Classical.choice\` and \`Quot.sound\`.
- **The statements are for a reader to check.** Lean checks proofs, not that a definition means
  what it should. The definitions of the systems
  ([\`Theories.Basic\`](lean:module:ReverseMath.Theories.Basic)) and of the formula classes
  ([\`Syntax.Hierarchy\`](lean:module:ReverseMath.Syntax.Hierarchy)) are short, and each names the
  result of Simpson's book it formalizes.
- **\`⊨ₛ\` is truth in every model.** It agrees with provability by Gödel's completeness theorem
  for Henkin semantics, which is not formalized.

The guide explains [why the results mean what they say](/guide/trust/).`;
