/**
 * The landing page's text, in the site's Markdown (website/CONTENT.md), so
 * that names are checked against the API docs and formulas set like every
 * page's. The facts are the README's, the landing module's (ReverseMath.lean,
 * "Headline results") and the strata figure's (src/data/strata.ts); the page
 * /guide/results/ has them in full. src/data/landing.test.ts checks the
 * names and that each theorem's level agrees with the figure.
 */
import { GITHUB } from "../lib/repo";
import { STRATA } from "./strata";

export const TITLE = "Reverse mathematics in Lean 4";

export const DESCRIPTION =
  "A Lean 4 library for reverse mathematics: equivalences, implications and separations for subsystems of second-order arithmetic.";

export const LEDE = `A library of machine-checked equivalences, implications and separations for
subsystems of second‑order arithmetic, from $\\mathsf{RCA}_0^*$ to $\\mathsf{Z}_2$. The definitions
follow Simpson's *Subsystems of Second Order Arithmetic*.`;

export const ACTIONS = [
  { href: "/guide/results/", text: "All results" },
  { href: "/docs/ReverseMath/Examples/Tutorial.html", text: "Tutorial" },
  { href: GITHUB, text: "Source code" },
] as const;

/** A system of the column: its band, from the weakest (level 0). */
export interface Level {
  /** The system's name, as the strata figure has it. */
  system: string;
  /** Its name as a formula. */
  tex: string;
  /** Its characteristic axioms, in a few words. */
  says: string;
  /** Where every theorem equivalent to the system fails: in the countermodel
   * of the separation, a model of the system below. Completes "it fails …". */
  fails?: string;
}

export const LEVELS: Level[] = [
  {
    system: "RCA₀*",
    tex: "\\mathsf{RCA}_0^*",
    says: "$\\Delta^0_1$ comprehension, $\\Sigma^0_0$ induction, exponentiation",
  },
  {
    system: "RCA₀",
    tex: "\\mathsf{RCA}_0",
    says: "$\\Delta^0_1$ comprehension, $\\Sigma^0_1$ induction",
    fails: "in an exponential cut of a nonstandard model of $\\mathsf{RCA}_0$",
  },
  {
    system: "WKL₀",
    tex: "\\mathsf{WKL}_0",
    says: "weak König's lemma",
    fails: "in the ω-model $\\mathsf{REC}$ of the computable sets",
  },
  {
    system: "ACA₀",
    tex: "\\mathsf{ACA}_0",
    says: "arithmetical comprehension",
    fails: "in an ω-model of $\\mathsf{WKL}_0$ that omits the halting set",
  },
  {
    system: "ATR₀",
    tex: "\\mathsf{ATR}_0",
    says: "arithmetical transfinite recursion",
    fails: "in the ω-model $\\mathsf{ARITH}$ of the arithmetical sets",
  },
  {
    system: "Π¹₁-CA₀",
    tex: "\\Pi^1_1\\text{-}\\mathsf{CA}_0",
    says: "$\\Pi^1_1$ comprehension",
    fails:
      "in a β-model coded by a set in the minimum β-model of $\\Pi^1_1\\text{-}\\mathsf{CA}_0$",
  },
  {
    system: "Z₂",
    tex: "\\mathsf{Z}_2",
    says: "full second‑order comprehension",
    fails: "in the minimum β-model of $\\Pi^1_1\\text{-}\\mathsf{CA}_0$",
  },
];

/** A theorem of the list. Its level and whether it is equivalent to
 * the system come from the strata figure, where `lean` is a mark. */
export interface Theorem {
  name: string;
  statement: string;
  lean: string;
}

export const THEOREMS: Theorem[] = [
  {
    name: "Bolzano–Weierstrass",
    statement: "Every bounded sequence of reals has a convergent subsequence.",
    lean: "ReverseMath.RCA₀.bolzanoWeierstrass_iff_aca",
  },
  {
    name: "Heine–Borel",
    statement:
      "Every covering of $[0, 1]$ by a sequence of open intervals with rational endpoints has a finite subcovering.",
    lean: "ReverseMath.RCA₀.heineBorel_iff_wkl",
  },
  {
    name: "Extreme value theorem",
    statement: "Every continuous function $[0, 1] \\to \\mathbb{R}$ attains a maximum.",
    lean: "ReverseMath.RCA₀.unitMaximum_iff_wkl",
  },
  {
    name: "Baire category theorem",
    statement:
      "In a complete separable metric space, the intersection of a sequence of dense open sets is dense.",
    lean: "ReverseMath.RCA₀.baireCategory",
  },
  {
    name: "Infinitude of primes",
    statement: "For every number there is a larger prime.",
    lean: "ReverseMath.RCA₀Star.exists_prime_gt",
  },
  {
    name: "Increasing enumerations",
    statement: "Every infinite set of numbers is the range of a strictly increasing function.",
    lean: "ReverseMath.RCA₀Star.increasingEnumeration_iff_rca₀",
  },
  {
    name: "Bases of vector spaces",
    statement: "Every countable vector space over a countable field has a basis.",
    lean: "ReverseMath.RCA₀.vectorSpaceBasis_iff_aca",
  },
  {
    name: "Comparability of well-orderings",
    statement:
      "Of any two countable well-orderings, one is isomorphic to an initial segment of the other.",
    lean: "ReverseMath.RCA₀.atr_iff_cwo",
  },
  {
    name: "Perfect kernels",
    statement:
      "Every tree $T \\subseteq \\mathbb{N}^{<\\mathbb{N}}$ has a perfect kernel, that is, a largest perfect subtree (possibly empty).",
    lean: "ReverseMath.RCA₀.perfectKernel_iff_pi11CA₀",
  },
  {
    name: "Least upper bound principle",
    statement:
      "Every nonempty class of reals that is definable with parameters and bounded above has a least upper bound.",
    lean: "ReverseMath.RCA₀.leastUpperBound_iff_z₂",
  },
];

/** A theorem's level and kind, as the strata figure has them. */
export function placeOf(t: Theorem): { level: number; kind: "equivalent" | "proved" } {
  const level = STRATA.findIndex((s) => s.principles.some((p) => p.lean === t.lean));
  const mark = STRATA[level]?.principles.find((p) => p.lean === t.lean);
  if (!mark) throw new Error(`src/data/landing.ts: ${t.lean} is not a mark of src/data/strata.ts`);
  return { level, kind: mark.kind };
}

/** How a system appears in a Lean statement, and the three kinds of result on
 * König's lemma. */
export const STATEMENTS_INTRO = `In Lean, a system is given by its models: the hypothesis \`[ACA₀ 𝔐]\` says
that the structure \`𝔐\` is a model of $\\mathsf{ACA}_0$. A theorem with this hypothesis holds in every
model of $\\mathsf{ACA}_0$, and \`T ⊨ₛ P\` says that \`P\` holds in every model of \`T\`. By the completeness
theorem, which is not formalized, this means provability.

The three kinds of result, for König's lemma (\`KL\`) and arithmetical comprehension (\`ACA\`):`;

export const STATEMENTS = [
  {
    title: "Proof in a system",
    text: "$\\mathsf{ACA}_0$ proves König's lemma.",
    decl: "ReverseMath.ACA₀.kl",
  },
  {
    title: "Equivalence",
    text: "Over $\\mathsf{RCA}_0$, König's lemma is equivalent to arithmetical comprehension.",
    decl: "ReverseMath.RCA₀.kl_iff_aca",
  },
  {
    title: "Separation",
    text: "$\\mathsf{WKL}_0$ does not prove arithmetical comprehension, and hence does not prove König's lemma.",
    decl: "ReverseMath.not_wkl₀_entails_aca",
  },
] as const;

export const STATEMENTS_AFTER = `The proofs are explained in the examples on
[König's lemma](/examples/konig/) and [cone avoidance](/examples/cone-avoidance/).`;

export const FIELDS = [
  {
    title: "Analysis",
    text: "The Baire category theorem, Urysohn's lemma and the Tietze extension theorem in $\\mathsf{RCA}_0$. Equivalents of $\\mathsf{WKL}_0$: Heine–Borel, and uniform continuity, boundedness and maxima of continuous functions on $[0, 1]$. Equivalents of $\\mathsf{ACA}_0$: sequential compactness and Cauchy completeness. The strength of several of these theorems for reals given without a rate of convergence.",
  },
  {
    title: "Countable algebra",
    text: "Equivalents of $\\mathsf{WKL}_0$: prime ideals of commutative rings and orderings of formally real fields. Equivalents of $\\mathsf{ACA}_0$: bases of vector spaces, maximal ideals, torsion subgroups and the uniqueness of divisible closures.",
  },
  {
    title: "Ramsey theory",
    text: "$\\mathsf{RT}^n_2$ for each standard $n \\geq 3$, equivalent to $\\mathsf{ACA}_0$; $\\mathsf{RT}$ for all exponents, equivalent to $\\mathsf{ACA}_0'$; Hirst's theorem that $\\mathsf{RT}^1_{<\\infty}$ is equivalent to $\\mathsf{B}\\Sigma^0_2$. Implications between $\\mathsf{RT}^2_2$, $\\mathsf{SRT}^2_2$, $\\mathsf{COH}$, $\\mathsf{CAC}$, $\\mathsf{ADS}$ and the stable versions of the last two.",
  },
  {
    title: "Well-orderings",
    text: "Equivalents of $\\mathsf{ATR}_0$: comparability, $\\Sigma^1_1$ separation and bounding, open and clopen determinacy. The well-ordering principles for $\\omega^X$, equivalent to $\\mathsf{ACA}_0$, and for all its iterates $\\omega_n^X$, equivalent to $\\mathsf{ACA}_0'$.",
  },
  {
    title: "ω-models",
    text: "The minimum ω-models $\\mathsf{REC}$ of $\\mathsf{RCA}_0$ and $\\mathsf{ARITH}$ of $\\mathsf{ACA}_0$, cone avoidance, the low basis theorem, iterated ω-jumps and hyperjumps, and the minimum β-model of $\\Pi^1_1\\text{-}\\mathsf{CA}_0$.",
  },
  {
    title: "Nonstandard models",
    text: "$\\mathsf{RCA}_0 \\nvdash \\mathrm{Con}(\\mathsf{I}\\Sigma_1)$, $\\mathsf{ACA}_0 \\nvdash \\mathrm{Con}(\\mathsf{PA})$, $\\mathsf{ACA}_0 \\nvdash \\mathsf{ACA}_0'$, and $\\mathsf{RCA}_0^* \\nvdash \\mathsf{RCA}_0$ by an exponential cut.",
  },
] as const;

export const FIELDS_AFTER = `[What is proved](/guide/results/) lists all results with their Lean names
and references to the literature, and what is still missing.`;

export const TRUST = `Lean checks the proofs. The metatheory is Lean's type theory with its three standard
axioms, which include the axiom of choice; the tests check that the main results use no others. That
the definitions agree with Simpson's has to be checked by reading them. [Why the results mean what
they say](/guide/trust/) lists the definitions to read and the deviations from Simpson.`;
