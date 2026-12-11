/**
 * The data of the `strata` figure (src/figures/strata.ts), on the page "What
 * is proved" of the guide: the subsystems of second-order arithmetic in order
 * of strength, each with the ordinary theorems that the library places there,
 * and beside the chain the choice schemes. The landing page takes the levels
 * of its theorems from here (src/data/landing.ts).
 *
 * Exactly what the library proves, no more. Sources, all in the repository:
 *   - the chain RCA₀* < RCA₀ < WKL₀ < ACA₀ < ATR₀ < Π¹₁-CA₀ < Z₂: the
 *     landing module's docstring (ReverseMath.lean, "The systems") and
 *     ReverseMath/Theories/Zoo.lean, "Implications" (with
 *     `rca₀_entails_rca₀Star`, ReverseMath/Theories/RCA0Star.lean);
 *   - which steps are strict: Zoo.lean, "Separations". The library separates
 *     RCA₀* < RCA₀ (an initial segment, closed under 2ˣ, of a nonstandard
 *     model), RCA₀ < WKL₀ (REC), WKL₀ < ACA₀ (an ω-model omitting the
 *     halting set, built by cone avoidance), ACA₀ < ATR₀ (ARITH),
 *     ATR₀ < Π¹₁-CA₀ (a coded β-model), Π¹₁-CA₀ < Z₂ (the sets computable
 *     from an iterated hyperjump of ∅), and ACA₀ < Σ¹ₖ-AC₀ (ARITH). "Not
 *     covered" there: Σ¹ₖ-AC₀ < Σ¹ₖ₊₁-AC₀ for k ≥ 2. Separated but not
 *     drawn: Π¹₁-CA₀ < Σ¹₂-AC₀ (`not_pi11CA₀_entails_sigma1AC₀_two`) and
 *     Σ¹₁-AC₀ < Σ¹₂-AC₀, since one box stands for Σ¹ₖ-AC₀ for all k;
 *   - the choice schemes: Zoo.lean, `Zoo.sigma1DC₀_entails_sigma1AC₀`,
 *     `Zoo.sigma1AC₀_entails_aca₀`, `Zoo.sigma1AC₀_two_entails_pi11CA₀`.
 *     `Zoo.atr₀_entails_sigma1AC₀` (ATR₀ ⇒ Σ¹₁-AC₀) is not drawn: the figure
 *     has arrows only from the choice schemes;
 *   - the principles: ReverseMath.lean, "Headline results" (Chapters II–V,
 *     I, VI, VII and X), and the README's "What is proved". An `equivalent`
 *     mark is a reversal, an equivalence over RCA₀ with the system's axiom
 *     (`RCA₀.kl_iff_aca`), and in the band of RCA₀ itself an equivalence over
 *     RCA₀* with RCA₀; a `proved` mark is one direction only: the system
 *     proves the principle and the library has no reversal (`ACA₀.rt2`: RT²₂
 *     is strictly weaker than ACA₀, so there is none);
 *   - Hirst's theorem RT¹<∞ ↔ BΣ⁰₂ (`RCA₀.rt1_all_iff_bSigma0_two`) is about
 *     first-order strength, below the chain's distinctions, and is left out.
 *
 * Every `lean` name is a full name; a unit test checks each against the API
 * docs when they are present (src/figures/figures.test.ts).
 */

export type MarkKind = "equivalent" | "proved";

export interface Principle {
  /** The principle's name in plain words (Simpson's), as the mark's label. */
  label: string;
  /** The declaration that proves it: the reversal, or the proof in the system. */
  lean: string;
  kind: MarkKind;
  /** Where in [Simpson2009] (or another reference) it is; left out if it has no number there. */
  reference?: string;
}

export interface Stratum {
  /** The system's name as Unicode text (an SVG label cannot hold MathML). */
  name: string;
  /** The system's declaration. */
  lean: string;
  /** Which sets exist, in a few words: the README's table. */
  sets: string;
  principles: Principle[];
  /** The separation from the system below, if the library proves it, with
   * its countermodel (or the method that builds it) in a word or two. */
  separation?: { lean: string; countermodel: string };
}

/** From the weakest system to the strongest. */
export const STRATA: Stratum[] = [
  {
    name: "RCA₀*",
    lean: "ReverseMath.RCA₀Star",
    sets: "Δ⁰₁ comprehension; Σ⁰₀ induction and exponentiation",
    principles: [
      {
        label: "infinitely many primes",
        lean: "ReverseMath.RCA₀Star.exists_prime_gt",
        kind: "proved",
      },
    ],
  },
  {
    name: "RCA₀",
    lean: "ReverseMath.RCA₀",
    sets: "the computable sets; Σ⁰₁ induction",
    separation: {
      lean: "ReverseMath.not_rca₀Star_entails_rca₀",
      countermodel: "an exponential cut",
    },
    principles: [
      {
        label: "ℚ and ℝ are ordered fields",
        lean: "ReverseMath.RealQuot.instField",
        kind: "proved",
        reference: "§II.4",
      },
      {
        label: "intermediate value theorem",
        lean: "ReverseMath.RCA₀.intermediateValue",
        kind: "proved",
        reference: "Theorem II.6.6",
      },
      {
        label: "Baire category theorem",
        lean: "ReverseMath.RCA₀.baireCategory",
        kind: "proved",
        reference: "Theorem II.5.8",
      },
      {
        label: "Tietze extension theorem",
        lean: "ReverseMath.RCA₀.tietzeExtension",
        kind: "proved",
        reference: "Theorem II.7.5",
      },
      {
        label: "divisible closures of abelian groups",
        lean: "ReverseMath.RCA₀.exists_isDivisibleClosure",
        kind: "proved",
        reference: "Theorem III.6.4",
      },
      {
        label: "RT¹ₖ for each standard k",
        lean: "ReverseMath.RCA₀.rt1_nat",
        kind: "proved",
        reference: "[Hirschfeldt2014]",
      },
      {
        label: "increasing enumerations of infinite sets",
        lean: "ReverseMath.RCA₀Star.increasingEnumeration_iff_rca₀",
        kind: "equivalent",
        reference: "Lemma II.3.6",
      },
    ],
  },
  {
    name: "WKL₀",
    lean: "ReverseMath.WKL₀",
    sets: "a path through every infinite binary tree",
    separation: { lean: "ReverseMath.not_rca₀_entails_wkl₀", countermodel: "REC" },
    principles: [
      {
        label: "Heine–Borel for [0, 1]",
        lean: "ReverseMath.RCA₀.heineBorel_iff_wkl",
        kind: "equivalent",
        reference: "§IV.1",
      },
      {
        label: "maxima of continuous functions on [0, 1]",
        lean: "ReverseMath.RCA₀.unitMaximum_iff_wkl",
        kind: "equivalent",
        reference: "from Theorem IV.2.3",
      },
      {
        label: "prime ideals of countable rings",
        lean: "ReverseMath.RCA₀.primeIdeal_iff_wkl",
        kind: "equivalent",
        reference: "Theorem IV.6.4",
      },
      {
        label: "orderings of formally real fields",
        lean: "ReverseMath.RCA₀.realFieldOrderable_iff_wkl",
        kind: "equivalent",
        reference: "Theorem IV.4.5",
      },
      {
        label: "Σ⁰₁ separation",
        lean: "ReverseMath.RCA₀.wkl_iff_sigma01Sep",
        kind: "equivalent",
        reference: "Lemma IV.4.4",
      },
      {
        label: "bounded König’s lemma",
        lean: "ReverseMath.RCA₀.boundedKL_iff_wkl",
        kind: "equivalent",
        reference: "§IV.1",
      },
      {
        label: "WKL with paths as functions",
        lean: "ReverseMath.RCA₀.wkl_iff_wklFun",
        kind: "equivalent",
        reference: "§IV.1",
      },
    ],
  },
  {
    name: "ACA₀",
    lean: "ReverseMath.ACA₀",
    sets: "every arithmetically definable set",
    separation: { lean: "ReverseMath.not_wkl₀_entails_aca", countermodel: "cone avoidance" },
    principles: [
      {
        label: "König’s lemma",
        lean: "ReverseMath.RCA₀.kl_iff_aca",
        kind: "equivalent",
        reference: "Theorem III.7.2",
      },
      {
        label: "Bolzano–Weierstrass",
        lean: "ReverseMath.RCA₀.bolzanoWeierstrass_iff_aca",
        kind: "equivalent",
        reference: "§III.2",
      },
      {
        label: "monotone convergence",
        lean: "ReverseMath.RCA₀.mct_iff_aca",
        kind: "equivalent",
        reference: "§III.2",
      },
      {
        label: "Cauchy completeness",
        lean: "ReverseMath.RCA₀.cauchyComplete_iff_aca",
        kind: "equivalent",
        reference: "§III.2",
      },
      {
        label: "least upper bounds of sequences",
        lean: "ReverseMath.RCA₀.seqSup_iff_aca",
        kind: "equivalent",
        reference: "§III.2",
      },
      {
        label: "Ramsey’s theorem RT³₂",
        lean: "ReverseMath.RCA₀.rt3_iff_aca",
        kind: "equivalent",
        reference: "§III.7",
      },
      {
        label: "Σ⁰₁ comprehension",
        lean: "ReverseMath.RCA₀.aca_iff_sigma01CA",
        kind: "equivalent",
        reference: "Lemma III.1.3",
      },
      {
        label: "ranges of injections",
        lean: "ReverseMath.RCA₀.aca_iff_rangeInj",
        kind: "equivalent",
        reference: "Lemma III.1.3",
      },
      {
        label: "bases of countable vector spaces",
        lean: "ReverseMath.RCA₀.vectorSpaceBasis_iff_aca",
        kind: "equivalent",
        reference: "Theorem III.4.3",
      },
      {
        label: "maximal ideals of countable rings",
        lean: "ReverseMath.RCA₀.maximalIdeal_iff_aca",
        kind: "equivalent",
        reference: "Theorem III.5.5",
      },
      {
        label: "Ramsey’s theorem RT²ₖ",
        lean: "ReverseMath.ACA₀.rt2",
        kind: "proved",
        reference: "[Hirschfeldt2014]",
      },
    ],
  },
  {
    name: "ATR₀",
    lean: "ReverseMath.ATR₀",
    sets: "iterates of arithmetical operators along well-orderings",
    separation: { lean: "ReverseMath.not_aca₀_entails_atr₀", countermodel: "ARITH" },
    principles: [
      {
        label: "comparability of well-orderings",
        lean: "ReverseMath.RCA₀.atr_iff_cwo",
        kind: "equivalent",
        reference: "Theorem V.6.8",
      },
      {
        label: "Σ¹₁ separation",
        lean: "ReverseMath.RCA₀.atr_iff_sigma11Sep",
        kind: "equivalent",
        reference: "Theorem V.5.1",
      },
      {
        label: "Σ⁰₁ determinacy",
        lean: "ReverseMath.RCA₀.atr_iff_sigma01Det",
        kind: "equivalent",
        reference: "Theorem V.8.7",
      },
      {
        label: "Δ⁰₁ determinacy",
        lean: "ReverseMath.RCA₀.atr_iff_delta01Det",
        kind: "equivalent",
        reference: "Theorem V.8.7",
      },
    ],
  },
  {
    name: "Π¹₁-CA₀",
    lean: "ReverseMath.Pi11CA₀",
    sets: "every Π¹₁-definable set",
    separation: {
      lean: "ReverseMath.not_atr₀_entails_pi11CA₀",
      countermodel: "a coded β-model",
    },
    principles: [
      {
        label: "perfect kernels of trees",
        lean: "ReverseMath.RCA₀.perfectKernel_iff_pi11CA₀",
        kind: "equivalent",
        reference: "Theorem VI.1.3",
      },
      {
        label: "Σ¹₁ comprehension",
        lean: "ReverseMath.RCA₀.comprehension_pi11_iff_sigma11",
        kind: "equivalent",
        reference: "§I.5",
      },
    ],
  },
  {
    name: "Z₂",
    lean: "ReverseMath.Z₂",
    sets: "every definable set",
    separation: {
      lean: "ReverseMath.not_pi11CA₀_entails_z₂",
      countermodel: "iterated hyperjumps",
    },
    principles: [
      {
        label: "least upper bounds of definable classes of reals",
        lean: "ReverseMath.RCA₀.leastUpperBound_iff_z₂",
        kind: "equivalent",
      },
    ],
  },
];

/** A system beside the chain. */
export interface Branch {
  name: string;
  lean: string;
}

/** An implication from a branch to a system of the chain or another
 * branch, with the separation if the library proves the step strict. */
export interface Implication {
  from: string;
  to: string;
  /** A condition on k, if the implication needs one. */
  when?: string;
  lean: string;
  strict?: { lean: string; countermodel: string };
}

/** The choice schemes, beside the chain (Zoo.lean, "Implications"), the
 * stronger first. */
export const CHOICE: Branch[] = [
  { name: "Σ¹ₖ-DC₀", lean: "ReverseMath.Sigma1DC₀" },
  { name: "Σ¹ₖ-AC₀", lean: "ReverseMath.Sigma1AC₀" },
];

export const CHOICE_IMPLICATIONS: Implication[] = [
  { from: "Σ¹ₖ-DC₀", to: "Σ¹ₖ-AC₀", lean: "ReverseMath.Zoo.sigma1DC₀_entails_sigma1AC₀" },
  {
    from: "Σ¹ₖ-AC₀",
    to: "ACA₀",
    lean: "ReverseMath.Zoo.sigma1AC₀_entails_aca₀",
    strict: { lean: "ReverseMath.not_aca₀_entails_sigma1AC₀", countermodel: "ARITH" },
  },
  {
    from: "Σ¹ₖ-AC₀",
    to: "Π¹₁-CA₀",
    when: "k = 2",
    lean: "ReverseMath.Zoo.sigma1AC₀_two_entails_pi11CA₀",
  },
];
