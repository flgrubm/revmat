/**
 * The data of the `systems` figure (src/figures/systems.ts), on the page
 * "What is proved" of the guide: a graph, in the manner of the Reverse
 * Mathematics Zoo, of the subsystems of second-order arithmetic and of the
 * principles about pairs that lie between RCA₀ and ACA₀.
 *
 * Exactly what the library proves, no more; every `lean` name is a full name,
 * which a unit test checks against the API docs (src/figures/figures.test.ts):
 *   - an implication is a theorem `T ⊨ₛ P` of ReverseMath/Theories/Zoo.lean or
 *     the theorem over RCA₀ it comes from. A principle P stands for RCA₀ + P,
 *     so RCA₀ follows from it by definition (`lean` is left out there);
 *   - `strict` is the theorem that the converse fails, with its countermodel.
 *     An implication without it may be strict on paper;
 *   - a non-implication (`NOT`) is drawn where the converse is not proved
 *     either, so that no arrow can show it.
 *
 * `col` and `row` place a node on a grid of five columns; the main chain runs
 * down the middle one. A stronger node is always above a weaker one.
 */

export interface Node {
  id: string;
  /** The name as Unicode text (an SVG label cannot hold MathML). */
  name: string;
  lean: string;
  /** What it says, in a word or two. */
  says: string;
  col: number;
  row: number;
  /** A system's colour: a level of the main chain, or a half for one that
   * lies between two levels. A principle has none. */
  colour?: string;
  /** The section of the page with its theorems. */
  section: string;
}

const CHAIN = { col: 2 };
const CHOICE = { section: "implications-between-the-systems" };
const PAIRS = { section: "pairs-and-two-colors" };

export const NODES: Node[] = [
  {
    id: "z2",
    name: "Z₂",
    lean: "ReverseMath.Z₂",
    says: "full comprehension",
    ...CHAIN,
    row: 0,
    colour: "6",
    section: "z2-full-comprehension",
  },
  {
    id: "pi",
    name: "Π¹₁-CA₀",
    lean: "ReverseMath.Pi11CA₀",
    says: "Π¹₁ comprehension",
    ...CHAIN,
    row: 1.3,
    colour: "5",
    section: "11-ca0-one-quantifier-over-sets",
  },
  {
    id: "atr",
    name: "ATR₀",
    lean: "ReverseMath.ATR₀",
    says: "transfinite recursion",
    ...CHAIN,
    row: 2.3,
    colour: "4",
    section: "atr0-transfinite-recursion",
  },
  {
    id: "plus",
    name: "ACA₀⁺",
    lean: "ReverseMath.ACA₀Plus",
    says: "sequence of all jumps",
    ...CHAIN,
    row: 3.3,
    colour: "3c",
    ...CHOICE,
  },
  {
    id: "prime",
    name: "ACA₀′",
    lean: "ReverseMath.ACA₀Prime",
    says: "any number of jumps",
    ...CHAIN,
    row: 4.3,
    colour: "3a",
    ...CHOICE,
  },
  {
    id: "aca",
    name: "ACA₀",
    lean: "ReverseMath.ACA₀",
    says: "arithmetical sets",
    ...CHAIN,
    row: 5.3,
    colour: "3",
    section: "aca0-arithmetical-comprehension",
  },
  {
    id: "wkl",
    name: "WKL₀",
    lean: "ReverseMath.WKL₀",
    says: "weak König’s lemma",
    col: 4,
    row: 7.9,
    colour: "2",
    section: "wkl0-compactness",
  },
  {
    id: "rca",
    name: "RCA₀",
    lean: "ReverseMath.RCA₀",
    says: "Δ⁰₁ comprehension",
    ...CHAIN,
    row: 10.9,
    colour: "1",
    section: "rca0-the-base-system",
  },
  {
    id: "star",
    name: "RCA₀*",
    lean: "ReverseMath.RCA₀Star",
    says: "Σ⁰₀ induction",
    ...CHAIN,
    row: 11.9,
    colour: "0",
    section: "below-the-base-system-rca0",
  },

  {
    id: "dc2",
    name: "Σ¹₂-DC₀",
    lean: "ReverseMath.Sigma1DC₀",
    says: "dependent choice",
    col: 4,
    row: 0,
    colour: "5b",
    ...CHOICE,
  },
  {
    id: "ac2",
    name: "Σ¹₂-AC₀",
    lean: "ReverseMath.Sigma1AC₀",
    says: "choice",
    col: 3,
    row: 0.6,
    colour: "5b",
    ...CHOICE,
  },
  {
    id: "dc1",
    name: "Σ¹₁-DC₀",
    lean: "ReverseMath.Sigma1DC₀",
    says: "dependent choice",
    col: 4,
    row: 2.9,
    colour: "3b",
    ...CHOICE,
  },
  {
    id: "ac1",
    name: "Σ¹₁-AC₀",
    lean: "ReverseMath.Sigma1AC₀",
    says: "choice",
    col: 3,
    row: 3.9,
    colour: "3b",
    ...CHOICE,
  },

  {
    id: "rt22",
    name: "RT²₂",
    lean: "ReverseMath.RT2",
    says: "Ramsey’s theorem, pairs",
    ...CHAIN,
    row: 6.3,
    ...PAIRS,
  },
  {
    id: "cac",
    name: "CAC",
    lean: "ReverseMath.CAC",
    says: "chains or antichains",
    ...CHAIN,
    row: 7.3,
    ...PAIRS,
  },
  {
    id: "ads",
    name: "ADS",
    lean: "ReverseMath.ADS",
    says: "monotone sequences",
    ...CHAIN,
    row: 8.3,
    ...PAIRS,
  },
  {
    id: "srt22",
    name: "SRT²₂",
    lean: "ReverseMath.SRT2",
    says: "stable colorings",
    col: 1,
    row: 6.9,
    ...PAIRS,
  },
  {
    id: "scac",
    name: "SCAC",
    lean: "ReverseMath.SCAC",
    says: "stable partial orderings",
    col: 1,
    row: 7.9,
    ...PAIRS,
  },
  {
    id: "sads",
    name: "SADS",
    lean: "ReverseMath.SADS",
    says: "stable linear orderings",
    col: 1,
    row: 8.9,
    ...PAIRS,
  },
  {
    id: "coh",
    name: "COH",
    lean: "ReverseMath.COH",
    says: "cohesive sets",
    col: 3,
    row: 8.9,
    ...PAIRS,
  },
  {
    id: "cads",
    name: "CADS",
    lean: "ReverseMath.CADS",
    says: "stable suborderings",
    col: 3,
    row: 9.9,
    ...PAIRS,
  },
  {
    id: "bs2",
    name: "BΣ⁰₂",
    lean: "ReverseMath.BSigma0",
    says: "Σ⁰₂ bounding",
    col: 0,
    row: 7.9,
    section: "ramsey-s-theorem-and-its-relatives",
  },
];

export interface Separation {
  lean: string;
  countermodel: string;
}

/** An arrow. It runs straight down, from a side of `from` and then down into
 * `to` (`over`), or down from `from` and then into a side of `to` (`under`).
 * `out` and `in` move its ends off the middle of the side, in units of a
 * quarter of the node, so that two lines at one side stay apart. */
export interface Arrow {
  from: string;
  to: string;
  route: "down" | "over" | "under";
  lean?: string;
  strict?: Separation;
  out?: number;
  in?: number;
  /** Where the countermodel stands: right of the line if left out; `wide`
   * only in the wide drawing, `none` in the tooltip alone. */
  label?: "left" | "wide" | "none";
  /** Too short to be read on a phone, where it is left out. */
  short?: boolean;
}

const zoo = (name: string) => `ReverseMath.Zoo.${name}`;
const not = (name: string, countermodel: string): Separation => ({
  lean: `ReverseMath.${name}`,
  countermodel,
});

export const ARROWS: Arrow[] = [
  {
    from: "z2",
    to: "pi",
    route: "down",
    lean: zoo("z₂_entails_pi11CA₀"),
    strict: not("not_pi11CA₀_entails_z₂", "iterated hyperjumps"),
    label: "left",
  },
  {
    from: "pi",
    to: "atr",
    route: "down",
    lean: zoo("pi11CA₀_entails_atr₀"),
    strict: not("not_atr₀_entails_pi11CA₀", "a coded β-model"),
    label: "left",
  },
  {
    from: "atr",
    to: "plus",
    route: "down",
    lean: zoo("atr₀_entails_aca₀Plus"),
    strict: not("not_aca₀Plus_entails_atr₀", "iterated ω-jumps"),
    label: "left",
  },
  {
    from: "plus",
    to: "prime",
    route: "down",
    lean: zoo("aca₀Plus_entails_aca₀Prime"),
    strict: not("not_aca₀Prime_entails_aca₀Plus", "ARITH"),
    label: "left",
  },
  {
    from: "prime",
    to: "aca",
    route: "down",
    lean: zoo("aca₀Prime_entails_aca₀"),
    strict: not("not_aca₀_entails_aca₀Prime", "a nonstandard model"),
    label: "left",
  },
  {
    from: "aca",
    to: "wkl",
    route: "over",
    out: 1,
    lean: zoo("aca₀_entails_wkl₀"),
    strict: not("Zoo.not_wkl₀_entails_aca₀", "no halting set"),
    label: "left",
  },
  {
    from: "wkl",
    to: "rca",
    route: "under",
    in: 1,
    lean: zoo("wkl₀_entails_rca₀"),
    strict: not("not_rca₀_entails_wkl₀", "REC"),
    label: "left",
  },
  {
    from: "rca",
    to: "star",
    route: "down",
    lean: "ReverseMath.rca₀_entails_rca₀Star",
    strict: not("not_rca₀Star_entails_rca₀", "an exponential cut"),
    label: "left",
  },

  { from: "dc2", to: "ac2", route: "over", lean: zoo("sigma1DC₀_entails_sigma1AC₀") },
  {
    from: "ac2",
    to: "pi",
    route: "under",
    lean: zoo("sigma1AC₀_two_entails_pi11CA₀"),
    strict: not("not_pi11CA₀_entails_sigma1AC₀_two", "iterated hyperjumps"),
    label: "wide",
  },
  { from: "dc2", to: "dc1", route: "down", lean: zoo("sigma1DC₀_entails_of_le") },
  { from: "dc1", to: "ac1", route: "over", in: 1, lean: zoo("sigma1DC₀_entails_sigma1AC₀") },
  { from: "atr", to: "ac1", route: "over", in: -1, lean: zoo("atr₀_entails_sigma1AC₀") },
  {
    from: "ac1",
    to: "aca",
    route: "under",
    in: -1,
    lean: zoo("sigma1AC₀_entails_aca₀"),
    strict: not("not_aca₀_entails_sigma1AC₀", "ARITH"),
  },

  { from: "aca", to: "rt22", route: "down", lean: "ReverseMath.ACA₀.rt2" },
  { from: "rt22", to: "cac", route: "down", lean: "ReverseMath.RT2.cac" },
  { from: "cac", to: "ads", route: "down", lean: "ReverseMath.CAC.ads" },
  { from: "rt22", to: "srt22", route: "over", lean: "ReverseMath.RT2.srt2" },
  { from: "srt22", to: "scac", route: "down", lean: "ReverseMath.SRT2.scac" },
  { from: "scac", to: "sads", route: "down", lean: "ReverseMath.SCAC.sads" },
  { from: "cac", to: "scac", route: "over", in: 1, lean: "ReverseMath.CAC.scac" },
  { from: "ads", to: "sads", route: "over", in: 1, lean: "ReverseMath.ADS.sads" },
  { from: "ads", to: "coh", route: "over", lean: "ReverseMath.ADS.coh" },
  { from: "coh", to: "cads", route: "down", lean: "ReverseMath.COH.cads" },
  { from: "srt22", to: "bs2", route: "over", lean: "ReverseMath.SRT2.bSigma0_two" },
  { from: "bs2", to: "rca", route: "under", in: 1 },
  { from: "sads", to: "rca", route: "under", in: -1 },
  { from: "cads", to: "rca", route: "under", in: -1 },
];

/** What the library shows not to follow, beside the arrows. */
export const NOT: Arrow[] = [
  {
    from: "wkl",
    to: "coh",
    route: "under",
    out: -1,
    strict: not("not_wkl₀_entails_coh", "low sets"),
    label: "left",
  },
  {
    from: "plus",
    to: "ac1",
    route: "over",
    in: -2,
    strict: not("not_aca₀Plus_entails_sigma1AC₀", "iterated ω-jumps"),
    label: "none",
    short: true,
  },
];
