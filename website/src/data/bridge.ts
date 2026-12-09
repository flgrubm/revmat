/**
 * The data of the `bridge` figure (src/figures/bridge.ts): what the library
 * takes from Foundation, and the first-order bridge between them, one row
 * for each thing taken: Foundation's side, what connects it, the library's
 * side.
 *
 * Sources: DESIGN.md §3 ("The pieces", the first-order bridge) and §4;
 * the landing module's docstring (ReverseMath.lean, "Approach"); the module
 * ReverseMath.Model.FirstOrder (`Model.realize_toSecondOrder`,
 * `Model.isArithHier_toSecondOrder`, `Model.Definable.of_firstOrder`), the
 * instance `RCA₀.models_ISigma1` (ReverseMath/Theories/Basic.lean) and
 * `Model.toStruc` (ReverseMath/Model/Basic.lean).
 */

export interface Side {
  label: string;
  /** The declaration or module it names, a full name. */
  lean: string;
}

export interface Row {
  foundation: Side;
  /** What connects the two sides, in a few words, and its declaration. */
  via: { label: string; lean?: string };
  library: Side;
  /** Part of the first-order bridge. */
  bridge: boolean;
}

export const ROWS: Row[] = [
  {
    foundation: { label: "second-order formulas", lean: "FFL.SecondOrder.Semiformula" },
    via: { label: "the formulas of L₂, used as they are; the library adds their classes" },
    library: { label: "formula classes Σ⁰ₙ, Π⁰ₙ, Σ¹ₙ, Π¹ₙ", lean: "ReverseMath.Syntax.Hierarchy" },
    bridge: false,
  },
  {
    foundation: {
      label: "Henkin structures and their truth",
      lean: "FFL.SecondOrder.Tarski.Struc",
    },
    via: { label: "every model is one: Model.toStruc", lean: "ReverseMath.Model.toStruc" },
    library: { label: "Model: numbers 𝔐.N, sets 𝔐.sets", lean: "ReverseMath.Model" },
    bridge: false,
  },
  {
    foundation: { label: "first-order formulas, Σₙ and Πₙ", lean: "FFL.FirstOrder.Semiformula" },
    via: {
      label: "embedded into L₂ with the same truth and level: Model.realize_toSecondOrder",
      lean: "ReverseMath.Model.realize_toSecondOrder",
    },
    library: { label: "definability in 𝔐: Model.Definable", lean: "ReverseMath.Model.Definable" },
    bridge: true,
  },
  {
    foundation: {
      label: "𝗜𝚺₁: pairing, sequences, exponentiation",
      lean: "FFL.FirstOrder.Arithmetic.ISigma",
    },
    via: {
      label: "the numbers of every model of RCA₀ satisfy it: RCA₀.models_ISigma1",
      lean: "ReverseMath.RCA₀.models_ISigma1",
    },
    library: { label: "the numbers 𝔐.N of a model of RCA₀", lean: "ReverseMath.RCA₀" },
    bridge: true,
  },
];
