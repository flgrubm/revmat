/**
 * The data of the `layers` figure (src/figures/layers.ts): the layers of
 * the library's modules, from the bottom up, each with its folders. A
 * module imports only modules of its own layer or of a lower one.
 *
 * Sources: the repository's CLAUDE.md ("Architecture", the list of layers)
 * and `layerOf` in ReverseMathTest.lean, the check that `lake test` runs,
 * which places Theories.Zoo above everything but the examples. A unit test
 * (src/figures/figures.test.ts) compares this list with `layerOf`. What each
 * layer holds follows the landing module's "Map of the modules"
 * (ReverseMath.lean); `start` is the module to read first.
 */

export interface Folder {
  /** The folder under ReverseMath/, or a single module (`Theories.Zoo`). */
  name: string;
  /** The module to start reading at, a full name. */
  start: string;
}

export interface Layer {
  layer: number;
  folders: Folder[];
  /** What the layer holds, in a few words. */
  holds: string;
}

/** From the lowest layer to the highest. */
export const LAYERS: Layer[] = [
  {
    layer: 0,
    folders: [{ name: "Syntax", start: "ReverseMath.Syntax.Hierarchy" }],
    holds: "classes of formulas of L₂: bounded, Σ⁰ₙ, Π⁰ₙ, Σ¹ₙ, Π¹ₙ",
  },
  {
    layer: 1,
    folders: [
      { name: "Model", start: "ReverseMath.Model.Basic" },
      { name: "Meta", start: "ReverseMath.Meta.Definability" },
    ],
    holds: "models of L₂, definability with parameters; the tactic rm_definability",
  },
  {
    layer: 2,
    folders: [{ name: "Theories", start: "ReverseMath.Theories.Basic" }],
    holds: "the axiom schemes, the systems as classes of models, ⊨ₛ",
  },
  {
    layer: 3,
    folders: [{ name: "RCA0", start: "ReverseMath.RCA0.Basic" }],
    holds: "the toolkit for proofs in RCA₀",
  },
  {
    layer: 4,
    folders: [
      { name: "Numbers", start: "ReverseMath.Numbers.Real" },
      { name: "Metric", start: "ReverseMath.Metric.Space" },
      { name: "Algebra", start: "ReverseMath.Algebra.Group" },
      { name: "Principles", start: "ReverseMath.Principles.WKL" },
    ],
    holds:
      "the number systems; metric spaces and continuous functions; countable algebra; the principles and their reversals",
  },
  {
    layer: 5,
    folders: [
      { name: "OmegaModel", start: "ReverseMath.OmegaModel.Basic" },
      { name: "NonstandardModel", start: "ReverseMath.NonstandardModel.Basic" },
    ],
    holds: "countermodels: ω-models and nonstandard models",
  },
  {
    layer: 6,
    folders: [{ name: "Deduction", start: "ReverseMath.Deduction.Calculus" }],
    holds: "the systems as sets of sentences; a sound proof calculus",
  },
  {
    layer: 7,
    folders: [{ name: "Theories.Zoo", start: "ReverseMath.Theories.Zoo" }],
    holds: "every implication and separation between the systems",
  },
  {
    layer: 8,
    folders: [{ name: "Examples", start: "ReverseMath.Examples.Tutorial" }],
    holds: "the tutorial",
  },
];

/** What every layer may import from outside the library. */
export const BELOW = "Foundation, Mathlib and Lean core";
