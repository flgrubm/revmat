/**
 * The data of the `pipeline` figure (src/figures/pipeline.ts): what a user
 * types, what Lean's elaborator and the tactic rm_definability make of it,
 * and what Lean's kernel checks, for the README's first example (compiled
 * in ReverseMathTest.lean). The steps are those of the guide's page on the
 * embedding: RCA₀.setOf_mem (ReverseMath/RCA0/Basic.lean) has two
 * definability side conditions as autoParams, `hσ` (𝚺⁰ 1) and `hπ` (𝚷⁰ 1),
 * which rm_definability (ReverseMath/Meta/Definability.lean) proves with
 * one closure lemma per head symbol (Model.DefinableFamily.and,
 * Model.DefinableFamily.not_sigma, Model.Definable.mem in
 * ReverseMath/Model/Definable.lean). The kernel's axioms are those the
 * test run allows (ReverseMathTest.lean, `#print axioms`).
 *
 * Code lines stay under 40 characters, so that they fit a phone.
 */

export interface Stage {
  title: string;
  /** Whether a reader must trust this stage, in a few words. */
  trust: string;
  /** Whether its output is checked by a later stage (drawn dashed). */
  checked: boolean;
  /** Lines: plain prose, or code when it starts with "`". */
  lines: string[];
  /** A declaration or module to link the title to. */
  lean?: string;
  /** What passes to the next stage. */
  passes?: string;
}

export const STAGES: Stage[] = [
  {
    title: "You write",
    trust: "you read the statement",
    checked: false,
    lines: [
      "`{x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets :=",
      "`  RCA₀.setOf_mem",
      "in an arbitrary model 𝔐 of RCA₀",
    ],
    lean: "ReverseMath.RCA₀.setOf_mem",
    passes: "source",
  },
  {
    title: "The elaborator",
    trust: "checked, not trusted",
    checked: true,
    lines: [
      "finds 𝔐 and [RCA₀ 𝔐], and opens the side conditions",
      "`𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ …",
      "`𝔐.DefinablePred (𝚷⁰ 1) fun x ↦ …",
    ],
    passes: "goals",
  },
  {
    title: "rm_definability",
    trust: "checked, not trusted",
    checked: true,
    lines: [
      "one closure lemma for each head symbol:",
      "`∧  Model.DefinableFamily.and",
      "`¬  Model.DefinableFamily.not_sigma",
      "`∈  Model.Definable.mem",
      "which builds the formula of L₂ and its class",
    ],
    lean: "ReverseMath.Meta.Definability",
    passes: "proof term",
  },
  {
    title: "Lean's kernel",
    trust: "trusted",
    checked: false,
    lines: [
      "checks the whole proof term against the definitions,",
      "with the axioms propext, Classical.choice, Quot.sound",
    ],
  },
];
