/**
 * The main chain of subsystems of second-order arithmetic, in order of
 * strength, with the theorems that the landing page places in it
 * (src/data/landing.ts). The examples' bands and chips take the systems'
 * names from here. The graph of all systems is in src/data/systems.ts.
 *
 * Exactly what the library proves, no more: ReverseMath/Theories/Zoo.lean,
 * "Implications" and "Separations" (with ReverseMath/Theories/RCA0Star.lean
 * for RCA₀*), and ReverseMath.lean, "Headline results", for the theorems. An
 * `equivalent` theorem is equivalent over RCA₀ to the system's axiom (in
 * RCA₀ itself: over RCA₀* to RCA₀); a `proved` one is proved in the system
 * and has no reversal in the library.
 *
 * Every `lean` name is a full name; a unit test checks each against the API
 * docs when they are present (src/figures/figures.test.ts).
 */

export interface Placed {
  /** The declaration that proves it: the reversal, or the proof in the system. */
  lean: string;
  kind: "equivalent" | "proved";
}

export interface Stratum {
  /** The system's name as Unicode text. */
  name: string;
  /** The system's declaration. */
  lean: string;
  theorems: Placed[];
}

/** From the weakest system to the strongest. */
export const STRATA: Stratum[] = [
  {
    name: "RCA₀*",
    lean: "ReverseMath.RCA₀Star",
    theorems: [{ lean: "ReverseMath.RCA₀Star.exists_prime_gt", kind: "proved" }],
  },
  {
    name: "RCA₀",
    lean: "ReverseMath.RCA₀",
    theorems: [
      { lean: "ReverseMath.RCA₀.baireCategory", kind: "proved" },
      { lean: "ReverseMath.RCA₀Star.increasingEnumeration_iff_rca₀", kind: "equivalent" },
    ],
  },
  {
    name: "WKL₀",
    lean: "ReverseMath.WKL₀",
    theorems: [
      { lean: "ReverseMath.RCA₀.heineBorel_iff_wkl", kind: "equivalent" },
      { lean: "ReverseMath.RCA₀.unitMaximum_iff_wkl", kind: "equivalent" },
    ],
  },
  {
    name: "ACA₀",
    lean: "ReverseMath.ACA₀",
    theorems: [
      { lean: "ReverseMath.RCA₀.bolzanoWeierstrass_iff_aca", kind: "equivalent" },
      { lean: "ReverseMath.RCA₀.vectorSpaceBasis_iff_aca", kind: "equivalent" },
    ],
  },
  {
    name: "ATR₀",
    lean: "ReverseMath.ATR₀",
    theorems: [{ lean: "ReverseMath.RCA₀.atr_iff_cwo", kind: "equivalent" }],
  },
  {
    name: "Π¹₁-CA₀",
    lean: "ReverseMath.Pi11CA₀",
    theorems: [{ lean: "ReverseMath.RCA₀.perfectKernel_iff_pi11CA₀", kind: "equivalent" }],
  },
  {
    name: "Z₂",
    lean: "ReverseMath.Z₂",
    theorems: [{ lean: "ReverseMath.RCA₀.leastUpperBound_iff_z₂", kind: "equivalent" }],
  },
];
