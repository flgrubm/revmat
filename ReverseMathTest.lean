import ReverseMath
import ReverseMath.Examples.Tutorial

/-!
# Tests

The test driver (`testDriver` in lakefile.toml): `lake test` builds this file, so a failing
`example` fails the run. These check that the user-facing API stays ergonomic: definability
side conditions are discharged by `rm_definability` without help.
-/

open ReverseMath FFL FFL.FirstOrder.Arithmetic

section Definability

variable (𝔐 : Model) (X Y : Set 𝔐.N) (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) (a : 𝔐.N)

include hX in
example : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ ∃ y, x + y ∈ X ∧ ∀ z < a, z ≠ y := by
  rm_definability

include hX in
example : 𝔐.DefinablePred (𝚷⁰ 1) fun x ↦ ∀ y, x * y ∉ X := by
  rm_definability

include hX in
example : 𝔐.DeltaDefinablePred 1 fun x ↦ ∀ y < x, y ∈ X → y + y ∈ X := by
  rm_definability

include hX hY in
example : 𝔐.DefinableRel (𝚷⁰ 2) fun x z ↦ ∀ y, ∃ w ≤ z, x * y = w ∨ (w ∈ Y ∧ x ∉ X) := by
  rm_definability

include hX in
example : 𝔐.DefinablePred .arith fun x ↦ ∀ y, ∃ z, x * y = z + 1 ∨ z ∈ X := by
  rm_definability

end Definability

section RCA₀

variable {𝔐 : Model} [RCA₀ 𝔐] {X Y : Set 𝔐.N}

/-- `Δ⁰₁` comprehension with the side conditions found automatically. -/
example (hX : X ∈ 𝔐.sets) (hY : Y ∈ 𝔐.sets) : {x | x ∈ X ∧ x + 1 ∉ Y} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

/-- `Σ⁰₁` induction with the side condition found automatically. -/
example (hX : X ∈ 𝔐.sets) (h0 : ∃ y, 0 + y ∈ X)
    (hs : ∀ x, (∃ y, x + y ∈ X) → ∃ y, x + 1 + y ∈ X) (x : 𝔐.N) : ∃ y, x + y ∈ X :=
  RCA₀.induction (P := fun x ↦ ∃ y, x + y ∈ X) h0 hs x

end RCA₀

/-- The headline separation. -/
example : ¬(RCA₀ ⊨ₛ ACA) := not_rca₀_entails_aca
