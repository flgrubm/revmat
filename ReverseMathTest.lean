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

section Functions

variable {𝔐 : Model} [RCA₀ 𝔐] {T : Set 𝔐.N} {f g : 𝔐.N → 𝔐.N}

/-- Functions of the model inside definitions: the range of `f` is `Σ⁰₁`. -/
example (hf : f ∈ 𝔐.funs) : 𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ ∃ m, f m = x := by
  rm_definability

/-- Compositions of functions of the model are functions of the model. -/
example (hf : f ∈ 𝔐.funs) (hg : g ∈ 𝔐.funs) : (fun x ↦ g (f x) + x * x) ∈ 𝔐.funs :=
  RCA₀.fun_mem

/-- Foundation's finite sequences: the induction predicate behind `RCA₀.exists_seq`. -/
example (hf : Model.DefinableFn (k := 1) fun v ↦ f (v 0)) :
    𝔐.DefinablePred (𝚺⁰ 1) fun l ↦ ∃ s, Seq s ∧ lh s = l ∧ ∀ i < l, znth s i = f i := by
  rm_definability

/-- A tree is closed under initial segments: a `Π⁰₁` condition. -/
example (hT : T ∈ 𝔐.sets) : 𝔐.DefinablePred (𝚷⁰ 1) fun s ↦ ∀ t : 𝔐.N, Seq t → t ⊆ s → t ∈ T := by
  rm_definability

/-- The tree of the reversal `KL → ACA` is `Δ⁰₁` in `f`. -/
example (hf : f ∈ 𝔐.funs) : 𝔐.DeltaDefinablePred 1 fun σ ↦ Seq σ ∧ ∀ i < lh σ,
    (znth σ i = 0 ∧ ∀ j < lh σ, f j ≠ i) ∨ (∃ j < znth σ i, znth σ i = j + 1 ∧ f j = i) := by
  rm_definability

/-- Extendible nodes of a tree: `Π⁰₂`. -/
example (hT : T ∈ 𝔐.sets) :
    𝔐.DefinablePred (𝚷⁰ 2) fun s ↦ ∀ m, ∃ t ∈ T, s ⊆ t ∧ m ≤ lh t := by
  rm_definability

open scoped Classical in
/-- Definition by cases on a `Δ⁰₁` condition. -/
example (l : 𝔐.N) (hT : T ∈ 𝔐.sets) :
    Model.DefinableFn (k := 1) fun v ↦ if ∃ m < l, v 0 + m ∈ T then (1 : 𝔐.N) else 0 := by
  rm_definability

/-- Unary heads that are not functions of the model: pairing, projections, sequence entries. -/
example (s t : 𝔐.N) : 𝔐.DefinablePred (𝚺⁰ 1) fun i ↦ π₁ i = π₂ i ∧ znth s i = znth t i := by
  rm_definability

/-- Least-witness coding, as in `Σ⁰₁-CA → RangeInj` (`Principles/ACA.lean`). -/
example {Θ : Set 𝔐.N} (hΘ : Θ ∈ 𝔐.sets) :
    𝔐.DefinablePred (𝚺⁰ 1) fun p ↦ p ∈ Θ ∧ ∀ i < π₂ p, ⟪π₁ p, i⟫ ∉ Θ := by
  rm_definability

/-- Extending a fixed sequence, as in the path construction of `ACA₀.kl`. -/
example {E : Set 𝔐.N} (hE : E ∈ 𝔐.sets) (s : 𝔐.N) :
    𝔐.DefinablePred (𝚺⁰ 1) fun x ↦ s ⁀' x ∈ E := by
  rm_definability

/-- Hypotheses in context do not rewrite the goal: `_hRf` would unfold `2 * n + 1 ∈ R` into an
unbounded existential. -/
example {R : Set 𝔐.N} (hR : R ∈ 𝔐.sets) (_hRf : ∀ x, x ∈ R ↔ ∃ p, f p = x) :
    {n | 2 * n + 1 ∈ R} ∈ 𝔐.sets :=
  RCA₀.setOf_mem

end Functions

/-- The headline separation. -/
example : ¬(RCA₀ ⊨ₛ ACA) := not_rca₀_entails_aca
