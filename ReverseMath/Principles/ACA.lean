module

public import ReverseMath.RCA0.NormalForm

/-!
# Arithmetical comprehension

Simpson's Lemma III.1.3: over `RCA₀`, arithmetical comprehension is equivalent to `Σ⁰₁`
comprehension and to the existence of the range of every injective function. This is the first
reversal in the book, and the pattern for many others: a theorem of ordinary mathematics that
implies "the range of every injection exists" implies `ACA₀`.

* `ACA → Σ⁰₁-CA` is immediate.
* `Σ⁰₁-CA → ACA` is an induction on arithmetical formulas. With `Σ⁰₁` comprehension every `Σ⁰₁`
  relation `R` is `tup v ∈ Z` for a set `Z` (tuples coded by `Model.tup`), hence `Δ⁰₁`, so
  quantifiers can be absorbed one at a time (`RCA₀.deltaDefinable_of_sigma01CA`).
* `Σ⁰₁-CA → RangeInj`: the range of `f` is `Σ⁰₁` in `f`.
* `RangeInj → Σ⁰₁-CA`: for `P n ↔ ∃ m, θ n m` with `θ` bounded (the normal form), the function
  sending `⟪n, m⟫` to `2n + 1` if `m` is the least witness for `n`, and to `2⟪n, m⟫` otherwise,
  is injective, and `P n ↔ 2n + 1 ∈ range f`.

In `ACA₀` every arithmetical predicate is `Δ⁰₁` with parameters, so the `RCA₀` toolkit applies to
arithmetical predicates: `ACA₀.induction`, `ACA₀.least_number`, `ACA₀.bounding`,
`ACA₀.setOf_mem`.

## Main results

* `RangeInj`: the range of every injective function of the model exists.
* `RCA₀.aca_iff_sigma01CA`, `RCA₀.aca_iff_rangeInj`: Simpson, Lemma III.1.3.
* `aca₀_iff_rangeInj`: `ACA₀ = RCA₀ + RangeInj`.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- The range of every injective function of the model exists (Simpson, Lemma III.1.3 (3)). -/
def RangeInj (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ f ∈ 𝔐.funs, Function.Injective f → Set.range f ∈ 𝔐.sets

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- Under `Σ⁰₁` comprehension every arithmetical predicate is `Δ⁰₁` with parameters. -/
theorem deltaDefinable_of_sigma01CA (hCA : Sigma01CA 𝔐) {k : ℕ} {P : (Fin k → 𝔐.N) → Prop}
    (h : 𝔐.Definable .arith P) : 𝔐.DeltaDefinable 1 P := by
  sorry

/-- **Simpson, Lemma III.1.3**, (1) ↔ (2): over `RCA₀`, arithmetical comprehension is
equivalent to `Σ⁰₁` comprehension. -/
theorem aca_iff_sigma01CA : ACA 𝔐 ↔ Sigma01CA 𝔐 := by
  sorry

/-- **Simpson, Lemma III.1.3**, (1) ↔ (3): over `RCA₀`, arithmetical comprehension is
equivalent to the existence of the range of every injective function. -/
theorem aca_iff_rangeInj : ACA 𝔐 ↔ RangeInj 𝔐 := by
  sorry

end RCA₀

/-- `ACA₀` is `RCA₀` plus the existence of ranges of injective functions. -/
theorem aca₀_iff_rangeInj (𝔐 : Model.{u}) : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, RangeInj 𝔐 := by
  sorry

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- In `ACA₀` every arithmetical predicate is `Δ⁰₁` with parameters. -/
theorem deltaDefinable {k : ℕ} {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.Definable .arith P) :
    𝔐.DeltaDefinable 1 P := by
  sorry

/-- Arithmetical comprehension with the side condition found automatically. -/
theorem setOf_mem {P : 𝔐.N → Prop} (hP : 𝔐.DefinablePred .arith P := by rm_definability) :
    {x | P x} ∈ 𝔐.sets := by
  sorry

/-- Arithmetical induction. -/
theorem induction {P : 𝔐.N → Prop} (zero : P 0) (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred .arith P := by rm_definability) : P x := by
  sorry

/-- The arithmetical least number principle. -/
theorem least_number {P : 𝔐.N → Prop} {a : 𝔐.N} (ha : P a)
    (hP : 𝔐.DefinablePred .arith P := by rm_definability) : ∃ x, P x ∧ ∀ y < x, ¬P y := by
  sorry

/-- Arithmetical bounding. -/
theorem bounding {R : 𝔐.N → 𝔐.N → Prop} {a : 𝔐.N} (h : ∀ x < a, ∃ y, R x y)
    (hR : 𝔐.DefinableRel .arith R := by rm_definability) : ∃ b, ∀ x < a, ∃ y < b, R x y := by
  sorry

end ACA₀

end ReverseMath
