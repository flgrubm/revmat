module

public import ReverseMath.RCA0.Functions

/-!
# The `Σ⁰₁` normal form

This library's arithmetical hierarchy allows bounded quantifiers anywhere
(`Syntax/Hierarchy.lean`). Simpson's strict `Σ⁰₁` formulas are `∃ m, θ` with `θ` bounded. In a
model of `RCA₀` the two agree, with parameters: every `Σ⁰₁` predicate in the generalized sense
is `∃ m, θ` for a bounded `θ`. The proof is an induction on the formula. Pairing contracts
blocks of existential quantifiers, and `Σ⁰₁` bounding (`RCA₀.bounding`) moves a bounded
universal quantifier inside an existential one.

The normal form shows that `RCA₀` has the same models in both conventions. Simpson's `RCA₀`,
with strict classes throughout, is `StrictRCA₀`, and `rca₀_iff_strictRCA₀` proves the
equivalence.

## Main results

* `RCA₀.sigma01_normalForm`, `RCA₀.pi01_normalForm`: the normal forms.
* `Model.StrictSigma01`, `StrictRCA₀`: Simpson's strict `Σ⁰₁` and his `RCA₀`.
* `rca₀_iff_strictRCA₀`: the two definitions of `RCA₀` have the same models.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {k : ℕ}

/-- **`Σ⁰₁` normal form.** In a model of `RCA₀`, a `Σ⁰₁` predicate (bounded quantifiers allowed
anywhere) is `∃ m, θ` for a bounded `θ`: it is `Σ⁰₁` in Simpson's strict sense. -/
theorem sigma01_normalForm {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.Definable (𝚺⁰ 1) P) :
    ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚺⁰ 0) θ ∧ ∀ v, P v ↔ ∃ m, θ (m :> v) := by
  sorry

/-- **`Π⁰₁` normal form**, dually. -/
theorem pi01_normalForm {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.Definable (𝚷⁰ 1) P) :
    ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚷⁰ 0) θ ∧ ∀ v, P v ↔ ∀ m, θ (m :> v) := by
  sorry

/-- The normal form for a unary predicate. -/
theorem sigma01_normalForm₁ {P : 𝔐.N → Prop} (h : 𝔐.DefinablePred (𝚺⁰ 1) P) :
    ∃ θ : 𝔐.N → 𝔐.N → Prop, 𝔐.DefinableRel (𝚺⁰ 0) θ ∧ ∀ n, P n ↔ ∃ m, θ n m := by
  sorry

end RCA₀

namespace Model

variable (𝔐 : Model.{u})

/-- `P` is `Σ⁰₁` in Simpson's strict sense: `∃ m, θ` for a bounded `θ` with parameters. -/
def StrictSigma01 {k : ℕ} (P : (Fin k → 𝔐.N) → Prop) : Prop :=
  ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚺⁰ 0) θ ∧ ∀ v, P v ↔ ∃ m, θ (m :> v)

/-- `P` is `Π⁰₁` in Simpson's strict sense: `∀ m, θ` for a bounded `θ` with parameters. -/
def StrictPi01 {k : ℕ} (P : (Fin k → 𝔐.N) → Prop) : Prop :=
  ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚷⁰ 0) θ ∧ ∀ v, P v ↔ ∀ m, θ (m :> v)

end Model

/-- Simpson's `RCA₀` (Definition II.1.5), with his strict formula classes: induction for strict
`Σ⁰₁` predicates and comprehension for predicates both strict `Σ⁰₁` and strict `Π⁰₁`. The
basic axioms are Foundation's `𝗣𝗔⁻`, as for `RCA₀`. -/
class StrictRCA₀ (𝔐 : Model.{u}) : Prop where
  basic : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻
  sigma01_induction : ∀ P : 𝔐.N → Prop, 𝔐.StrictSigma01 (k := 1) (fun v ↦ P (v 0)) →
    P 0 → (∀ x, P x → P (x + 1)) → ∀ x, P x
  delta01_comprehension : ∀ P : 𝔐.N → Prop, 𝔐.StrictSigma01 (k := 1) (fun v ↦ P (v 0)) →
    𝔐.StrictPi01 (k := 1) (fun v ↦ P (v 0)) → {x | P x} ∈ 𝔐.sets

/-- The library's `RCA₀` (generalized hierarchy) and Simpson's (strict hierarchy) have the
same models. -/
theorem rca₀_iff_strictRCA₀ (𝔐 : Model.{u}) : RCA₀ 𝔐 ↔ StrictRCA₀ 𝔐 := by
  sorry

end ReverseMath
