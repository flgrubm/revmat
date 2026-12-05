module

public import Foundation.SecondOrder.Syntax.Formula
public import Foundation.FirstOrder.Syntax.Classical.Coding
public import Mathlib.Basic.Countable.Basic

/-!
# Countability of second-order formulas

Foundation's second-order formulas over a countable language, with countably many free set and
number variables, form a countable type. Constructions that enumerate formulas, such as meeting
one requirement per formula in a forcing argument, need this.

## Main results

* `FFL.SecondOrder.Semiformula.countable`: the instance `Countable (Semiformula L Ξ ξ N n)`.

## Implementation notes

The instance is built from an injection into `ℕ`, as Mathlib's `Countable` deriving handler would
build it; the handler does not apply here, because it cannot take the countability of the
language as a hypothesis.

## See also

* [`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy): the classes of these formulas.
-/

@[expose] public section

namespace FFL.SecondOrder.Semiformula

open FirstOrder

variable {L : Language} [L.Encodable] {Ξ ξ : Type*} [Countable Ξ] [Countable ξ]

/-- An injection of a countable type into `ℕ`. -/
private noncomputable def enc {α : Type*} [Countable α] : α → ℕ :=
  (Countable.exists_injective_nat α).choose

private lemma enc_inj {α : Type*} [Countable α] {a b : α} : enc a = enc b ↔ a = b :=
  (Countable.exists_injective_nat α).choose_spec.eq_iff

/-- A code of a formula: the constructor's index, paired with the codes of its arguments. -/
private noncomputable def toNat : {N n : ℕ} → Semiformula L Ξ ξ N n → ℕ
  | _, n, .rel (arity := k) R v =>
    Nat.pair 0 (enc (⟨k, R, v⟩ : Σ k, L.Rel k × (Fin k → Semiterm L ξ n)))
  | _, n, .nrel (arity := k) R v =>
    Nat.pair 1 (enc (⟨k, R, v⟩ : Σ k, L.Rel k × (Fin k → Semiterm L ξ n)))
  | _, _, .bvar X t => Nat.pair 2 (enc (X, t))
  | _, _, .nbvar X t => Nat.pair 3 (enc (X, t))
  | _, _, .fvar X t => Nat.pair 4 (enc (X, t))
  | _, _, .nfvar X t => Nat.pair 5 (enc (X, t))
  | _, _, .verum => Nat.pair 6 0
  | _, _, .falsum => Nat.pair 7 0
  | _, _, .and φ ψ => Nat.pair 8 (Nat.pair (toNat φ) (toNat ψ))
  | _, _, .or φ ψ => Nat.pair 9 (Nat.pair (toNat φ) (toNat ψ))
  | _, _, .all₁ φ => Nat.pair 10 (toNat φ)
  | _, _, .exs₁ φ => Nat.pair 11 (toNat φ)
  | _, _, .all₂ φ => Nat.pair 12 (toNat φ)
  | _, _, .exs₂ φ => Nat.pair 13 (toNat φ)

private lemma toNat_injective {N n : ℕ} :
    Function.Injective (toNat : Semiformula L Ξ ξ N n → ℕ) := by
  intro φ ψ h
  induction φ with
  | rel R v | nrel R v =>
    cases ψ <;> simp only [toNat, Nat.pair_eq_pair, enc_inj] at h <;>
      first
      | omega
      | (obtain ⟨-, h⟩ := h; cases h; rfl)
  | bvar X t | nbvar X t | fvar X t | nfvar X t =>
    cases ψ <;> simp only [toNat, Nat.pair_eq_pair, enc_inj, Prod.mk.injEq] at h <;>
      first
      | omega
      | (obtain ⟨-, rfl, rfl⟩ := h; rfl)
  | verum | falsum =>
    cases ψ <;> simp only [toNat, Nat.pair_eq_pair] at h <;> first | omega | rfl
  | and φ₁ φ₂ ih₁ ih₂ | or φ₁ φ₂ ih₁ ih₂ =>
    cases ψ <;> simp only [toNat, Nat.pair_eq_pair] at h <;>
      first
      | omega
      | (obtain ⟨-, h₁, h₂⟩ := h; rw [ih₁ h₁, ih₂ h₂])
  | all₁ φ ih | exs₁ φ ih | all₂ φ ih | exs₂ φ ih =>
    cases ψ <;> simp only [toNat, Nat.pair_eq_pair] at h <;>
      first
      | omega
      | (obtain ⟨-, h⟩ := h; rw [ih h])

/-- Second-order formulas over a countable language with countable variable types are countable. -/
instance countable {N n : ℕ} : Countable (Semiformula L Ξ ξ N n) :=
  ⟨⟨toNat, toNat_injective⟩⟩

end FFL.SecondOrder.Semiformula
