module

public import ReverseMath.Numbers.Rat

/-!
# Definability of the rational codes

The code-level operations and relations on the rational codes of
[`Numbers.Rat`](##ReverseMath.Numbers.Rat) are bounded and `Σ⁰₀`, so the tactic
[`rm_definability`](##ReverseMath.Meta.Definability) handles formulas that mention them.

## Main results

* `qAdd_definable` and its siblings: the code-level relations and operations are `Σ⁰₀`
  (`qInvPow2` is not: `2 ^ k` is not bounded by a polynomial in `k`; it is `Σ⁰₁`).
* `qAdd_bounded` and its siblings: the code-level operations are bounded by a term.
* `Model.DefinableFn.qAdd`, `Model.Definable.qLt`, …: rules of `rm_definability` for the
  code-level atoms, tagged `@[rm_definability]`.

## Implementation notes

* The rules build on the rules for the integer codes of [`Numbers.Int`](##ReverseMath.Numbers.Int).
* `qInvPow2` uses exponentiation, so it is `Σ⁰₁` (not bounded) in `k`.

## See also

* [`Numbers.Rat`](##ReverseMath.Numbers.Rat): the rational codes.

## References

* [Simpson2009], §II.4
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus FFL.FirstOrder.Bounding

/-! ### Definability -/

section Definability

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The code `⟪z, 1⟫` is bounded. -/
instance qOfZ_bounded : Bounded₁ (qOfZ : V → V) :=
  bounded_pair (Bounded.var 0) (bounded_zNat (Bounded.const 1))

/-- `+` is bounded. -/
instance qAdd_bounded : Bounded₂ (qAdd : V → V → V) :=
  bounded_pair
    (bounded_zAdd
      (bounded_zMul (bounded_pi₁ (Bounded.var 0)) (bounded_pi₂ (Bounded.var 1)))
      (bounded_zMul (bounded_pi₁ (Bounded.var 1)) (bounded_pi₂ (Bounded.var 0))))
    (bounded_zMul (bounded_pi₂ (Bounded.var 0)) (bounded_pi₂ (Bounded.var 1)))

/-- `-` is bounded. -/
instance qNeg_bounded : Bounded₁ (qNeg : V → V) :=
  bounded_pair (bounded_zNeg (bounded_pi₁ (Bounded.var 0))) (bounded_pi₂ (Bounded.var 0))

/-- `·` is bounded. -/
instance qMul_bounded : Bounded₂ (qMul : V → V → V) :=
  bounded_pair (bounded_zMul (bounded_pi₁ (Bounded.var 0)) (bounded_pi₁ (Bounded.var 1)))
    (bounded_zMul (bounded_pi₂ (Bounded.var 0)) (bounded_pi₂ (Bounded.var 1)))

/-- `|·|` on codes is bounded. -/
instance qAbs_bounded : Bounded₁ (qAbs : V → V) :=
  bounded_pair (bounded_zAbs (bounded_pi₁ (Bounded.var 0))) (bounded_pi₂ (Bounded.var 0))

/-- `⁻¹` on codes is bounded: it is at most the sum of the three cases. -/
instance qInv_bounded : Bounded₁ (qInv : V → V) := by
  have h₁ : Bounded fun v : Fin 1 → V ↦ ⟪π₂ (v 0), π₁ (v 0)⟫ :=
    bounded_pair (bounded_pi₂ (Bounded.var 0)) (bounded_pi₁ (Bounded.var 0))
  have h₂ : Bounded fun v : Fin 1 → V ↦ ⟪zNeg (π₂ (v 0)), zNeg (π₁ (v 0))⟫ :=
    bounded_pair (bounded_zNeg (bounded_pi₂ (Bounded.var 0)))
      (bounded_zNeg (bounded_pi₁ (Bounded.var 0)))
  have h₃ : Bounded fun _ : Fin 1 → V ↦ qOfZ (zNat (0 : V)) := Bounded.const _
  obtain ⟨t, ht⟩ := bounded_add (bounded_add h₁ h₂) h₃
  refine ⟨t, fun v ↦ le_trans ?_ (ht v)⟩
  unfold qInv
  split_ifs
  · exact le_self_add.trans le_self_add
  · exact le_add_self.trans le_self_add
  · exact le_add_self

/-- Validity of a rational code is `Σ⁰₀` (bounded). -/
instance qValid_definable : 𝚺ᴬ₀-Predicate (qValid : V → Prop) := by
  unfold qValid; definability

/-- `=ℚ` is `Σ⁰₀` in the codes. -/
instance qEq_definable : 𝚺ᴬ₀-Relation (qEq : V → V → Prop) := by
  unfold qEq; definability

/-- `<ℚ` is `Σ⁰₀` in the codes. -/
instance qLt_definable : 𝚺ᴬ₀-Relation (qLt : V → V → Prop) := by
  unfold qLt; definability

/-- `≤ℚ` is `Σ⁰₀` in the codes. -/
instance qLe_definable : 𝚺ᴬ₀-Relation (qLe : V → V → Prop) := by
  unfold qLe; definability

/-- `z ↦ ⟪z, 1⟫` is `Σ⁰₀` in the codes. -/
instance qOfZ_definable : 𝚺ᴬ₀-Function₁ (qOfZ : V → V) := by
  unfold qOfZ; definability

/-- `+` is `Σ⁰₀` in the codes. -/
instance qAdd_definable : 𝚺ᴬ₀-Function₂ (qAdd : V → V → V) := by
  unfold qAdd; definability

/-- `-` is `Σ⁰₀` in the codes. -/
instance qNeg_definable : 𝚺ᴬ₀-Function₁ (qNeg : V → V) := by
  unfold qNeg; definability

/-- Binary `-` is `Σ⁰₀` in the codes. -/
instance qSub_definable : 𝚺ᴬ₀-Function₂ (qSub : V → V → V) := by
  unfold qSub; definability

/-- `·` is `Σ⁰₀` in the codes. -/
instance qMul_definable : 𝚺ᴬ₀-Function₂ (qMul : V → V → V) := by
  unfold qMul; definability

/-- `|·|` on codes is `Σ⁰₀`. -/
instance qAbs_definable : 𝚺ᴬ₀-Function₁ (qAbs : V → V) := by
  unfold qAbs; definability

/-- `⁻¹` on codes is `Σ⁰₀`: its graph is a bounded formula. -/
instance qInv_definable : 𝚺ᴬ₀-Function₁ (qInv : V → V) := by
  have : 𝚺ᴬ₀-Relation fun y x : V ↦
      (zLt (zNat 0) (π₁ x) ∧ y = ⟪π₂ x, π₁ x⟫) ∨
      (¬zLt (zNat 0) (π₁ x) ∧ zLt (π₁ x) (zNat 0) ∧ y = ⟪zNeg (π₂ x), zNeg (π₁ x)⟫) ∨
      (¬zLt (zNat 0) (π₁ x) ∧ ¬zLt (π₁ x) (zNat 0) ∧ y = qOfZ (zNat 0)) := by
    definability
  refine this.of_iff fun v ↦ ?_
  by_cases h₁ : zLt (zNat 0) (π₁ (v 1)) <;> by_cases h₂ : zLt (π₁ (v 1)) (zNat 0) <;>
    simp [qInv, h₁, h₂]

end Definability

/-! ### Rules for `rm_definability`

The code-level atoms are definable functions and `Δ⁰₁` predicates of the model, built from the
rules for the integer codes ([`Numbers.Int`](##ReverseMath.Numbers.Int)). `qInvPow2` uses
exponentiation, so it is `Σ⁰₁` (not bounded) in `k`. -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {k : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N}

namespace DefinableFn

/-- The code `⟪z, 1⟫` of a definable integer code is definable. -/
lemma qOfZ (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.qOfZ (f v) :=
  pair hf (zNat (const 1))

/-- `+` of definable codes is definable. -/
lemma qAdd (hf : DefinableFn f) (hg : DefinableFn g) :
    DefinableFn fun v ↦ ReverseMath.qAdd (f v) (g v) :=
  pair (zAdd (zMul (pi₁ hf) (pi₂ hg)) (zMul (pi₁ hg) (pi₂ hf))) (zMul (pi₂ hf) (pi₂ hg))

/-- `-` of a definable code is definable. -/
lemma qNeg (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.qNeg (f v) :=
  pair (zNeg (pi₁ hf)) (pi₂ hf)

/-- Binary `-` of definable codes is definable. -/
lemma qSub (hf : DefinableFn f) (hg : DefinableFn g) :
    DefinableFn fun v ↦ ReverseMath.qSub (f v) (g v) :=
  qAdd hf (qNeg hg)

/-- `·` of definable codes is definable. -/
lemma qMul (hf : DefinableFn f) (hg : DefinableFn g) :
    DefinableFn fun v ↦ ReverseMath.qMul (f v) (g v) :=
  pair (zMul (pi₁ hf) (pi₁ hg)) (zMul (pi₂ hf) (pi₂ hg))

/-- `|·|` of a definable code is definable. -/
lemma qAbs (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.qAbs (f v) :=
  pair (zAbs (pi₁ hf)) (pi₂ hf)

/-- `⁻¹` of a definable code is definable (two case distinctions). -/
lemma qInv (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.qInv (f v) := by
  have hz : DefinableFn fun _ : Fin k → 𝔐.N ↦ ReverseMath.zNat (0 : 𝔐.N) := const _
  have hP₁ : 𝔐.DeltaDefinable 1 fun v ↦ ReverseMath.zLt (ReverseMath.zNat 0) (π₁ (f v)) :=
    ⟨Definable.zLt (by simp) hz (pi₁ hf), Definable.zLt (by simp) hz (pi₁ hf)⟩
  have hP₂ : 𝔐.DeltaDefinable 1 fun v ↦ ReverseMath.zLt (π₁ (f v)) (ReverseMath.zNat 0) :=
    ⟨Definable.zLt (by simp) (pi₁ hf) hz, Definable.zLt (by simp) (pi₁ hf) hz⟩
  classical
  unfold ReverseMath.qInv
  exact ite hP₁ (pair (pi₂ hf) (pi₁ hf))
    (ite hP₂ (pair (zNeg (pi₂ hf)) (zNeg (pi₁ hf))) (const _))

/-- `⟪1, 2 ^ k⟫` for a definable `k` is definable. -/
lemma qInvPow2 (hf : DefinableFn f) : DefinableFn fun v ↦ ReverseMath.qInvPow2 (f v) :=
  pair (zNat (const 1)) (zNat (exponential hf))

end DefinableFn

namespace Definable

variable {c : FormulaClass}

/-- Validity of a definable code. -/
lemma qValid (hc : c.ContainsDelta01) (hf : DefinableFn f) :
    𝔐.Definable c fun v ↦ ReverseMath.qValid (f v) :=
  zLt hc (DefinableFn.zNat (DefinableFn.const 0)) (DefinableFn.pi₂ hf)

/-- `=ℚ` of definable codes. -/
lemma qEq (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ ReverseMath.qEq (f v) (g v) :=
  zEq hc (DefinableFn.zMul (DefinableFn.pi₁ hf) (DefinableFn.pi₂ hg))
    (DefinableFn.zMul (DefinableFn.pi₁ hg) (DefinableFn.pi₂ hf))

/-- `<ℚ` of definable codes. -/
lemma qLt (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ ReverseMath.qLt (f v) (g v) :=
  zLt hc (DefinableFn.zMul (DefinableFn.pi₁ hf) (DefinableFn.pi₂ hg))
    (DefinableFn.zMul (DefinableFn.pi₁ hg) (DefinableFn.pi₂ hf))

/-- `≤ℚ` of definable codes. -/
lemma qLe (hc : c.ContainsDelta01) (hf : DefinableFn f) (hg : DefinableFn g) :
    𝔐.Definable c fun v ↦ ReverseMath.qLe (f v) (g v) :=
  zLe hc (DefinableFn.zMul (DefinableFn.pi₁ hf) (DefinableFn.pi₂ hg))
    (DefinableFn.zMul (DefinableFn.pi₁ hg) (DefinableFn.pi₂ hf))

end Definable

end Model

attribute [rm_definability]
  Model.DefinableFn.qOfZ Model.DefinableFn.qAdd Model.DefinableFn.qNeg Model.DefinableFn.qSub
  Model.DefinableFn.qMul
  Model.DefinableFn.qAbs Model.DefinableFn.qInv Model.DefinableFn.qInvPow2
  Model.Definable.qValid Model.Definable.qEq Model.Definable.qLt Model.Definable.qLe

end ReverseMath
