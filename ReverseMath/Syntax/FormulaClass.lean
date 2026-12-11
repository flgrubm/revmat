module

public import ReverseMath.Syntax.Rewriting

/-!
# Formula classes as a parameter

`FormulaClass` collects the syntactic classes of
[`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy) in one type, so that comprehension and
induction schemes can be stated for a class `c` ([Simpson2009], Remark I.7.9).

## Main definitions

* `FormulaClass`: `𝚺⁰ s`, `𝚷⁰ s` (arithmetical hierarchy), `arith` (all arithmetical formulas),
  `𝚺¹ s`, `𝚷¹ s` (analytical hierarchy) and `all`, with notation `𝚺⁰ s`, `𝚷⁰ s`, `𝚺¹ s`, `𝚷¹ s`.
* `FormulaClass.Mem c φ`: the formula `φ` is in the class `c`.
* `FormulaClass.ContainsDelta01 c`: `c` contains every `Δ⁰₁` predicate (every class except
  `𝚺⁰ 0` and `𝚷⁰ 0`).

## Main results

* `FormulaClass.Mem.rew`, `FormulaClass.Mem.bmap`, `FormulaClass.Mem.app`: membership is
  preserved by rewriting number variables, renaming bound set variables, and substituting
  bounded formulas for set variables (for classes without set quantifiers).
* `FormulaClass.mem_of_isBounded`: bounded formulas are in every class.

## See also

* [`Model.Definable`](##ReverseMath.Model.Definable): predicates defined by formulas of a class.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder

/-- Classes of `L₂` formulas, used to restrict comprehension and induction schemes. -/
inductive FormulaClass where
  /-- `Σ⁰ₛ` (`Γ = 𝚺`) or `Π⁰ₛ` (`Γ = 𝚷`). -/
  | arithHier (Γ : Polarity) (s : ℕ)
  /-- All arithmetical formulas (no set quantifiers). -/
  | arith
  /-- `Σ¹ₛ` (`Γ = 𝚺`) or `Π¹ₛ` (`Γ = 𝚷`). -/
  | analHier (Γ : Polarity) (s : ℕ)
  /-- All formulas. -/
  | all

namespace FormulaClass

/-- Membership of a formula in a class. -/
def Mem {Ξ ξ : Type*} {N n : ℕ} : FormulaClass → SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n → Prop
  | arithHier Γ s, φ => IsArithHier Γ s φ
  | arith, φ => IsArith φ
  | analHier Γ s, φ => IsAnalHier Γ s φ
  | all, _ => True

@[inherit_doc] notation "𝚺⁰ " s:max => FormulaClass.arithHier 𝚺 s
@[inherit_doc] notation "𝚷⁰ " s:max => FormulaClass.arithHier 𝚷 s
@[inherit_doc] notation "𝚺¹ " s:max => FormulaClass.analHier 𝚺 s
@[inherit_doc] notation "𝚷¹ " s:max => FormulaClass.analHier 𝚷 s

/-- The class is not a level `Σ¹ₛ` or `Π¹ₛ` of the analytical hierarchy. These classes are
preserved by simple rewritings (`Mem.app`). -/
def NotAnalHier (c : FormulaClass) : Prop := ∀ Γ s, c ≠ .analHier Γ s

/-- The classes `Σ⁰ₛ` and `Π⁰ₛ` are not analytical. -/
lemma notAnalHier_arithHier (Γ : Polarity) (s : ℕ) : (arithHier Γ s).NotAnalHier :=
  fun _ _ ↦ nofun

/-- The class of arithmetical formulas is not analytical. -/
lemma notAnalHier_arith : arith.NotAnalHier := fun _ _ ↦ nofun

section Mem

variable {Ξ ξ ξ₁ ξ₂ Ξ₁ Ξ₂ : Type*} {c : FormulaClass}

/-- Bounded formulas belong to every class. -/
lemma mem_of_isBounded {N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : IsBounded φ) : c.Mem φ := by
  cases c with
  | arithHier Γ s => exact .bounded Γ s h
  | arith => exact h.isArith
  | analHier Γ s => exact .arith Γ s h.isArith
  | all => trivial

/-- Rewriting number variables preserves every formula class. -/
lemma Mem.rew {N n₁ n₂ : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ₁ N n₁} (h : c.Mem φ)
    (ω : FirstOrder.Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂) : c.Mem (ω ▹ φ) := by
  cases c with
  | arithHier Γ s => exact IsArithHier.rew h ω
  | arith => exact IsArith.rew h ω
  | analHier Γ s => exact IsAnalHier.rew h ω
  | all => trivial

/-- Renaming bound set variables preserves every formula class. -/
lemma Mem.bmap {N K n : ℕ} {g : Fin N → Fin K} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : c.Mem φ) : c.Mem (SecondOrder.Semiformula.bmap g φ) := by
  cases c with
  | arithHier Γ s => exact IsArithHier.bmap h
  | arith => exact IsArith.bmap h
  | analHier Γ s => exact IsAnalHier.bmap h
  | all => trivial

/-- A simple rewriting (one that substitutes bounded formulas) preserves every formula class
other than the levels of the analytical hierarchy. -/
lemma Mem.app (hc : c.NotAnalHier) {N₁ N₂ n : ℕ}
    {Ω : SecondOrder.Rew ℒₒᵣ Ξ₁ N₁ Ξ₂ N₂ ξ} (hΩ : SimpleRew Ω)
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ₁ ξ N₁ n} (h : c.Mem φ) : c.Mem (Ω.app φ) := by
  cases c with
  | arithHier Γ s => exact IsArithHier.app hΩ h
  | arith => exact IsArith.app hΩ.arithRew h
  | analHier Γ s => exact absurd rfl (hc Γ s)
  | all => trivial

end Mem

/-- The classes containing every `Δ⁰₁` predicate: everything except `Σ⁰₀ = Π⁰₀`. -/
def ContainsDelta01 : FormulaClass → Prop
  | arithHier _ s => 0 < s
  | arith => True
  | analHier _ _ => True
  | all => True

/-- A class `Γ⁰ₛ` contains the `Δ⁰₁` predicates iff `s > 0`. -/
@[simp] lemma containsDelta01_arithHier {Γ : Polarity} {s : ℕ} :
    (arithHier Γ s).ContainsDelta01 ↔ 0 < s := Iff.rfl

/-- The class of arithmetical formulas contains the `Δ⁰₁` predicates. -/
@[simp] lemma containsDelta01_arith : arith.ContainsDelta01 := trivial

/-- The classes `Σ¹ₛ` and `Π¹ₛ` contain the `Δ⁰₁` predicates. -/
@[simp] lemma containsDelta01_analHier {Γ : Polarity} {s : ℕ} :
    (analHier Γ s).ContainsDelta01 := trivial

/-- The class of all formulas contains the `Δ⁰₁` predicates. -/
@[simp] lemma containsDelta01_all : all.ContainsDelta01 := trivial

end FormulaClass

end ReverseMath
