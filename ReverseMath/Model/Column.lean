module

public import ReverseMath.Model.Basic
public import Foundation.FirstOrder.Arithmetic.HFS

/-!
# Columns of a set

A set `Y` of a model codes a sequence of sets, its *columns* `Yⱼ = {n | ⟪j, n⟫ ∈ Y}`, with
Foundation's pairing `⟪j, n⟫`. Hierarchies ([`ATR`](##ReverseMath.ATR)), choice
([`Sigma1AC`](##ReverseMath.Sigma1AC)) and Ramsey-type principles
([`COH`](##ReverseMath.COH)) quantify over such sequences.

## Main definitions

* `Model.column Y j`: the column `Yⱼ`.
* `Model.colsBelow r Y j`: Simpson's `Yʲ` ([Simpson2009], §V.2), the part of `Y` made of the
  columns `Yᵢ` with `r i j`, for a relation `r` (an ordering `<_X` in a hierarchy).
* `Model.colsLT Y n`: the part `Yⁿ` of `Y` made of the columns `Yᵢ` with `i < n`, as used by
  dependent choice.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {r : 𝔐.N → 𝔐.N → Prop} {Y Y' : Set 𝔐.N}
  {i j n p : 𝔐.N}

/-- The column `Yⱼ = {n | ⟪j, n⟫ ∈ Y}` of `Y`. -/
def column (Y : Set 𝔐.N) (j : 𝔐.N) : Set 𝔐.N := {n | ⟪j, n⟫ ∈ Y}

/-- Simpson's `Yʲ`: the part of `Y` made of the columns `Yᵢ` with `r i j`. -/
def colsBelow (r : 𝔐.N → 𝔐.N → Prop) (Y : Set 𝔐.N) (j : 𝔐.N) : Set 𝔐.N :=
  {p | r (π₁ p) j ∧ p ∈ Y}

/-- The part `Yⁿ` of `Y` made of the columns `Yᵢ` with `i < n`. -/
abbrev colsLT (Y : Set 𝔐.N) (n : 𝔐.N) : Set 𝔐.N := colsBelow (· < ·) Y n

/-- Membership in the column: `n ∈ Yⱼ` iff `⟪j, n⟫ ∈ Y`. -/
@[simp] lemma mem_column : n ∈ column Y j ↔ ⟪j, n⟫ ∈ Y := Iff.rfl

/-- Membership in the part below `j`: `p ∈ Yʲ` iff `r (π₁ p) j` and `p ∈ Y`. -/
lemma mem_colsBelow : p ∈ colsBelow r Y j ↔ r (π₁ p) j ∧ p ∈ Y := Iff.rfl

/-- A pair `⟪i, n⟫` lies in `Yʲ` iff `r i j` and `⟪i, n⟫ ∈ Y`. -/
@[simp] lemma pair_mem_colsBelow : ⟪i, n⟫ ∈ colsBelow r Y j ↔ r i j ∧ ⟪i, n⟫ ∈ Y := by
  simp [mem_colsBelow]

/-- The part below `j` depends only on the columns below `j`. -/
lemma colsBelow_congr (h : ∀ i, r i j → ∀ n, ⟪i, n⟫ ∈ Y ↔ ⟪i, n⟫ ∈ Y') :
    colsBelow r Y j = colsBelow r Y' j := by
  ext p
  rw [← pair_unpair p, pair_mem_colsBelow, pair_mem_colsBelow]
  exact and_congr_right fun hp ↦ h _ hp _

/-- `⟪i, n⟫ ∈ Yʲ` iff `i < j` and `⟪i, n⟫ ∈ Y`. -/
lemma pair_mem_colsLT : ⟪i, n⟫ ∈ colsLT Y j ↔ i < j ∧ ⟪i, n⟫ ∈ Y :=
  pair_mem_colsBelow

end Model

end ReverseMath
