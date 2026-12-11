module

public import ReverseMath.Principles.AnalyticNormalForm
public import ReverseMath.Principles.ATR

/-!
# Pseudohierarchies

A hierarchy along a countable ordering `X` is a set `Y` that iterates an arithmetical operator along
`X`: each column of `Y` is obtained from the columns before it
([`Principles.ATR`](##ReverseMath.Principles.ATR)). Arithmetical transfinite recursion provides
hierarchies along well-orderings, but the definition makes sense for every linear ordering. A
*pseudohierarchy* is a hierarchy along a linear ordering that is not a well-ordering
([Simpson2009], §V.4).

**Why they exist.** Suppose that there is a hierarchy along every well-ordering. The property
"`X` is a linear ordering, and there is a hierarchy along `X`" is `Σ¹₁`, and it holds for all
well-orderings. Since no `Σ¹₁` formula defines the well-orderings, it also holds for some `X` that
is not a well-ordering. The same argument works for hierarchies with an additional `Σ¹₁` property.

**What they are for.** They are a tool for proofs in [`ATR₀`](##ReverseMath.ATR₀). A typical argument iterates an operator until a stage with some
property is reached, for example an empty stage. If no well-ordering is long enough for this, then
there is a pseudohierarchy without such a stage. Its ordering has a descending sequence, and the
stages along this sequence are used to build an object step by step. Simpson proves the perfect set
theorem in this way, and the determinacy of open games ([Simpson2009], Theorem V.4.3 and §V.8).

## Main results

* `ACA₀.exists_not_wo_of_sigma11`: a `Σ¹₁` property of all well-orderings also holds for some linear
  ordering that is not a well-ordering.
* `ACA₀.exists_pseudohierarchy`: if along every well-ordering there is a hierarchy with a `Σ¹₁`
  property, then there is a pseudohierarchy with this property ([Simpson2009], Lemma V.4.12).

## See also

* [`Principles.AnalyticNormalForm`](##ReverseMath.Principles.AnalyticNormalForm): the theorem that
  "`X` is a well-ordering" is not `Σ¹₁`.
* [`Principles.ATR`](##ReverseMath.Principles.ATR): hierarchies along well-orderings.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open Model

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- **A `Σ¹₁` property of all well-orderings also holds for some linear ordering that is not a
well-ordering.** Otherwise the `Σ¹₁` formula "`X` is a linear ordering with the property" would
define the well-orderings, which is impossible
([`not_sigma11_wo`](##ReverseMath.ACA₀.not_sigma11_wo)). -/
theorem exists_not_wo_of_sigma11 {Φ : Set 𝔐.N → Prop}
    (hΦ : 𝔐.UDefinable (𝚺¹ 1) (k := 0) fun X _ ↦ Φ X) (h : ∀ X ∈ 𝔐.sets, WO X → Φ X) :
    ∃ X ∈ 𝔐.sets, LO X ∧ ¬WO X ∧ Φ X := by
  by_contra! hne
  refine not_sigma11_wo (𝔐 := 𝔐) (Φ := fun X ↦ LO X ∧ Φ X) ?_ fun X hX ↦
    ⟨fun ⟨hlo, hΦ⟩ ↦ by_contra fun hwo ↦ hne X hX hlo hwo hΦ, fun hwo ↦ ⟨hwo.lo, h X hX hwo⟩⟩
  have := lo_definableFamily (𝔐 := 𝔐)
  rm_definability

/-- **Existence of pseudohierarchies** ([Simpson2009], Lemma V.4.12): let `Θ` be an arithmetical
operator and `Φ` a `Σ¹₁` property. If along every well-ordering `X` there is a hierarchy `Y` for `Θ`
with `Φ X Y`, then there are also a linear ordering `X` that is not a well-ordering and a hierarchy
`Y` for `Θ` along `X` with `Φ X Y`. -/
theorem exists_pseudohierarchy {Θ : Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.UDefinablePred .arith Θ)
    {Φ : Set 𝔐.N → Set 𝔐.N → Prop}
    (hΦ : 𝔐.DefinableFamily (𝚺¹ 1) (m := 2) (k := 0) fun V _ ↦ Φ (V 0) (V 1))
    (h : ∀ X ∈ 𝔐.sets, WO X → ∃ Y ∈ 𝔐.sets, IsHierarchy Θ X Y ∧ Φ X Y) :
    ∃ X ∈ 𝔐.sets, ∃ Y ∈ 𝔐.sets, LO X ∧ ¬WO X ∧ IsHierarchy Θ X Y ∧ Φ X Y := by
  obtain ⟨X, hX, hlo, hwo, Y, hY, hh⟩ := exists_not_wo_of_sigma11
    (Φ := fun X ↦ ∃ Y ∈ 𝔐.sets, IsHierarchy Θ X Y ∧ Φ X Y) (by rm_definability) h
  exact ⟨X, hX, Y, hY, hlo, hwo, hh⟩

end ACA₀

end ReverseMath
