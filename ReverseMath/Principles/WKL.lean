module

public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.Trees

/-!
# Weak König's Lemma and `WKL₀`

Weak König's Lemma, `WKL`: every infinite binary tree has a path. The system `WKL₀` is
[`RCA₀`](##ReverseMath.RCA₀) plus `WKL` ([Simpson2009], §I.10 and Chapter IV). Trees, paths and
the notation for finite sequences are in [`Principles.Trees`](##ReverseMath.Principles.Trees).

## Main definitions

* `WKL`: Weak König's Lemma holds in the model.
* `WKL₀`: models of `WKL₀`, with `wkl₀_iff`.

## Main results

* `ACA₀.wkl`: [`ACA₀`](##ReverseMath.ACA₀) proves `WKL` ([Simpson2009], Theorem III.7.2, for binary
  trees): the extendible nodes and the leftmost path through them are arithmetical, so the latter
  exists by arithmetical comprehension, and arithmetical induction shows that it is a path.
* `WKL₀` holds in the full ω-model ([`OmegaModel.Full`](##ReverseMath.OmegaModel.Full)).

## Implementation notes

Paths are sets rather than functions `ℕ → 2` as in Simpson. Over `RCA₀` the versions are
equivalent: [`Principles.TreePaths`](##ReverseMath.Principles.TreePaths) defines `WKLFun`, with
function paths, and proves `WKL ↔ WKLFun`
([`RCA₀.wkl_iff_wklFun`](##ReverseMath.RCA₀.wkl_iff_wklFun)).

## See also

* [`Principles.SigmaSep`](##ReverseMath.Principles.SigmaSep): `Σ⁰₁` separation, equivalent to
  `WKL` over `RCA₀` ([Simpson2009], Lemma IV.4.4).
* [`Principles.KL`](##ReverseMath.Principles.KL): König's lemma for finitely branching trees,
  equivalent to `ACA₀`.
* [`OmegaModel.Separation`](##ReverseMath.OmegaModel.Separation): the computable sets are not a
  model of `WKL₀`, so `RCA₀` does not prove `WKL`.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ### Weak König's Lemma and `WKL₀` -/

/-- Weak König's Lemma holds in `𝔐`: every infinite binary tree of `𝔐` has a path in `𝔐`. -/
def WKL (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ T ∈ 𝔐.sets, IsBinaryTree T → IsInfinite T → ∃ X ∈ 𝔐.sets, IsPath T X

/-- `𝔐` is a model of `WKL₀`: `RCA₀` and Weak König's Lemma. -/
class WKL₀ (𝔐 : Model.{u}) : Prop extends RCA₀ 𝔐 where
  /-- Weak König's Lemma holds in `𝔐`. -/
  wkl : WKL 𝔐

/-- `WKL₀ = RCA₀ + WKL`. The statement of `WKL` uses the `𝗜𝚺₁` structure of the first-order part
given by `RCA₀`, so the conjunction is dependent. -/
lemma wkl₀_iff (𝔐 : Model.{u}) : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, WKL 𝔐 :=
  ⟨fun h ↦ ⟨h.toRCA₀, h.wkl⟩, fun ⟨h₁, h₂⟩ ↦ { h₁ with wkl := h₂ }⟩

/-- A model of `RCA₀` is a model of `WKL₀` iff Weak König's Lemma holds in it. -/
lemma wkl₀_iff_of_rca₀ (𝔐 : Model.{u}) [RCA₀ 𝔐] : WKL₀ 𝔐 ↔ WKL 𝔐 :=
  ⟨fun h ↦ h.wkl, fun h ↦ { wkl := h }⟩

/-! ### `ACA₀` proves Weak König's Lemma -/

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- `ACA₀` proves Weak König's Lemma ([Simpson2009], Theorem III.7.2, for binary trees): the
leftmost path through the extendible nodes of an infinite binary tree is arithmetical in the
tree. -/
theorem wkl : WKL 𝔐 := by
  intro T hT hBT hinf
  refine ⟨leftmostPath T, ACA₀.arith_comprehension _ ?_,
    isPath_leftmostPath hBT fun n ↦ ?_⟩
  · simp only [Extendible, IsLeftmost]
    rm_definability
  refine ACA₀.induction (P := fun n ↦ ∃ s, Extendible T s ∧ lh s = n ∧ IsLeftmost T s)
    ⟨∅, hBT.extendible_empty hinf, lh_empty, isLeftmost_empty⟩ (fun n ih ↦ ?_) n
    (by simp only [Extendible, IsLeftmost]; rm_definability)
  obtain ⟨s, hs, hsl, hsL⟩ := ih
  obtain ⟨s', hs', hsl', hsL'⟩ := exists_leftmost_succ hBT hs hsL
  exact ⟨s', hs', hsl'.trans (congrArg (· + 1) hsl), hsL'⟩

/-- Every model of `ACA₀` is a model of `WKL₀`. -/
instance (priority := 100) toWKL₀ : WKL₀ 𝔐 where
  wkl := wkl

end ACA₀

end ReverseMath
