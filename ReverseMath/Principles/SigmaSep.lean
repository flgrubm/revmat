module

public import ReverseMath.Principles.WKL
public import ReverseMath.RCA0.NormalForm

/-!
# `Σ⁰₁` separation

`Σ⁰₁` separation: for disjoint `Σ⁰₁` predicates `P` and `Q`, some set contains every `n` with
`P n` and no `n` with `Q n`. Simpson's Lemma IV.4.4 shows that over `RCA₀` it is equivalent to
weak König's lemma.

* `WKL → Σ⁰₁-Sep`. Write `P n ↔ ∃ m, θ n m` and `Q n ↔ ∃ m, θ' n m` with `θ`, `θ'` bounded (the
  normal form). The binary sequences `σ` with `σ n = 1` whenever `θ n m`, and `σ n = 0` whenever
  `θ' n m`, for `n, m < lh σ`, form an infinite binary tree, and any path separates `P` from `Q`.
* `Σ⁰₁-Sep → WKL`. Fix an infinite binary tree `T`. Say `σ` dies at `n` if no extension of `σ` of
  length `n` is in `T`. Let `A` be the nodes `σ` at which `σ ⁀' 1` dies before `σ ⁀' 0`, and `B`
  the reverse. These are disjoint `Σ⁰₁` sets. Separate them by `X`, and follow `0` at nodes in
  `X` and `1` elsewhere. This path never steps onto a dying node.

## Main definitions and results

* `Sigma01Sep 𝔐`: `Σ⁰₁` separation holds in `𝔐`.
* `WKL₀.sigma01Sep`, `RCA₀.wkl_of_sigma01Sep`, `RCA₀.wkl_iff_sigma01Sep`.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- `Σ⁰₁` separation holds in `𝔐`: disjoint `Σ⁰₁` predicates (with parameters) are separated by a
set of `𝔐`. -/
def Sigma01Sep (𝔐 : Model.{u}) : Prop :=
  ∀ P Q : 𝔐.N → Prop, 𝔐.DefinablePred (𝚺⁰ 1) P → 𝔐.DefinablePred (𝚺⁰ 1) Q →
    (∀ n, P n → ¬Q n) → ∃ X ∈ 𝔐.sets, (∀ n, P n → n ∈ X) ∧ ∀ n, Q n → n ∉ X

variable {𝔐 : Model.{u}}

/-- `WKL₀` proves `Σ⁰₁` separation. -/
theorem WKL₀.sigma01Sep [WKL₀ 𝔐] : Sigma01Sep 𝔐 := by
  sorry

/-- Over `RCA₀`, `Σ⁰₁` separation implies weak König's lemma. -/
theorem RCA₀.wkl_of_sigma01Sep [RCA₀ 𝔐] (h : Sigma01Sep 𝔐) : WKL 𝔐 := by
  sorry

/-- **Simpson, Lemma IV.4.4**: over `RCA₀`, weak König's lemma is equivalent to `Σ⁰₁`
separation. -/
theorem RCA₀.wkl_iff_sigma01Sep [RCA₀ 𝔐] : WKL 𝔐 ↔ Sigma01Sep 𝔐 := by
  sorry

end ReverseMath
