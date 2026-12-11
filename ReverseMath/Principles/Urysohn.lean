module

public import ReverseMath.Metric.LevelSet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Urysohn's lemma

In a complete separable metric space `X`, any two disjoint closed sets `C₀` and `C₁` are separated
by a continuous function `g : X → [0, 1]`: `g(x) = 0` exactly if `x ∈ C₀`, and `g(x) = 1` exactly if
`x ∈ C₁`. This is Urysohn's lemma for these spaces. [`RCA₀`](##ReverseMath.RCA₀) proves it
([Simpson2009], Lemma II.7.3).

A closed set is given by a code of its complement, an open set. So the statement is about two open
sets `U₀` and `U₁`, the complements of `C₀` and `C₁`. That `C₀` and `C₁` are disjoint means that
every point is in `U₀` or in `U₁`.

## The proof

The usual choice for `g(x)` is `d₀ / (d₀ + d₁)`, where `dᵢ` is the distance from `x` to `Cᵢ`. But
`RCA₀` does not prove that these distances exist. The
[depth](##ReverseMath.MetricCode.OpenCode.depth) `hᵢ(x)` of `x` in the open set `Uᵢ` replaces them.
It is a real that is `0` if `x ∈ Cᵢ` and positive otherwise, and it changes by at most `d(x, x')`
from `x` to `x'`. Let

`g = h₀ / (h₀ + h₁)`.

* **Values.** No point is in both `C₀` and `C₁`, so `h₀ + h₁ > 0` everywhere. The quotient is `0`
  iff `h₀(x) = 0`, that is, `x ∈ C₀`. It is `1` iff `h₁(x) = 0`, that is, `x ∈ C₁`.
* **Continuity.** The quotient is the place where the function `q ↦ q · (h₀(x) + h₁(x)) - h₀(x)` of
  the rationals changes its sign from negative to positive. This place is a continuous function of
  `x` by [`ChangesSign.exists_contFun`](##ReverseMath.MetricCode.ChangesSign.exists_contFun).

[Simpson2009] uses the same quotient, but takes for `hᵢ` the sum of an infinite series of functions.

## Main definitions

* `UrysohnLemma`: the statement.

## Main results

* `RCA₀.urysohnLemma`: `RCA₀` proves Urysohn's lemma.

## See also

* [`RCA₀.tietzeExtension`](##ReverseMath.RCA₀.tietzeExtension): the Tietze extension theorem, proved
  with the same method.

## References

* [Simpson2009], §II.7
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

/-- **Urysohn's lemma** for complete separable metric spaces ([Simpson2009], Lemma II.7.3): for
disjoint closed sets `C₀` and `C₁` of `X` there is a continuous function `g : X → [0, 1]` with
`x ∈ C₀ ↔ g(x) = 0` and `x ∈ C₁ ↔ g(x) = 1` for all `x`. The closed sets are the complements of the
open sets `U₀` and `U₁`; they are disjoint iff `U₀` and `U₁` cover `X`. In the formal statement,
`intervalReal (g x)` is the value `g(x)` as a real, and `REq` is equality of reals. -/
def UrysohnLemma (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ (X : MetricCode 𝔐) (U₀ U₁ : OpenCode X), (∀ x, x ∈ U₀ ∨ x ∈ U₁) →
    ∃ g : ContFun X (unitInterval 𝔐), ∀ x,
      (x ∉ U₀ ↔ (intervalReal (g x)).REq 0) ∧ (x ∉ U₁ ↔ (intervalReal (g x)).REq 1)

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐} {U₀ U₁ : OpenCode X}

/-- If `U₀` and `U₁` cover the space, then the sum of the depths `h₀` and `h₁` is positive
everywhere. -/
private lemma depth_add_pos (hU : ∀ x, x ∈ U₀ ∨ x ∈ U₁) (x : X.Point) :
    0 < U₀.depth x + U₁.depth x := by
  rcases hU x with h | h <;> have := OpenCode.mem_iff_depth_pos.1 h
  · linarith [U₁.depth_nonneg x]
  · linarith [U₀.depth_nonneg x]

/-- The function `q ↦ q · (h₀(x) + h₁(x)) - h₀(x)` satisfies the hypotheses of
[`ChangesSign.exists_contFun`](##ReverseMath.MetricCode.ChangesSign.exists_contFun). It is written
as `q · h₁ - (h₀ - q · h₀)`, with differences and rational multiples only, because
[`RealSeq.exists_sub`](##ReverseMath.RealSeq.exists_sub) and
[`RealSeq.exists_ofQ_mul_pair`](##ReverseMath.RealSeq.exists_ofQ_mul_pair) give sequences of
these. -/
private lemma changesSign (hU : ∀ x, x ∈ U₀ ∨ x ∈ U₁) : ChangesSign fun (x : X.Point) q ↦
    RealQuot.ofQ q * U₁.depth x - (U₀.depth x - RealQuot.ofQ q * U₀.depth x) := by
  have hpos := depth_add_pos hU
  have hlt (x : X.Point) {p q : QCode 𝔐.N} (h : p < q) :
      RealQuot.ofQ p * (U₀.depth x + U₁.depth x) < RealQuot.ofQ q * (U₀.depth x + U₁.depth x) :=
    mul_lt_mul_of_pos_right (RealQuot.ofQ_lt_ofQ.2 h) (hpos x)
  exact
    { seq := by
        obtain ⟨y₀, hy₀⟩ := (OpenSeq.const U₀).exists_depthSeq_dense
        obtain ⟨y₁, hy₁⟩ := (OpenSeq.const U₁).exists_depthSeq_dense
        obtain ⟨z₀, hz₀⟩ := y₀.exists_ofQ_mul_pair
        obtain ⟨z₁, hz₁⟩ := y₁.exists_ofQ_mul_pair
        obtain ⟨w, hw⟩ := y₀.exists_sub z₀
        obtain ⟨E, hE⟩ := z₁.exists_sub w
        refine ⟨E, fun a c hc ↦ ?_⟩
        rw [hE, hw, hz₀ _ _ hc, hz₁ _ _ hc, hy₀, hy₁, OpenSeq.row_const, OpenSeq.row_const]
      lipschitz := fun x x' q ↦ by
        have h0 := abs_le.1 (U₀.abs_depth_sub_le x x')
        have h1 := abs_le.1 (U₁.abs_depth_sub_le x x')
        have hd := mk_dist_nonneg x x'
        have key (c : RealQuot 𝔐) {t d : RealQuot 𝔐} (ht : -d ≤ t ∧ t ≤ d) : c * t ≤ |c| * d :=
          (le_abs_self _).trans (by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_le.2 ht) (abs_nonneg _))
        have h2 := key (RealQuot.ofQ q) h0
        have h3 := key (RealQuot.ofQ q) h1
        unfold signSlope
        rw [map_add, map_mul, map_ofNat, RealQuot.ofQ_abs]
        linarith
      mono := fun x p q h ↦ by
        rcases h.eq_or_lt with rfl | h
        · exact le_rfl
        · have := hlt x h
          change _ - _ ≤ _ - _
          linarith
      located := fun x p q h ↦ by
        have := hlt x h
        rcases lt_or_ge (RealQuot.ofQ p * (U₀.depth x + U₁.depth x)) (U₀.depth x) with h' | h'
        · exact .inl (by linarith)
        · exact .inr (by linarith)
      lower := fun x ↦ ⟨-1, by
        rw [map_neg, map_one]
        linarith [U₀.depth_nonneg x, hpos x]⟩
      upper := fun x ↦ ⟨2, by
        rw [map_ofNat]
        linarith [U₁.depth_nonneg x, hpos x]⟩ }

/-- The function `h₀ / (h₀ + h₁)` is continuous, where `hᵢ` is the depth in `Uᵢ`. -/
private lemma exists_contFun_div (hU : ∀ x, x ∈ U₀ ∨ x ∈ U₁) : ∃ F : ContFun X (real 𝔐), ∀ x,
    0 < U₀.depth x + U₁.depth x ∧
      RealQuot.mk (F.re x) = U₀.depth x / (U₀.depth x + U₁.depth x) := by
  obtain ⟨F, hF⟩ := (changesSign hU).exists_contFun
  refine ⟨F, fun x ↦ ?_⟩
  have hpos := depth_add_pos hU x
  refine ⟨hpos, le_antisymm (RealQuot.le_of_forall_lt_ofQ fun q hq ↦ (hF x q).1 ?_)
    (RealQuot.le_of_forall_ofQ_lt fun q hq ↦ (hF x q).2 ?_)⟩
  · rw [div_lt_iff₀ hpos] at hq
    linarith
  · rw [lt_div_iff₀ hpos] at hq
    linarith

/-- **`RCA₀` proves Urysohn's lemma** ([Simpson2009], Lemma II.7.3).

Proof: `g = h₀ / (h₀ + h₁)`, where `hᵢ` is the depth in `Uᵢ`. It is between `0` and `1`, it is `0`
iff `h₀ = 0`, and it is `1` iff `h₁ = 0`. -/
theorem RCA₀.urysohnLemma (𝔐 : Model.{u}) [RCA₀ 𝔐] : UrysohnLemma 𝔐 := by
  intro X U₀ U₁ hU
  obtain ⟨F, hF⟩ := exists_contFun_div hU
  obtain ⟨g, hg⟩ := F.exists_clamp (zero_le_one : (0 : QCode 𝔐.N) ≤ 1)
  refine ⟨g, fun x ↦ ?_⟩
  obtain ⟨hpos, hFx⟩ := hF x
  have h0 := U₀.depth_nonneg x
  have h1 := U₁.depth_nonneg x
  have e : RealQuot.mk (intervalReal (g x)) = U₀.depth x / (U₀.depth x + U₁.depth x) := by
    have h2 := mk_dist_interval (g x) (clampPt zero_le_one (F.re x))
    rw [equiv_iff.1 (hg x), eq_comm, abs_eq_zero, sub_eq_zero, mk_clampPt, hFx, map_zero,
      map_one, min_eq_left ((div_le_one hpos).2 (by linarith)),
      max_eq_right (div_nonneg h0 hpos.le)] at h2
    exact h2
  rw [← RealQuot.mk_eq_mk, ← RealQuot.mk_eq_mk, e, OpenCode.notMem_iff_depth_eq_zero,
    OpenCode.notMem_iff_depth_eq_zero]
  constructor
  · rw [show RealQuot.mk (0 : ModelReal 𝔐) = 0 from rfl, div_eq_zero_iff, or_iff_left hpos.ne']
  · rw [show RealQuot.mk (1 : ModelReal 𝔐) = 1 from rfl, div_eq_one_iff_eq hpos.ne', left_eq_add]

end ReverseMath
