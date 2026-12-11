module

public import ReverseMath.Principles.Urysohn
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# Extending a continuous function up to an error

Let `C` be a closed set of a complete separable metric space `X`, and let `f : C → [-1, 1]` be
continuous. Then there is a continuous function `g : X → [-1/3, 1/3]` with `|f(x) - g(x)| ≤ 2/3` for
all `x ∈ C`. [`RCA₀`](##ReverseMath.RCA₀) proves this ([Simpson2009], Lemma II.7.4).

The usual proof of the Tietze extension theorem, also that of [Simpson2009], repeats this lemma. The
rest `f - g` has values in `[-2/3, 2/3]` on `C`, so the lemma, scaled by `2/3`, approximates it by a
second function with an error of at most `(2/3)²`, and so on. The sum of all these functions is an
extension of `f`. This library does not use the lemma for that: its proof of
[`RCA₀.tietzeExtension`](##ReverseMath.RCA₀.tietzeExtension) defines the extension in one step.

## The proof

The sets `C₀ = {x ∈ C | f(x) ≤ -1/3}` and `C₁ = {x ∈ C | f(x) ≥ 1/3}` are closed and disjoint.
Urysohn's lemma gives a continuous function `h : X → [0, 1]` that is `0` on `C₀` and `1` on `C₁`.
Let `g = (2h - 1) / 3`, a function with values in `[-1/3, 1/3]`.

* On `C₀`, `g` is `-1/3` and `f` is between `-1` and `-1/3`.
* On `C₁`, `g` is `1/3` and `f` is between `1/3` and `1`.
* At the other points of `C`, both `f` and `g` are between `-1/3` and `1/3`.

In each case `f` and `g` differ by at most `2/3`.

## Main definitions

* `ApproximateExtension`: the statement.

## Main results

* `RCA₀.approximateExtension`: `RCA₀` proves the lemma.

## See also

* [`RCA₀.urysohnLemma`](##ReverseMath.RCA₀.urysohnLemma): Urysohn's lemma.
* [`RCA₀.tietzeExtension`](##ReverseMath.RCA₀.tietzeExtension): the Tietze extension theorem, proved
  without this lemma.

## References

* [Simpson2009], §II.7
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

/-- **Extension up to an error** ([Simpson2009], Lemma II.7.4): for every continuous function
`f : C → [-1, 1]` on a closed set `C` of `X` there is a continuous function `g : X → [-1/3, 1/3]`
with `|f(x) - g(x)| ≤ 2/3` for all `x ∈ C`. The closed set is the complement of the open set `U`,
and `f` is a continuous partial function that is defined at every point of `C`. In the formal
statement, `y` is the value `f(x)`, and `DistLe` bounds the distance of two reals. -/
def ApproximateExtension (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ (X : MetricCode 𝔐) (U : OpenCode X) (f : ContCode X (interval (-1) 1 (by norm_num))),
    (∀ x, x ∉ U → f.Defined x) →
      ∃ g : ContFun X (interval (-(1 / 3)) (1 / 3) (by norm_num)),
        ∀ x, x ∉ U → ∀ y, f.HasValue x y →
          (intervalReal y).DistLe (intervalReal (g x)) (2 / 3)

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐}

/-- For every continuous function `h : X → [0, 1]` the function `g = (2h - 1) / 3` is a continuous
function from `X` to `[-1/3, 1/3]`. -/
private lemma exists_rescale (h : ContFun X (unitInterval 𝔐)) :
    ∃ g : ContFun X (interval (-(1 / 3)) (1 / 3) (by norm_num)), ∀ x,
      3 * RealQuot.mk (intervalReal (g x)) = 2 * RealQuot.mk (intervalReal (h x)) - 1 := by
  obtain ⟨F, hF⟩ := h.toContCode.exists_toReal
  obtain ⟨G, hG⟩ := F.exists_affine (u := 2 / 3) (by norm_num [abs_le]) (-(1 / 3))
  have hG (x : X.Point) : ∃ z, G.HasValue x z ∧
      3 * RealQuot.mk z.toReal = 2 * RealQuot.mk (intervalReal (h x)) - 1 := by
    obtain ⟨r, hr⟩ : ∃ r, RealQuot.mk r = RealQuot.ofQ (2 / 3) *
        RealQuot.mk (intervalReal (h x)) + RealQuot.ofQ (𝔐 := 𝔐) (-(1 / 3)) :=
      Quotient.exists_rep _
    refine ⟨.ofReal r, hG x _ _ (hF x _ (h.hasValue x)) hr, ?_⟩
    change 3 * RealQuot.mk r = _
    rw [hr, map_neg, map_div₀, map_div₀, map_one, map_ofNat, map_ofNat]
    ring
  let G' : ContFun X (real 𝔐) := ⟨G, fun x ↦ (hG x).choose_spec.1.1⟩
  obtain ⟨g, hg⟩ := G'.exists_clamp (p := -(1 / 3)) (q := 1 / 3) (by norm_num)
  refine ⟨g, fun x ↦ ?_⟩
  obtain ⟨z, hz, e⟩ := hG x
  have e1 : RealQuot.mk (G'.re x) = RealQuot.mk z.toReal :=
    equiv_real_iff.1 ((G'.hasValue x).unique hz)
  have e2 := mk_dist_interval (g x) (clampPt (by norm_num) (G'.re x))
  rw [equiv_iff.1 (hg x), eq_comm, abs_eq_zero, sub_eq_zero, mk_clampPt, e1] at e2
  obtain ⟨h0, h1⟩ := intervalReal_mem (h x)
  rw [← RealQuot.mk_le_mk] at h0 h1
  change RealQuot.ofQ 0 ≤ _ at h0
  change _ ≤ RealQuot.ofQ 1 at h1
  rw [map_zero] at h0
  rw [map_one] at h1
  rw [e2, map_neg, map_div₀, map_one, map_ofNat, min_eq_left (by linarith),
    max_eq_right (by linarith), e]

/-- **`RCA₀` proves the extension up to an error** ([Simpson2009], Lemma II.7.4).

Proof: Urysohn's lemma for the closed sets `{x ∈ C | f(x) ≤ -1/3}` and `{x ∈ C | f(x) ≥ 1/3}` gives
`h : X → [0, 1]`, and `g = (2h - 1) / 3`. Their complements are the open sets `U ∪ {f > -1/3}` and
`U ∪ {f < 1/3}`. -/
theorem RCA₀.approximateExtension (𝔐 : Model.{u}) [RCA₀ 𝔐] : ApproximateExtension 𝔐 := by
  intro X U f hf
  obtain ⟨F, hF⟩ := f.exists_toReal
  let t : QCode 𝔐.N := 1 / 3
  have et : RealQuot.ofQ (𝔐 := 𝔐) t = 1 / 3 := by rw [map_div₀, map_one, map_ofNat]
  -- for `f(x) = y`: `x` is in the two open sets iff `y > -1/3`, or `y < 1/3`
  have h0 {x y} (hy : f.HasValue x y) : x ∈ F.above.row (-t).rep ↔
      -(1 / 3) < RealQuot.mk (intervalReal y) := by
    rw [(hF x y hy).mem_above_iff (-t).valid_rep, QCode.mk_rep, map_neg, et]
    rfl
  have h1 {x y} (hy : f.HasValue x y) : x ∈ F.below.row t.rep ↔
      RealQuot.mk (intervalReal y) < 1 / 3 := by
    rw [(hF x y hy).mem_below_iff t.valid_rep, QCode.mk_rep, et]
    rfl
  obtain ⟨h, hh⟩ := RCA₀.urysohnLemma 𝔐 X (U.union (F.above.row (-t).rep))
    (U.union (F.below.row t.rep)) fun x ↦ by
      simp only [OpenCode.mem_union]
      by_cases hx : x ∈ U
      · exact .inl (.inl hx)
      obtain ⟨y, hy⟩ := (hf x hx).exists_hasValue
      rw [h0 hy, h1 hy]
      rcases lt_or_ge (-(1 / 3)) (RealQuot.mk (intervalReal y)) with h | h
      · exact .inl (.inr h)
      · exact .inr (.inr (by linarith))
  obtain ⟨g, hg⟩ := exists_rescale h
  refine ⟨g, fun x hx y hy ↦ RealQuot.distLe_iff.2 ?_⟩
  have hhx := hh x
  rw [← RealQuot.mk_eq_mk, ← RealQuot.mk_eq_mk, OpenCode.mem_union, OpenCode.mem_union, h0 hy,
    h1 hy, or_iff_right hx, or_iff_right hx, not_lt, not_lt] at hhx
  have hgx := hg x
  obtain ⟨y0, y1⟩ := intervalReal_mem y
  obtain ⟨g0, g1⟩ := intervalReal_mem (g x)
  rw [← RealQuot.mk_le_mk] at y0 y1 g0 g1
  change RealQuot.ofQ _ ≤ _ at y0 g0
  change _ ≤ RealQuot.ofQ _ at y1 g1
  rw [map_neg] at y0 g0
  rw [map_one] at y0 y1
  rw [show RealQuot.ofQ (𝔐 := 𝔐) (1 / 3) = 1 / 3 from et] at g0 g1
  rw [map_div₀, map_ofNat, map_ofNat, abs_le]
  rcases le_or_gt (RealQuot.mk (intervalReal y)) (-(1 / 3)) with hl | hl
  · have e : RealQuot.mk (intervalReal (h x)) = 0 := hhx.1.1 hl
    constructor <;> linarith
  rcases le_or_gt (1 / 3) (RealQuot.mk (intervalReal y)) with hr | hr
  · have e : RealQuot.mk (intervalReal (h x)) = 1 := hhx.2.1 hr
    constructor <;> linarith
  · constructor <;> linarith

end ReverseMath
