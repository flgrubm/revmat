module

public import ReverseMath.Metric.LevelSet
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Paracompactness of complete separable metric spaces

Every open covering `U₀, U₁, …` of a complete separable metric space has a refinement `V₀, V₁, …`
with `Vₙ ⊆ Uₙ` that is still an open covering and is locally finite: every point has a neighbourhood
that meets only finitely many of the sets `Vₙ`. Spaces with this property are called *paracompact*.
[`RCA₀`](##ReverseMath.RCA₀) proves the theorem ([Simpson2009], Theorem II.7.2).

## The proof

Let `U_{<n}` be the union of the earlier sets `Uₘ`, those with `m < n`. If `Vₙ` consisted of the
points of `Uₙ` outside `U_{<n}`, every point would be in exactly one `Vₙ`, but `Vₙ` need not be
open. So `Vₙ` also gets the points of `Uₙ` that are in `U_{<n}`, but not deep inside it, and the
depth that is allowed shrinks with `n`:

`Vₙ = {x ∈ Uₙ | depth(x, U_{<n}) < 2⁻ⁿ}`.

The [depth](##ReverseMath.MetricCode.OpenCode.depth) of `x` in an open set is a real that is
positive if `x` is in the set and `0` otherwise. It is a continuous function of `x`, so `Vₙ` is
open.

* **Covering.** For a point `x` let `n` be least with `x ∈ Uₙ`. Then `x ∉ U_{<n}`, so its depth in
  `U_{<n}` is `0`, and `x ∈ Vₙ`.
* **Locally finite.** A point `x` of `Uₘ` has a positive depth in `Uₘ`, so for large `n` it is too
  deep in `U_{<n}` to be in `Vₙ`. The same `n` work for all points near `x`. In detail, let `2⁻ᵏ` be
  less than the depth of `x` in `Uₘ`, and let `W` be the open set of the points `y` whose depth in
  `Uₘ` is greater than `2⁻ᵏ`. Then `x ∈ W`. If `n > m` and `n ≥ k`, then `Uₘ` is one of the sets
  that form `U_{<n}`, so every `y ∈ W` has `depth(y, U_{<n}) ≥ depth(y, Uₘ) > 2⁻ᵏ ≥ 2⁻ⁿ`, and
  `y ∉ Vₙ`.

[Simpson2009] uses a partition of unity instead of the depth: continuous functions `gₙ` that are
positive exactly on `Uₙ` and have the sum `1`. There, `Vₙ` consists of the points `x` of `Uₙ` with
`g₀(x) + ⋯ + gₙ₋₁(x) < 1/2`. With the depth no infinite sums of functions and no sequences of
functions have to be constructed.

## Main definitions

* `MetricCode.OpenSeq.LocallyFinite V`: the sequence `V` of open sets is locally finite.
* `Paracompactness`: the statement.

## Main results

* `RCA₀.paracompactness`: `RCA₀` proves that complete separable metric spaces are paracompact.

## References

* [Simpson2009], §II.7
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

/-- The sequence `V₀, V₁, …` of open sets is locally finite: every point `x` is in an open set `W`
that is disjoint from all but finitely many of the sets `Vₙ`, that is, from all `Vₙ` with `n ≥ N`
for some `N`. -/
def MetricCode.OpenSeq.LocallyFinite {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐} (V : OpenSeq X) :
    Prop :=
  ∀ x : X.Point, ∃ W : OpenCode X, x ∈ W ∧ ∃ N, ∀ n, N ≤ n → ∀ y, y ∈ W → y ∉ V.row n

/-- **Paracompactness** of complete separable metric spaces ([Simpson2009], Theorem II.7.2): for
every open covering `U₀, U₁, …` of a space `X` there is a locally finite open covering `V₀, V₁, …`
of `X` with `Vₙ ⊆ Uₙ` for all `n`. -/
def Paracompactness (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ (X : MetricCode 𝔐) (U : OpenSeq X), U.Covers →
    ∃ V : OpenSeq X, V.Covers ∧ (∀ n x, x ∈ V.row n → x ∈ U.row n) ∧ V.LocallyFinite

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐}

/-- The sequence of the unions `U_{<n}` of the sets `Uₘ` with `m < n`. The code of `U_{<n}` is the
union of the codes of these `Uₘ`, so the depth in `U_{<n}` is at least the depth in each of them. -/
private def initUnion (U : OpenSeq X) : OpenSeq X where
  code := {w | ∃ m < π₁ w, ⟪m, π₂ w⟫ ∈ U.code}
  code_mem := by
    have := U.code_mem
    exact RCA₀.setOf_mem

/-- The triples of the code of `U_{<n}`. -/
private lemma mem_initUnion_code {U : OpenSeq X} {n p : 𝔐.N} :
    p ∈ ((initUnion U).row n).code ↔ ∃ m < n, p ∈ (U.row m).code := by
  rw [OpenSeq.mem_row_code]
  change (∃ m < π₁ ⟪n, p⟫, ⟪m, π₂ ⟪n, p⟫⟫ ∈ U.code) ↔ _
  rw [pi₁_pair, pi₂_pair]
  rfl

/-- The sets `Vₙ = {x ∈ Uₙ | depth(x, U_{<n}) < 2⁻ⁿ}` form a sequence of open sets. The set `Vₙ` is
the union of the balls `B(a, r)` with `r < depth(a, Uₙ)` and `depth(a, U_{<n}) + r < 2⁻ⁿ`. -/
private lemma exists_openSeq_depth (U : OpenSeq X) : ∃ V : OpenSeq X, ∀ n x, x ∈ V.row n ↔
    x ∈ U.row n ∧ ((initUnion U).row n).depth x < RealQuot.ofQ (QCode.twoInvPow n) := by
  obtain ⟨y, hy⟩ := U.exists_depthSeq_dense
  obtain ⟨z, hz⟩ := (initUnion U).exists_depthSeq_dense
  have := y.mem_funs
  have := z.mem_funs
  obtain ⟨V, hV⟩ := exists_openSeq (X := X) (P := fun n a c ↦ qValid c ∧
      (∃ k, qLt (qAdd c (qMul (qOfZ (zNat 2)) (qInvPow2 k))) (y.seq ⟪⟪a, n⟫, k⟫)) ∧
      ∃ k, qLt (qAdd (z.seq ⟪⟪a, n⟫, k⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 k)))
        (qSub (qInvPow2 n) c)) (by rm_definability)
  have key (n : 𝔐.N) (a : X.Dense) {c : 𝔐.N} (hc : qValid c) :
      (RealQuot.ofQ (QCode.mk c hc) < (U.row n).depth a ∧ ((initUnion U).row n).depth a <
        RealQuot.ofQ (QCode.twoInvPow n) - RealQuot.ofQ (QCode.mk c hc)) ↔
      (∃ k, qLt (qAdd c (qMul (qOfZ (zNat 2)) (qInvPow2 k))) (y.seq ⟪⟪(a : 𝔐.N), n⟫, k⟫)) ∧
      ∃ k, qLt (qAdd (z.seq ⟪⟪(a : 𝔐.N), n⟫, k⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 k)))
        (qSub (qInvPow2 n) c) :=
    and_congr (by
        rw [← hy]
        exact RealQuot.mk_lt_mk.trans (ModelReal.ofQ_mk_lt_iff_code (x := y.row ⟪(a : 𝔐.N), n⟫) hc))
      (by
        rw [← hz, ← map_sub, show QCode.twoInvPow n - QCode.mk c hc = QCode.mk _ _ from
          (QCode.mk_qSub (qValid_qInvPow2 n) hc).symm]
        exact RealQuot.mk_lt_mk.trans (ModelReal.lt_ofQ_mk_iff_code (x := z.row ⟪(a : 𝔐.N), n⟫)
          (qValid_qSub (qValid_qInvPow2 n) hc)))
  refine ⟨V, fun n x ↦ (hV n x).trans ⟨?_, fun ⟨h1, h2⟩ ↦ ?_⟩⟩
  · rintro ⟨a, c, hc, ⟨-, h⟩, hx⟩
    obtain ⟨h1, h2⟩ := (key n a hc).2 h
    have hx : _ < RealQuot.ofQ _ := RealQuot.mk_lt_mk.2 hx
    have h3 := abs_le.1 ((U.row n).abs_depth_sub_le x a)
    have h4 := abs_le.1 (((initUnion U).row n).abs_depth_sub_le x a)
    exact ⟨OpenCode.mem_iff_depth_pos.2 (by linarith), by linarith⟩
  · -- the ball of radius `2 · 2⁻ᵏ` around the term `xₖ` of `x`, for large `k`
    obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt
      (div_pos (lt_min (OpenCode.mem_iff_depth_pos.1 h1) (sub_pos.2 h2)) (zero_lt_four' _))
    rw [lt_div_iff₀ (zero_lt_four' _), lt_min_iff] at hk
    have h0 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) k
    have hx := mk_dist_term_le x k
    have h3 := abs_le.1 ((U.row n).abs_depth_sub_le x (x.term k))
    have h4 := abs_le.1 (((initUnion U).row n).abs_depth_sub_le x (x.term k))
    have e : RealQuot.ofQ (𝔐 := 𝔐) (2 * QCode.twoInvPow k) =
        2 * RealQuot.ofQ (QCode.twoInvPow k) := by
      rw [map_mul, map_ofNat]
    have hv := (2 * QCode.twoInvPow k).valid_rep
    refine ⟨x.term k, _, hv, ⟨hv, (key n _ hv).1 ?_⟩, RealQuot.mk_lt_mk.1 ?_⟩
    · rw [QCode.mk_rep, e]
      constructor <;> linarith
    · rw [QCode.mk_rep]
      change _ < RealQuot.ofQ _
      linarith

/-- **`RCA₀` proves that complete separable metric spaces are paracompact** ([Simpson2009],
Theorem II.7.2).

Proof: take `Vₙ = {x ∈ Uₙ | depth(x, U_{<n}) < 2⁻ⁿ}`, where `U_{<n}` is the union of the sets `Uₘ`
with `m < n`. The least `n` with `x ∈ Uₙ` has `x ∈ Vₙ`. If `x ∈ Uₘ` and `2⁻ᵏ < depth(x, Uₘ)`, then
the open set `{y | depth(y, Uₘ) > 2⁻ᵏ}` contains `x` and is disjoint from all `Vₙ` with `n > m` and
`n ≥ k`. -/
theorem RCA₀.paracompactness (𝔐 : Model.{u}) [RCA₀ 𝔐] : Paracompactness 𝔐 := by
  intro X U hU
  obtain ⟨V, hV⟩ := exists_openSeq_depth U
  refine ⟨V, fun x ↦ ?_, fun n x hx ↦ ((hV n x).1 hx).1, fun x ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hU x
    have hx := x.mem_funs
    have hd := X.distSeq.mem_funs
    have hA := X.carrier_mem
    have hc := U.code_mem
    obtain ⟨n, hn, hmin⟩ := RCA₀.least_number (P := fun n ↦ x ∈ U.row n) hj (by
      simp only [OpenSeq.mem_row_iff, inBall_iff_code]
      rm_definability)
    refine ⟨n, (hV n x).2 ⟨hn, ?_⟩⟩
    rw [OpenCode.notMem_iff_depth_eq_zero.1]
    · exact RealQuot.ofQ_twoInvPow_pos n
    · rw [OpenCode.mem_iff]
      rintro ⟨p, hp, hxp⟩
      obtain ⟨m, hm, hp⟩ := mem_initUnion_code.1 hp
      exact hmin m hm (OpenCode.mem_iff.2 ⟨p, hp, hxp⟩)
  · obtain ⟨m, hm⟩ := hU x
    obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (OpenCode.mem_iff_depth_pos.1 hm)
    obtain ⟨F, hF⟩ := exists_contFun_depth (U.row m)
    have hW (y : X.Point) : y ∈ F.above.row (qInvPow2 k) ↔
        RealQuot.ofQ (QCode.twoInvPow k) < (U.row m).depth y := by
      rw [(F.hasValue y).mem_above_iff (qValid_qInvPow2 k), ← hF]
      rfl
    refine ⟨F.above.row (qInvPow2 k), (hW x).2 hk, max (m + 1) k, fun n hn y hy hyV ↦ ?_⟩
    have h1 := ((hV n y).1 hyV).2
    have h2 := OpenCode.depth_mono (U := U.row m) (V := (initUnion U).row n)
      (fun p hp ↦ mem_initUnion_code.2
        ⟨m, lt_of_lt_of_le (lt_add_one m) ((le_max_left _ _).trans hn), hp⟩) y
    have h3 := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) ((le_max_right _ _).trans hn)
    exact lt_irrefl _ ((((hW y).1 hy).trans_le h2).trans (h1.trans_le h3))

end ReverseMath
