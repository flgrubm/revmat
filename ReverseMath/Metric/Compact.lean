module

public import ReverseMath.Metric.Real
public import ReverseMath.RCA0.NormalForm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Compact metric spaces

In second order arithmetic, a complete separable metric space is called compact if, for every `j`,
there are finitely many points such that every point of the space is within `2⁻ʲ` of one of them,
and one sequence of the model lists these points for all `j` ([Simpson2009], Definition III.2.3,
after [BrownSimpson1986]). In classical terms, the space is totally bounded; a complete space with
this property is compact. The covering property, that every open cover has a finite subcover, is not
part of the definition, because [`RCA₀`](##ReverseMath.RCA₀) does not prove it for compact spaces:
over `RCA₀` it is equivalent to weak König's lemma, "every infinite binary tree has a path"
([`Principles.MetricHeineBorel`](##ReverseMath.Principles.MetricHeineBorel)).

## Main definitions

* `MetricCode.IsCompact`: the space is compact, in the sense above.
* `MetricCode.Net`: a net of the space, a function of the model that lists, for every `j`, finitely
  many elements of the dense set `A` such that every point is within `2⁻ʲ` of one of them.

## Main results

* `MetricCode.IsCompact.exists_net`, `MetricCode.Net.isCompact`: a space is compact iff it has a
  net.
* `MetricCode.Net.exists_codes`: for a sequence of points `z₀, z₁, …`, a function of the model
  gives, for all `m` and `j`, an element of the net within `2⁻ʲ` of `zₘ`.
* `MetricCode.Net.exists_point`: conversely, if elements of the net for `j = 0, 1, …` are near each
  other, some point is within `2⁻ʲ` of the `j`-th of them, for all `j`.
* `MetricCode.isCompact_interval`: the interval `[p, q]` is compact ([Simpson2009], Example
  III.2.4).

## References

* [Simpson2009], §III.2
* [BrownSimpson1986]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

namespace MetricCode

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐}

/-- The space `X` is compact: there are finite sequences `(xᵢⱼ : i ≤ nⱼ)` of points, for
`j = 0, 1, …`, such that every point `z` has `d(xᵢⱼ, z) < 2⁻ʲ` for some `i ≤ nⱼ`
([Simpson2009], Definition III.2.3). The point `xᵢⱼ` has index `⟪i, j⟫` in the sequence `x`. -/
def IsCompact (X : MetricCode 𝔐) : Prop :=
  ∃ (x : PointSeq X) (n : 𝔐.N → 𝔐.N), n ∈ 𝔐.funs ∧ ∀ (z : X.Point) (j : 𝔐.N),
    ∃ i ≤ n j, (x.row ⟪i, j⟫).dist z < ModelReal.ofQ (QCode.twoInvPow j)

/-- A net of the space `X`: elements `aᵢⱼ` of the dense set `A`, for `i ≤ nⱼ`, such that every point
`z` has `d(z, aᵢⱼ) < 2⁻ʲ` for some `i ≤ nⱼ`. This is the condition of `IsCompact` with elements of
`A` in place of the points `xᵢⱼ`. -/
structure Net (X : MetricCode 𝔐) where
  /-- The element `aᵢⱼ` is `seq ⟪i, j⟫`. -/
  seq : 𝔐.N → 𝔐.N
  /-- The `aᵢⱼ` are in `A`. -/
  mem : ∀ p, seq p ∈ X.carrier
  /-- The sequence is a function of the model. -/
  mem_funs : seq ∈ 𝔐.funs
  /-- The bound `nⱼ`. -/
  bound : 𝔐.N → 𝔐.N
  /-- The bound is a function of the model. -/
  bound_mem_funs : bound ∈ 𝔐.funs
  /-- Every point is within `2⁻ʲ` of some `aᵢⱼ`. -/
  near : ∀ (z : X.Point) (j : 𝔐.N), ∃ i ≤ bound j,
    z.dist (ofDense ⟨seq ⟪i, j⟫, mem _⟩) < ModelReal.ofQ (QCode.twoInvPow j)

/-- The element `aᵢⱼ` of a net. -/
noncomputable def Net.pt (N : Net X) (i j : 𝔐.N) : X.Dense := ⟨N.seq ⟪i, j⟫, N.mem _⟩

/-- A space with a net is compact. -/
theorem Net.isCompact (N : Net X) : X.IsCompact := by
  refine ⟨PointSeq.ofFun X N.seq N.mem_funs N.mem, N.bound, N.bound_mem_funs, fun z j ↦ ?_⟩
  obtain ⟨i, hi, h⟩ := N.near z j
  refine ⟨i, hi, ?_⟩
  rw [PointSeq.row_ofFun, ← RealQuot.mk_lt_mk, mk_dist_comm]
  exact RealQuot.mk_lt_mk.2 h

/-- A compact space has a net: for `aᵢⱼ` take the `(j+1)`-th term of the point `x` with index
`⟪i, j + 1⟫`, which is within `2⁻⁽ʲ⁺¹⁾` of `x`. -/
theorem IsCompact.exists_net (h : X.IsCompact) : Nonempty (Net X) := by
  obtain ⟨x, n, hn, hx⟩ := h
  have hxf := x.mem_funs
  refine ⟨{ seq := fun p ↦ x.seq ⟪⟪π₁ p, π₂ p + 1⟫, π₂ p + 1⟫
            mem := fun p ↦ x.mem _ _
            mem_funs := RCA₀.fun_mem
            bound := fun j ↦ n (j + 1)
            bound_mem_funs := RCA₀.fun_mem
            near := fun z j ↦ ?_ }⟩
  obtain ⟨i, hi, hz⟩ := hx z (j + 1)
  refine ⟨i, hi, RealQuot.mk_lt_mk.1 ?_⟩
  have e : (⟨x.seq ⟪⟪π₁ ⟪i, j⟫, π₂ ⟪i, j⟫ + 1⟫, π₂ ⟪i, j⟫ + 1⟫, x.mem _ _⟩ : X.Dense) =
      (x.row ⟪i, j + 1⟫).term (j + 1) := Subtype.ext (by rw [pi₁_pair, pi₂_pair]; rfl)
  rw [e]
  have h1 := mk_dist_triangle z (x.row ⟪i, j + 1⟫) ((x.row ⟪i, j + 1⟫).term (j + 1))
  have h2 := mk_dist_term_le (x.row ⟪i, j + 1⟫) (j + 1)
  have h3 := RealQuot.mk_lt_mk.2 hz
  have h4 := RealQuot.ofQ_twoInvPow_succ (𝔐 := 𝔐) j
  rw [mk_dist_comm] at h3
  change _ < RealQuot.ofQ _ at h3 ⊢
  linarith

namespace Net

/-- For a sequence of points `z₀, z₁, …` there is a function `f` of the model such that, for all `m`
and `j`, the element `aᵢⱼ` of the net with `i = f ⟪m, j⟫` is within `2⁻ʲ` of `zₘ`, and `i ≤ nⱼ`. -/
theorem exists_codes (N : Net X) (z : PointSeq X) :
    ∃ f ∈ 𝔐.funs, ∀ m j, f ⟪m, j⟫ ≤ N.bound j ∧
      RealQuot.mk ((z.row m).dist (N.pt (f ⟪m, j⟫) j)) < RealQuot.ofQ (QCode.twoInvPow j) := by
  have := N.mem_funs
  have := N.bound_mem_funs
  have := z.mem_funs
  have := X.distSeq.mem_funs
  have key (m j i : 𝔐.N) :
      RealQuot.mk ((z.row m).dist (N.pt i j)) < RealQuot.ofQ (QCode.twoInvPow j) ↔
        ∃ k, qLt (qAdd (X.distSeq.seq ⟪⟪z.seq ⟪m, k + 1 + 1⟫, N.seq ⟪i, j⟫⟫, k + 1 + 1⟫)
          (qMul (qOfZ (zNat 2)) (qInvPow2 k))) (qInvPow2 j) :=
    RealQuot.mk_lt_mk.trans (dist_dense_lt_iff_code _ (N.mem _) (qValid_qInvPow2 j))
  obtain ⟨f, hf, h⟩ := RCA₀.exists_fun_of_sigma01 (R := fun p i ↦ i ≤ N.bound (π₂ p) ∧
      RealQuot.mk ((z.row (π₁ p)).dist (N.pt i (π₂ p))) <
        RealQuot.ofQ (QCode.twoInvPow (π₂ p))) (fun p ↦ by
    obtain ⟨i, hi, h⟩ := N.near (z.row (π₁ p)) (π₂ p)
    exact ⟨i, hi, RealQuot.mk_lt_mk.2 h⟩) (by simp only [key]; rm_definability)
  exact ⟨f, hf, fun m j ↦ by simpa only [pi₁_pair, pi₂_pair] using h ⟪m, j⟫⟩

/-- Let `f` be a function of the model, and let `bⱼ` be the element `aᵢⱼ` of the net with `i = f j`.
If `d(bᵢ, bⱼ) ≤ 2⁻ⁱ + 2⁻ʲ` for all `i < j`, then some point `z` has `d(z, bⱼ) ≤ 2⁻ʲ` for all `j`. -/
theorem exists_point (N : Net X) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (h : ∀ i j, i < j → RealQuot.mk (X.d (N.pt (f i) i) (N.pt (f j) j)) ≤
      RealQuot.ofQ (QCode.twoInvPow i) + RealQuot.ofQ (QCode.twoInvPow j)) :
    ∃ z : X.Point, ∀ j, RealQuot.mk (z.dist (N.pt (f j) j)) ≤
      RealQuot.ofQ (QCode.twoInvPow j) := by
  have := N.mem_funs
  have hg : (fun n ↦ N.seq ⟪f (n + 1), n + 1⟫) ∈ 𝔐.funs := RCA₀.fun_mem
  set x := PointSeq.ofFun X _ hg fun _ ↦ N.mem _
  have hxr (n : 𝔐.N) : x.row n = ofDense (N.pt (f (n + 1)) (n + 1)) := PointSeq.row_ofFun _ _ _
  obtain ⟨z, hz⟩ := x.exists_lim_of_fast fun n m hnm ↦ by
    rw [hxr, hxr, mk_dist_ofDense]
    rcases hnm.lt_or_eq with hlt | rfl
    · have h1 := h (n + 1) (m + 1) (by simpa using hlt)
      have h2 := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) hnm
      have h3 := RealQuot.ofQ_twoInvPow_succ (𝔐 := 𝔐) n
      have h4 := RealQuot.ofQ_twoInvPow_succ (𝔐 := 𝔐) m
      linarith
    · rw [mk_d_self]
      exact (RealQuot.ofQ_twoInvPow_pos n).le
  refine ⟨z, fun j ↦ RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) j fun m hm ↦ ?_⟩
  have h1 := hz m
  have h2 := h j (m + 1) (lt_succ_iff_le.2 hm)
  have h3 := mk_dist_triangle z (x.row m) (N.pt (f j) j)
  have h4 := RealQuot.ofQ_twoInvPow_succ (𝔐 := 𝔐) m
  have h5 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) m
  rw [mk_dist_comm z (x.row m)] at h3
  rw [hxr] at h1 h3
  rw [mk_dist_ofDense, mk_d_comm] at h3
  linarith

end Net

/-- **The interval `[p, q]` is compact** ([Simpson2009], Example III.2.4, for `[0, 1]`). For every
`j`, the points of a fine enough level of the dyadic grid `MetricCode.grid` are the required finite
list. -/
theorem isCompact_interval (p q : QCode 𝔐.N) (h : p ≤ q) : (interval p q h).IsCompact := by
  obtain ⟨c, hc⟩ := exists_twoInvPow_mul_le (sub_nonneg.2 h)
  have hg : (fun s ↦ ⟪π₁ s, π₂ s + 1 + 1 + c⟫) ∈ 𝔐.funs := RCA₀.fun_mem
  refine ⟨(grid p q h).comp _ hg, fun j ↦ Exp.exp (j + 1 + 1 + c), RCA₀.fun_mem, fun z j ↦ ?_⟩
  obtain ⟨h1, h2⟩ := intervalRat_mem (z.term (j + 1 + 1))
  obtain ⟨i, hi, hia⟩ := exists_grid_near h1 h2 (j + 1 + 1 + c)
  refine ⟨i, hi, RealQuot.mk_lt_mk.1 ?_⟩
  rw [PointSeq.row_comp, pi₁_pair, pi₂_pair]
  have h3 := mk_dist_triangle ((grid p q h).row ⟪i, j + 1 + 1 + c⟫) (z.term (j + 1 + 1)) z
  have h4 := mk_dist_term_le z (j + 1 + 1)
  have h5 := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 (hia.trans (hc (j + 1 + 1)))
  rw [mk_dist_interval _ (ofDense (z.term (j + 1 + 1))), mk_grid hi, mk_intervalReal_ofDense,
    ← map_sub, ← RealQuot.ofQ_abs,
    mk_dist_comm (ofDense _) z] at h3
  have h6 := RealQuot.ofQ_twoInvPow_succ (𝔐 := 𝔐) j
  have h7 := RealQuot.ofQ_twoInvPow_succ (𝔐 := 𝔐) (j + 1)
  have h8 := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) j
  change _ < RealQuot.ofQ _
  linarith

/-- The unit interval is compact. -/
theorem isCompact_unitInterval : (unitInterval 𝔐).IsCompact := isCompact_interval _ _ _

end MetricCode

end ReverseMath
