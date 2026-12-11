module

public import ReverseMath.Metric.OpenSet
public import ReverseMath.RCA0.NormalForm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Baire category theorem in `RCA₀`

[`RCA₀`](##ReverseMath.RCA₀) proves the Baire category theorem: in a complete separable metric
space, the intersection of a sequence `U₀, U₁, …` of dense open sets is dense ([Simpson2009],
Theorem II.5.8). A set is dense if it has a point in every ball. So the theorem gives points that
satisfy infinitely many conditions at once, if each condition defines a dense open set. For example,
in a space without isolated points the conditions `y ≠ x₀`, `y ≠ x₁`, … are of this kind, so no
sequence `x₀, x₁, …` lists all points
([`Principles.Uncountable`](##ReverseMath.Principles.Uncountable)).

## Main definitions

* `BaireCategory`: the Baire category theorem holds in the model.

## Main results

* `RCA₀.baireCategory`: it holds in every model of `RCA₀`.

## Implementation notes

The proof is that of [Simpson2009]. All balls `B(a, r)` in it have a center `a` in the countable
dense set that codes the space, and a rational radius `r`, so a number codes a ball.

* **One step.** For every `k`, every ball `B(a, r)` contains a ball `B(a', r')` with `r' ≤ 2⁻ᵏ`
  that is also inside a ball of `Uₖ`, because `Uₖ` is dense and open. Here `B(a', r')` is *inside*
  `B(a, r)` if `d(a, a') + r' < r`.
* **Iteration.** This condition is `Σ⁰₁`: one quantifier `∃ m` over numbers before a decidable
  condition. So one function of the model finds such a ball for all `k`, `a` and `r`
  (`Σ⁰₁` selection, [`RCA₀.exists_fun_of_sigma01`](##ReverseMath.RCA₀.exists_fun_of_sigma01)), and
  primitive recursion iterates it.
* **Limit.** The centers of the resulting balls converge to a point `y`, whose distance to each
  center is at most the radius. Since "inside" is defined with `<`, `y` is in every `Uₖ`.

## References

* [Simpson2009], §II.5
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

/-- The Baire category theorem: if every set of a sequence `U₀, U₁, …` of open sets of a complete
separable metric space is dense, then the set of the points that are in all `Uₖ` is dense
([Simpson2009], Theorem II.5.8). The sequence is given by one code `U` in the model, and `U.row k`
is `Uₖ`. -/
def BaireCategory (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ (X : MetricCode 𝔐) (U : OpenSeq X), (∀ k, IsDense {x | x ∈ U.row k}) →
    IsDense {x | ∀ k, x ∈ U.row k}

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐} {U : OpenSeq X}

/-! ### Balls as numbers -/

/-- The number `p` is a pair `(a, r)` that codes a ball `B(a, r)`: `a` is in the dense set, and `r`
is the code of a positive rational. -/
private def IsBall (X : MetricCode 𝔐) (p : 𝔐.N) : Prop :=
  π₁ p ∈ X.carrier ∧ qValid (π₂ p) ∧ qLt (qOfZ (zNat 0)) (π₂ p)

/-- The center `a` of the ball `(a, r)`. -/
private noncomputable def IsBall.center {p : 𝔐.N} (h : IsBall X p) : X.Dense := ⟨π₁ p, h.1⟩

/-- The radius `r` of the ball `(a, r)`. -/
private noncomputable def IsBall.radius {p : 𝔐.N} (h : IsBall X p) : QCode 𝔐.N :=
  QCode.mk (π₂ p) h.2.1

private lemma IsBall.radius_pos {p : 𝔐.N} (h : IsBall X p) : 0 < h.radius := QCode.mk_lt_mk.2 h.2.2

/-- For every element `a` of the dense set and every rational `r > 0`, some number codes the ball
`B(a, r)`. -/
private lemma exists_isBall (a : X.Dense) {r : QCode 𝔐.N} (hr : 0 < r) :
    ∃ p, ∃ h : IsBall X p, h.center = a ∧ h.radius = r := by
  refine ⟨⟪(a : 𝔐.N), r.rep⟫, ⟨by simp, by simpa using r.valid_rep, ?_⟩,
    Subtype.ext (by simp [IsBall.center]), ?_⟩
  · rw [← QCode.mk_lt_mk (hx := qValid_qOfZ _) (hy := by simpa using r.valid_rep)]
    simp only [pi₂_pair, QCode.mk_rep]
    exact hr
  · simp only [IsBall.radius, pi₂_pair, QCode.mk_rep]

/-- The ball `p = (a', r')` is inside the ball `q = (a, r)`: `d(a, a') + r' < r`. The definition
states this about the numbers that code rationals, which shows that the condition is `Σ⁰₁`;
`inside_iff` gives the form with reals. -/
private def Inside (X : MetricCode 𝔐) (p q : 𝔐.N) : Prop :=
  ∃ m, qLt (qAdd (X.distSeq.seq ⟪⟪π₁ q, π₁ p⟫, m⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))
    (qSub (π₂ q) (π₂ p))

/-- The ball `p = (a', r')` is inside the ball `q = (a, r)` iff `d(a, a') + r' < r`. -/
private lemma inside_iff {p q : 𝔐.N} (hp : IsBall X p) (hq : IsBall X q) : Inside X p q ↔
    RealQuot.mk (X.d hq.center hp.center) + RealQuot.ofQ hp.radius < RealQuot.ofQ hq.radius := by
  have h := ModelReal.lt_ofQ_mk_iff_code (x := X.d hq.center hp.center)
    (qValid_qSub hq.2.1 hp.2.1)
  rw [← lt_sub_iff_add_lt, ← map_sub]
  exact h.symm.trans RealQuot.mk_lt_mk.symm

/-! ### One step of the construction -/

/-- The ball `p` is a choice for the `k`-th step inside the ball `q`: it is inside `q` and inside a
ball of `Uₖ`, and its radius is at most `2⁻ᵏ`. -/
private def Step (U : OpenSeq X) (k q p : 𝔐.N) : Prop :=
  IsBall X p ∧ qLe (π₂ p) (qInvPow2 k) ∧ Inside X p q ∧
    ∃ z, ⟪k, z⟫ ∈ U.code ∧ IsBall X (π₂ z) ∧ Inside X p (π₂ z)

/-- If `Uₖ` is dense, the `k`-th step is possible inside every ball `q`. Proof: `q` contains a point
`y` of `Uₖ`, so `y` is in `q` and in a ball of `Uₖ`. The point `y` is the limit of elements
`y₀, y₁, …` of the dense set. For large `m`, the ball `B(yₘ, 2⁻ᵐ)` is inside both balls. -/
private lemma exists_step {k : 𝔐.N} (hU : IsDense {x | x ∈ U.row k}) {q : 𝔐.N}
    (hq : IsBall X q) : ∃ p, Step U k q p := by
  obtain ⟨y, hy, hqy⟩ := hU hq.center hq.radius hq.radius_pos
  obtain ⟨z, hz, ha, hc, hzy⟩ := OpenSeq.mem_row_iff.1 hy
  replace hqy := RealQuot.mk_lt_mk.2 hqy
  replace hzy := RealQuot.mk_lt_mk.2 hzy
  have hz' : IsBall X (π₂ z) :=
    ⟨ha, hc, QCode.mk_lt_mk.1 (RealQuot.ofQ_pos.1 ((mk_dist_nonneg y _).trans_lt hzy))⟩
  change _ < RealQuot.ofQ _ at hqy
  change RealQuot.mk (y.dist hz'.center) < RealQuot.ofQ hz'.radius at hzy
  obtain ⟨i, hi⟩ := RealQuot.exists_twoInvPow_lt (half_pos (sub_pos.2 hqy))
  obtain ⟨j, hj⟩ := RealQuot.exists_twoInvPow_lt (half_pos (sub_pos.2 hzy))
  -- `m ≥ k` is so large that `B(yₘ, 2⁻ᵐ)` is inside `q` and inside the ball of `Uₖ`
  set m := max k (max i j)
  have hmi := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) ((le_max_left i j).trans (le_max_right k _))
  have hmj := RealQuot.ofQ_twoInvPow_antitone (𝔐 := 𝔐) ((le_max_right i j).trans (le_max_right k _))
  obtain ⟨p, hp, hpa, hpr⟩ := exists_isBall (y.term m) (QCode.twoInvPow_pos m)
  have key {b : X.Dense} {s : QCode 𝔐.N}
      (h : RealQuot.mk (y.dist b) + 2 * RealQuot.ofQ (QCode.twoInvPow m) < RealQuot.ofQ s) :
      RealQuot.mk (X.d b hp.center) + RealQuot.ofQ hp.radius < RealQuot.ofQ s := by
    rw [hpa, hpr]
    linarith [mk_d_le_of_dist y b (y.term m), mk_dist_term_le y m]
  refine ⟨p, hp, ?_, (inside_iff hp hq).2 (key ?_), z, hz, hz', (inside_iff hp hz').2 (key ?_)⟩
  · refine (QCode.mk_le_mk (hx := hp.2.1) (hy := qValid_qInvPow2 k)).1 ?_
    exact hpr.trans_le (QCode.twoInvPow_antitone (le_max_left _ _))
  · rw [mk_dist_comm]
    linarith
  · linarith

/-- If all `Uₖ` are dense, a function `g` of the model lists balls `p₀ = g 0, g 1, …` such that
`g (k + 1)` is a choice for the `k`-th step inside `g k`. Proof: by `Σ⁰₁` selection, a function `f`
of the model gives a choice for every `k` and every ball `q`. Primitive recursion defines
`g (k + 1)` as the choice for `k` and `g k`. -/
private lemma exists_balls (hU : ∀ k, IsDense {x | x ∈ U.row k}) {p₀ : 𝔐.N} (hp₀ : IsBall X p₀) :
    ∃ g ∈ 𝔐.funs, g 0 = p₀ ∧ ∀ k, IsBall X (g k) ∧ Step U k (g k) (g (k + 1)) := by
  have hd := X.distSeq.mem_funs
  have hA := X.carrier_mem
  have hUc := U.code_mem
  -- `f ⟪k, q⟫` is a choice for the `k`-th step inside `q`, if `q` is a ball
  obtain ⟨f, hf, hfR⟩ := RCA₀.exists_fun_of_sigma01
    (R := fun q p ↦ ¬IsBall X (π₂ q) ∨ Step U (π₁ q) (π₂ q) p) (fun q ↦ by
      by_cases hq : IsBall X (π₂ q)
      · exact (exists_step (hU _) hq).imp fun p ↦ .inr
      · exact ⟨0, .inl hq⟩)
    (by unfold Step Inside IsBall; rm_definability)
  obtain ⟨g, hg, hg0, hgS⟩ := RCA₀.primrec p₀ (g := fun k p ↦ f ⟪k, p⟫)
  have hstep (k : 𝔐.N) (hk : IsBall X (g k)) : Step U k (g k) (g (k + 1)) := by
    have h := hfR ⟪k, g k⟫
    rw [pi₁_pair, pi₂_pair] at h
    rw [hgS]
    exact h.resolve_left (not_not.2 hk)
  have hball (k : 𝔐.N) : IsBall X (g k) :=
    RCA₀.induction (P := fun k ↦ IsBall X (g k)) (hg0 ▸ hp₀) (fun k ih ↦ (hstep k ih).1) k
      (by unfold IsBall; rm_definability)
  exact ⟨g, hg, hg0, fun k ↦ ⟨hball k, hstep k (hball k)⟩⟩

/-! ### The common point of nested balls -/

/-- If every ball `g (k + 1)` is inside `g k`, then `d(aᵢ, aᵢ₊ₙ) ≤ rᵢ - rᵢ₊ₙ`, where `aᵢ` is the
center and `rᵢ` the radius of `g i`. Proof: induction on `n` with the triangle inequality. `RCA₀`
has this induction because the inequality is `Π⁰₁`. -/
private lemma mk_d_center_le {g : 𝔐.N → 𝔐.N} (hg : g ∈ 𝔐.funs) (hball : ∀ k, IsBall X (g k))
    (hin : ∀ k, Inside X (g (k + 1)) (g k)) (i n : 𝔐.N) :
    RealQuot.mk (X.d (hball i).center (hball (i + n)).center) ≤
      RealQuot.ofQ ((hball i).radius - (hball (i + n)).radius) := by
  have hd := X.distSeq.mem_funs
  have hcode (n : 𝔐.N) := ModelReal.le_ofQ_mk_iff_code
    (x := X.d (hball i).center (hball (i + n)).center)
    (qValid_qSub (hball i).2.1 (hball (i + n)).2.1)
  refine RCA₀.pi01_induction
    (P := fun n ↦ RealQuot.mk (X.d (hball i).center (hball (i + n)).center) ≤
      RealQuot.ofQ ((hball i).radius - (hball (i + n)).radius)) ?_ (fun n ih ↦ ?_) n ?_
  · simp
  · have h1 := (inside_iff (hball _) (hball _)).1 (hin (i + n))
    have h2 := mk_d_triangle (hball i).center (hball (i + n)).center (hball (i + n + 1)).center
    rw [map_sub] at ih
    rw [← _root_.add_assoc, map_sub]
    linarith
  · have h : 𝔐.DefinablePred (𝚷⁰ 1) fun n ↦ ∀ m,
        qLe (X.distSeq.seq ⟪⟪π₁ (g i), π₁ (g (i + n))⟫, m⟫)
          (qAdd (qSub (π₂ (g i)) (π₂ (g (i + n)))) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
      rm_definability
    exact h.of_iff fun v ↦ (hcode (v 0)).symm.trans RealQuot.mk_le_mk.symm

/-- **Nested balls have a common point**: if every ball `g (k + 1)` is inside `g k` and has a radius
of at most `2⁻ᵏ`, then there is a point `y` whose distance to the center of `g k` is at most the
radius of `g k`, for every `k`. Proof: by `mk_d_center_le`, the center of `g j` is within the radius
of `g i` of the center of `g i`, for `i ≤ j`. So the centers converge, and their limit is `y`. -/
private lemma exists_mk_dist_center_le {g : 𝔐.N → 𝔐.N} (hg : g ∈ 𝔐.funs)
    (hball : ∀ k, IsBall X (g k)) (hin : ∀ k, Inside X (g (k + 1)) (g k))
    (hr : ∀ k, (hball (k + 1)).radius ≤ QCode.twoInvPow k) :
    ∃ y : X.Point, ∀ k, RealQuot.mk (y.dist (hball k).center) ≤ RealQuot.ofQ (hball k).radius := by
  have hd {i j : 𝔐.N} (h : i ≤ j) : RealQuot.mk (X.d (hball i).center (hball j).center) ≤
      RealQuot.ofQ (hball i).radius := by
    obtain ⟨n, rfl⟩ := le_iff_exists_add.1 h
    refine (mk_d_center_le hg hball hin i n).trans (RealQuot.ofQ_le_ofQ.2 ?_)
    linarith [(hball (i + n)).radius_pos]
  let y : X.Point :=
    { seq := fun k ↦ π₁ (g (k + 1))
      mem := fun k ↦ (hball (k + 1)).1
      mem_funs := RCA₀.fun_mem
      cauchy := fun i j hij ↦ RealQuot.mk_le_mk.1
        ((hd (by simpa using hij.le)).trans (RealQuot.ofQ_le_ofQ.2 (hr i))) }
  refine ⟨y, fun k ↦ RealQuot.le_of_forall_mul_twoInvPow (c := 1) zero_le_one k fun m hm ↦ ?_⟩
  have h1 := mk_dist_triangle y (y.term m) (hball k).center
  have h2 := mk_dist_term_le y m
  have h3 := hd (i := k) (j := m + 1) (hm.trans (by simp))
  rw [mk_d_comm] at h3
  rw [mk_dist_ofDense] at h1
  change _ ≤ _ + RealQuot.mk (X.d (hball (m + 1)).center (hball k).center) at h1
  linarith

/-- **The Baire category theorem** is provable in `RCA₀` ([Simpson2009], Theorem II.5.8). Proof:
given a point `x` and `ε > 0`, start with a small ball near `x`. Step `k` goes to a ball inside the
previous one that is also inside a ball of `Uₖ` and has a radius of at most `2⁻ᵏ`. The common point
of these balls is in every `Uₖ`, and it is within `ε` of `x`. -/
theorem RCA₀.baireCategory : BaireCategory 𝔐 := by
  intro X U hU x ε hε
  obtain ⟨m, hm⟩ := QCode.exists_forall_mul_twoInvPow_lt (c := 2) (by norm_num) hε
  obtain ⟨p₀, hp₀, hpa, hpr⟩ := exists_isBall (x.term m) (QCode.twoInvPow_pos m)
  obtain ⟨g, hg, rfl, hgS⟩ := exists_balls hU hp₀
  have hball (k : 𝔐.N) := (hgS k).1
  obtain ⟨y, hy⟩ := exists_mk_dist_center_le hg hball (fun k ↦ (hgS k).2.2.2.1)
    fun k ↦ QCode.mk_le_mk.2 (hgS k).2.2.1
  refine ⟨y, fun k ↦ ?_, RealQuot.mk_lt_mk.1 ?_⟩
  · obtain ⟨-, -, -, -, z, hz, hz', hin⟩ := hgS k
    refine OpenSeq.mem_row_iff.2 ⟨z, hz, hz'.1, hz'.2.1, RealQuot.mk_lt_mk.1 ?_⟩
    have h1 := (inside_iff (hball _) hz').1 hin
    have h2 := mk_dist_triangle y (hball (k + 1)).center hz'.center
    rw [mk_dist_ofDense, mk_d_comm] at h2
    change RealQuot.mk (y.dist hz'.center) < RealQuot.ofQ hz'.radius
    linarith [hy (k + 1)]
  · have h1 := RealQuot.ofQ_lt_ofQ (𝔐 := 𝔐) |>.2 (hm m le_rfl)
    have h2 := hy 0
    rw [show (hball 0).center = x.term m from hpa, show (hball 0).radius = _ from hpr,
      mk_dist_comm] at h2
    rw [map_mul, map_ofNat] at h1
    change _ < RealQuot.ofQ ε
    linarith [mk_dist_triangle x (x.term m) y, mk_dist_term_le x m]

end ReverseMath
