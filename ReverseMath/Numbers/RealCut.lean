module

public import ReverseMath.Numbers.RealQuot
public import ReverseMath.Numbers.RealCode
public import ReverseMath.RCA0.NormalForm
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Reals from cuts and from approximations

A real of a model of [`RCA₀`](##ReverseMath.RCA₀) is a fast Cauchy sequence of rationals. To
construct a real, it is often easier to say which rationals are below it and which are above it.
This module proves that `RCA₀` turns such a description into a real, if both conditions are `Σ⁰₁`.
The proofs are uniform: from a sequence of descriptions they give a sequence of reals.

## Main definitions

* `IsCut G L`: the conditions `G` ("below the real") and `L` ("above the real") on rationals form a
  cut. Not every rational has to satisfy one of them; it is enough that `G p` or `L q` holds for any
  two rationals `p < q`.
* `OnQ P`: a condition `P` on rationals, read as a condition on codes of rationals. The
  definability hypotheses are stated with it.

## Main results

* `RealQuot.exists_ofQ_between`: between two reals there is a rational.
* `IsCut.exists_gap`: a cut has `p` below and `q` above with `q - p < ε`.
* `RealSeq.exists_of_isCut`: a sequence of `Σ⁰₁` cuts gives a sequence of reals.
* `RealSeq.exists_of_sigma01`: reals `z₀, z₁, …` form a sequence of the model if the conditions
  `p < zₙ` and `zₙ < q` are `Σ⁰₁`.
* `RealSeq.exists_of_abs_sub_le`: reals `z₀, z₁, …` form a sequence of the model if a function of
  the model approximates `zₙ` up to `bₙ · 2⁻ᵏ`, for rational factors `bₙ` that another function of
  the model gives.
* `RealSeq.exists_sub`, `RealSeq.exists_ofQ_mul`: sequences of differences and of rational
  multiples.

## References

* [Simpson2009], §II.4
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Rationals near a real -/

namespace RealQuot

/-- Between two reals `x < y` there is a rational. -/
theorem exists_ofQ_between {x y : RealQuot 𝔐} (h : x < y) :
    ∃ q : QCode 𝔐.N, x < ofQ q ∧ ofQ q < y := by
  induction x using RealQuot.ind with | _ x => ?_
  obtain ⟨k, hk⟩ := exists_twoInvPow_lt (half_pos (sub_pos.2 h))
  have h1 := abs_le.1 (abs_mk_sub_val_le x (k + 1))
  have h2 := ofQ_twoInvPow_pos (𝔐 := 𝔐) k
  rw [ofQ_twoInvPow_succ] at h1
  refine ⟨x.val (k + 1) + QCode.twoInvPow k, ?_, ?_⟩ <;> rw [map_add] <;> linarith

/-- If `x ≤ q` for every rational `q > y`, then `x ≤ y`. -/
lemma le_of_forall_lt_ofQ {x y : RealQuot 𝔐} (h : ∀ q, y < ofQ q → x ≤ ofQ q) : x ≤ y := by
  by_contra hxy
  obtain ⟨q, h1, h2⟩ := exists_ofQ_between (not_le.1 hxy)
  exact (h q h1).not_gt h2

/-- If `q ≤ x` for every rational `q < y`, then `y ≤ x`. -/
lemma le_of_forall_ofQ_lt {x y : RealQuot 𝔐} (h : ∀ q, ofQ q < y → ofQ q ≤ x) : y ≤ x := by
  by_contra hxy
  obtain ⟨q, h1, h2⟩ := exists_ofQ_between (not_le.1 hxy)
  exact (h q h2).not_gt h1

end RealQuot

/-! ### Cuts -/

/-- The condition `P` on rationals, read as a condition on numbers: `c` is a code of a rational that
satisfies `P`. -/
def OnQ (P : QCode 𝔐.N → Prop) (c : 𝔐.N) : Prop := ∃ hc : qValid c, P (QCode.mk c hc)

/-- The conditions `G` and `L` on rationals form a cut. Think of a real `x` with `p ≤ x` for all `p`
with `G p`, and `x ≤ q` for all `q` with `L q`. -/
structure IsCut (G L : QCode 𝔐.N → Prop) : Prop where
  /-- Some rational is below. -/
  lower : ∃ p, G p
  /-- Some rational is above. -/
  upper : ∃ q, L q
  /-- What is below is less than what is above. -/
  lt : ∀ {p q}, G p → L q → p < q
  /-- If `p < q`, then `p` is below or `q` is above. -/
  located : ∀ {p q}, p < q → G p ∨ L q

/-- For every `ε > 0` a cut has a rational `p` below and a rational `q` above with `q - p < ε`.

Proof: take `p₀` below and a step `δ = 2⁻ᵏ < ε/2`. By the least number principle for `Σ⁰₁`
conditions there is a least `j` such that `p₀ + j δ` is above. Then `p₀ + (j-1) δ` is not above, so
`p₀ + (j-2) δ` is below. (If `j = 1`, then `p₀` itself is below.) -/
theorem IsCut.exists_gap {G L : QCode 𝔐.N → Prop} (h : IsCut G L)
    (hL : 𝔐.DefinablePred (𝚺⁰ 1) (OnQ L)) {ε : QCode 𝔐.N} (hε : 0 < ε) :
    ∃ p q, G p ∧ L q ∧ q - p < ε := by
  obtain ⟨p₀, hp₀⟩ := h.lower
  obtain ⟨q₀, hq₀⟩ := h.upper
  obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt (half_pos hε)
  have hδ := QCode.twoInvPow_pos k
  set δ := QCode.twoInvPow k with hδdef
  have hv (j : 𝔐.N) : qValid (qAdd p₀.rep (qMul (qOfZ (zNat j)) (qInvPow2 k))) :=
    qValid_qAdd p₀.valid_rep (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k))
  have hcode (j : 𝔐.N) : OnQ L (qAdd p₀.rep (qMul (qOfZ (zNat j)) (qInvPow2 k))) ↔
      L (p₀ + QCode.ofV j * δ) := by
    have e : QCode.mk _ (hv j) = p₀ + QCode.ofV j * δ := by
      rw [QCode.mk_qAdd p₀.valid_rep (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)),
        QCode.mk_qMul (qValid_qOfZ _) (qValid_qInvPow2 k), QCode.mk_rep, QCode.mk_qOfZ_zNat]
      rfl
    exact ⟨fun ⟨_, h⟩ ↦ e ▸ h, fun h ↦ ⟨hv j, e.symm ▸ h⟩⟩
  obtain ⟨n, hn⟩ := QCode.exists_ofV_lt ((q₀ - p₀) / δ)
  rw [div_lt_iff₀ hδ] at hn
  have hLn : L (p₀ + QCode.ofV n * δ) :=
    (h.located (show q₀ < _ by linarith)).resolve_left fun hG ↦ (h.lt hG hq₀).false
  obtain ⟨j, hj, hmin⟩ := RCA₀.least_number
    (P := fun j ↦ OnQ L (qAdd p₀.rep (qMul (qOfZ (zNat j)) (qInvPow2 k))))
    ((hcode n).2 hLn) (by rm_definability)
  rw [hcode] at hj
  rcases zero_or_succ j with rfl | ⟨i, rfl⟩
  · exact absurd (h.lt hp₀ hj) (by simp)
  have hi := (hcode i).not.1 (hmin i (lt_add_one i))
  rw [map_add, map_one] at hj
  rcases zero_or_succ i with rfl | ⟨l, rfl⟩
  · exact ⟨_, _, hp₀, hj, by rw [map_zero]; linarith⟩
  · rw [map_add, map_one] at hi hj
    exact ⟨p₀ + QCode.ofV l * δ, _, (h.located (by linarith)).resolve_right hi, hj, by linarith⟩

namespace RealSeq

/-- The rational approximations for `exists_of_isCut`: a function of the model finds, for every `n`
and `k`, a rational `c` that has some `p` with `Gₙ p` above `c - 2⁻⁽ᵏ⁺¹⁾` and some `q` with `Lₙ q`
below `c + 2⁻⁽ᵏ⁺¹⁾`. It exists by `Σ⁰₁` selection
([`RCA₀.exists_fun_of_sigma01`](##ReverseMath.RCA₀.exists_fun_of_sigma01)), since `IsCut.exists_gap`
gives such a `c`. -/
private lemma exists_approx {G L : 𝔐.N → QCode 𝔐.N → Prop} (h : ∀ n, IsCut (G n) (L n))
    (hG : 𝔐.DefinableRel (𝚺⁰ 1) fun n c ↦ OnQ (G n) c)
    (hL : 𝔐.DefinableRel (𝚺⁰ 1) fun n c ↦ OnQ (L n) c) :
    ∃ f ∈ 𝔐.funs, ∃ hv : ∀ n k, qValid (f ⟪n, k⟫), ∀ n k, ∃ p q, G n p ∧ L n q ∧
      QCode.mk _ (hv n k) - QCode.twoInvPow (k + 1) < p ∧
        q < QCode.mk _ (hv n k) + QCode.twoInvPow (k + 1) := by
  obtain ⟨f, hf, hfR⟩ := RCA₀.exists_fun_of_sigma01
    (R := fun z c ↦ qValid c ∧
      (∃ p, OnQ (G (π₁ z)) p ∧ qLt (qSub c (qInvPow2 (π₂ z + 1))) p) ∧
      ∃ q, OnQ (L (π₁ z)) q ∧ qLt q (qAdd c (qInvPow2 (π₂ z + 1)))) (fun z ↦ by
    have hL' : 𝔐.DefinablePred (𝚺⁰ 1) (OnQ (L (π₁ z))) := by rm_definability
    obtain ⟨p, q, hp, hq, hpq⟩ := (h (π₁ z)).exists_gap hL' (QCode.twoInvPow_pos (π₂ z + 1))
    refine ⟨p.rep, p.valid_rep, ⟨p.rep, ⟨p.valid_rep, by rwa [QCode.mk_rep]⟩, ?_⟩, q.rep,
      ⟨q.valid_rep, by rwa [QCode.mk_rep]⟩, ?_⟩
    · rw [← QCode.mk_lt_mk (hx := qValid_qSub p.valid_rep (qValid_qInvPow2 _)) (hy := p.valid_rep),
        QCode.mk_qSub p.valid_rep (qValid_qInvPow2 _)]
      exact sub_lt_self _ (QCode.twoInvPow_pos (π₂ z + 1))
    · rw [← QCode.mk_lt_mk (hx := q.valid_rep) (hy := qValid_qAdd p.valid_rep (qValid_qInvPow2 _)),
        QCode.mk_qAdd p.valid_rep (qValid_qInvPow2 _), QCode.mk_rep, QCode.mk_rep]
      change q < p + QCode.twoInvPow (π₂ z + 1)
      linarith) (by rm_definability)
  refine ⟨f, hf, fun n k ↦ (hfR _).1, fun n k ↦ ?_⟩
  obtain ⟨hc, ⟨p, ⟨hp, hGp⟩, h1⟩, q, ⟨hq, hLq⟩, h2⟩ := hfR ⟪n, k⟫
  have h1 := (QCode.mk_lt_mk (hx := qValid_qSub hc (qValid_qInvPow2 _)) (hy := hp)).2 h1
  have h2 := (QCode.mk_lt_mk (hx := hq) (hy := qValid_qAdd hc (qValid_qInvPow2 _))).2 h2
  rw [QCode.mk_qSub hc (qValid_qInvPow2 _)] at h1
  rw [QCode.mk_qAdd hc (qValid_qInvPow2 _)] at h2
  simp only [pi₁_pair, pi₂_pair] at hGp hLq h1 h2
  exact ⟨_, _, hGp, hLq, h1, h2⟩

/-- **Reals from cuts**: if `Gₙ` and `Lₙ` form a cut for every `n`, and both are `Σ⁰₁` uniformly in
`n`, then some sequence of reals `y₀, y₁, …` of the model satisfies `p ≤ yₙ` for all `p` with
`Gₙ p`, and `yₙ ≤ q` for all `q` with `Lₙ q`.

Proof: the `k`-th rational of `yₙ` is the approximation of `exists_approx`. It is within `2⁻⁽ᵏ⁺¹⁾`
of everything between `Gₙ` and `Lₙ`, so the approximations converge fast. -/
theorem exists_of_isCut {G L : 𝔐.N → QCode 𝔐.N → Prop} (h : ∀ n, IsCut (G n) (L n))
    (hG : 𝔐.DefinableRel (𝚺⁰ 1) fun n c ↦ OnQ (G n) c)
    (hL : 𝔐.DefinableRel (𝚺⁰ 1) fun n c ↦ OnQ (L n) c) :
    ∃ y : RealSeq 𝔐, ∀ n, (∀ p, G n p → RealQuot.ofQ p ≤ RealQuot.mk (y.row n)) ∧
      ∀ q, L n q → RealQuot.mk (y.row n) ≤ RealQuot.ofQ q := by
  obtain ⟨f, hf, hfv, key⟩ := exists_approx h hG hL
  let y : RealSeq 𝔐 :=
    { seq := f
      valid := hfv
      mem_funs := hf
      cauchy := fun n k i ↦ by
        obtain ⟨p, q, h1, h2, h3, h4⟩ := key n k
        obtain ⟨p', q', h1', h2', h3', h4'⟩ := key n (k + i)
        have h5 := (h n).lt h1 h2'
        have h6 := (h n).lt h1' h2
        have h7 := QCode.twoInvPow_antitone (show k + 1 ≤ k + i + 1 by simp)
        have h8 := QCode.twoInvPow_succ k
        rw [abs_le]
        constructor <;> linarith }
  refine ⟨y, fun n ↦ ⟨fun p hp ↦ ?_, fun q hq ↦ ?_⟩⟩ <;>
    refine RealQuot.le_of_forall_mul_twoInvPow (c := 2) (by norm_num) 0 fun k _ ↦ ?_ <;>
    obtain ⟨p', q', h1, h2, h3, h4⟩ := key n k <;>
    have h5 := abs_le.1 (RealQuot.abs_mk_sub_val_le (y.row n) k) <;>
    have h6 := QCode.twoInvPow_succ k <;>
    have h7 := QCode.twoInvPow_pos k <;>
    change _ ≤ _ - RealQuot.ofQ (QCode.mk _ (hfv n k)) ∧
      _ - RealQuot.ofQ (QCode.mk _ (hfv n k)) ≤ _ at h5
  · have h8 := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 (show p ≤ QCode.mk _ (hfv n k) +
      QCode.twoInvPow k by linarith [(h n).lt hp h2])
    rw [map_add] at h8
    linarith
  · have h8 := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 (show QCode.mk _ (hfv n k) ≤ q +
      QCode.twoInvPow k by linarith [(h n).lt h1 hq])
    rw [map_add] at h8
    linarith

/-- **Reals from `Σ⁰₁` inequalities**: reals `z₀, z₁, …` form a sequence of reals of the model if
the conditions `p < zₙ` and `zₙ < q` on `n` and the rationals `p`, `q` are `Σ⁰₁`. -/
theorem exists_of_sigma01 {z : 𝔐.N → RealQuot 𝔐}
    (hG : 𝔐.DefinableRel (𝚺⁰ 1) fun n c ↦ OnQ (fun p ↦ RealQuot.ofQ p < z n) c)
    (hL : 𝔐.DefinableRel (𝚺⁰ 1) fun n c ↦ OnQ (fun q ↦ z n < RealQuot.ofQ q) c) :
    ∃ y : RealSeq 𝔐, ∀ n, RealQuot.mk (y.row n) = z n := by
  have hcut (n : 𝔐.N) : IsCut (fun p ↦ RealQuot.ofQ p < z n) fun q ↦ z n < RealQuot.ofQ q :=
    { lower := (RealQuot.exists_ofQ_between (sub_one_lt (z n))).imp fun _ h ↦ h.2
      upper := (RealQuot.exists_ofQ_between (lt_add_one (z n))).imp fun _ h ↦ h.1
      lt := fun h h' ↦ RealQuot.ofQ_lt_ofQ.1 (h.trans h')
      located := fun hpq ↦
        (lt_or_ge _ _).imp_right fun h ↦ h.trans_lt (RealQuot.ofQ_lt_ofQ.2 hpq) }
  obtain ⟨y, hy⟩ := exists_of_isCut hcut hG hL
  exact ⟨y, fun n ↦ le_antisymm (RealQuot.le_of_forall_lt_ofQ (hy n).2)
    (RealQuot.le_of_forall_ofQ_lt (hy n).1)⟩

/-- For large `k` the error `B · 2⁻ᵏ` is less than half of a given `δ > 0`. -/
private lemma exists_error_lt {B δ : RealQuot 𝔐} (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∃ k, 2 * (B * RealQuot.ofQ (QCode.twoInvPow k)) < δ := by
  have hB1 : 0 < 2 * (B + 1) := by linarith
  obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (div_pos hδ hB1)
  rw [lt_div_iff₀ hB1] at hk
  exact ⟨k, by linarith [RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) k]⟩

/-- **Reals from approximations**: let `f` and `b` be functions of the model with codes of rationals
as values, and let `z₀, z₁, …` be reals with `|zₙ - f(n, k)| ≤ bₙ · 2⁻ᵏ` for all `n` and `k`. Then
these reals form a sequence of reals of the model.

Proof: `p < zₙ` iff `p + bₙ · 2⁻ᵏ < f(n, k)` for some `k`, and `zₙ < q` iff `f(n, k) + bₙ · 2⁻ᵏ < q`
for some `k`. So `exists_of_sigma01` applies. -/
theorem exists_of_abs_sub_le {z : 𝔐.N → RealQuot 𝔐} {f b : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hb : b ∈ 𝔐.funs) (hfv : ∀ n k, qValid (f ⟪n, k⟫)) (hbv : ∀ n, qValid (b n))
    (h : ∀ n k, |z n - RealQuot.ofQ (QCode.mk _ (hfv n k))| ≤
      RealQuot.ofQ (QCode.mk _ (hbv n)) * RealQuot.ofQ (QCode.twoInvPow k)) :
    ∃ y : RealSeq 𝔐, ∀ n, RealQuot.mk (y.row n) = z n := by
  have hbk (n k : 𝔐.N) : qValid (qMul (b n) (qInvPow2 k)) :=
    qValid_qMul (hbv n) (qValid_qInvPow2 k)
  have e (n k : 𝔐.N) : RealQuot.ofQ (𝔐 := 𝔐) (QCode.mk _ (hbk n k)) =
      RealQuot.ofQ (QCode.mk _ (hbv n)) * RealQuot.ofQ (QCode.twoInvPow k) := by
    rw [QCode.mk_qMul (hbv n) (qValid_qInvPow2 k), map_mul]; rfl
  have hb0 (n : 𝔐.N) : 0 ≤ RealQuot.ofQ (𝔐 := 𝔐) (QCode.mk _ (hbv n)) := by
    have := (abs_nonneg _).trans (h n 0)
    rwa [QCode.twoInvPow_zero, map_one, _root_.mul_one] at this
  have hG (n c : 𝔐.N) : OnQ (fun p ↦ RealQuot.ofQ p < z n) c ↔
      qValid c ∧ ∃ k, qLt (qAdd c (qMul (b n) (qInvPow2 k))) (f ⟪n, k⟫) := by
    have hlt (hc : qValid c) (k : 𝔐.N) : qLt (qAdd c (qMul (b n) (qInvPow2 k))) (f ⟪n, k⟫) ↔
        RealQuot.ofQ (𝔐 := 𝔐) (QCode.mk c hc) + RealQuot.ofQ (QCode.mk _ (hbv n)) *
          RealQuot.ofQ (QCode.twoInvPow k) < RealQuot.ofQ (QCode.mk _ (hfv n k)) := by
      rw [← e, ← map_add, RealQuot.ofQ_lt_ofQ, ← QCode.mk_qAdd hc (hbk n k), QCode.mk_lt_mk]
    constructor
    · rintro ⟨hc, h'⟩
      obtain ⟨k, hk⟩ := exists_error_lt (hb0 n) (sub_pos.2 h')
      exact ⟨hc, k, (hlt hc k).2 (by linarith [(abs_le.1 (h n k)).2])⟩
    · rintro ⟨hc, k, hk⟩
      have hk := (hlt hc k).1 hk
      exact ⟨hc, by linarith [(abs_le.1 (h n k)).1]⟩
  have hL (n c : 𝔐.N) : OnQ (fun q ↦ z n < RealQuot.ofQ q) c ↔
      qValid c ∧ ∃ k, qLt (qAdd (f ⟪n, k⟫) (qMul (b n) (qInvPow2 k))) c := by
    have hlt (hc : qValid c) (k : 𝔐.N) : qLt (qAdd (f ⟪n, k⟫) (qMul (b n) (qInvPow2 k))) c ↔
        RealQuot.ofQ (QCode.mk _ (hfv n k)) + RealQuot.ofQ (QCode.mk _ (hbv n)) *
          RealQuot.ofQ (QCode.twoInvPow k) < RealQuot.ofQ (𝔐 := 𝔐) (QCode.mk c hc) := by
      rw [← e, ← map_add, RealQuot.ofQ_lt_ofQ, ← QCode.mk_qAdd (hfv n k) (hbk n k), QCode.mk_lt_mk]
    constructor
    · rintro ⟨hc, h'⟩
      obtain ⟨k, hk⟩ := exists_error_lt (hb0 n) (sub_pos.2 h')
      exact ⟨hc, k, (hlt hc k).2 (by linarith [(abs_le.1 (h n k)).1])⟩
    · rintro ⟨hc, k, hk⟩
      have hk := (hlt hc k).1 hk
      exact ⟨hc, by linarith [(abs_le.1 (h n k)).2]⟩
  exact exists_of_sigma01 (by simp only [hG]; rm_definability) (by simp only [hL]; rm_definability)

/-- The differences `xₙ - yₙ` of two sequences of reals form a sequence of reals. -/
theorem exists_sub (x y : RealSeq 𝔐) :
    ∃ z : RealSeq 𝔐, ∀ n,
      RealQuot.mk (z.row n) = RealQuot.mk (x.row n) - RealQuot.mk (y.row n) := by
  have := x.mem_funs
  have := y.mem_funs
  refine exists_of_abs_sub_le (f := fun m ↦ qSub (x.seq m) (y.seq m)) (b := fun _ ↦ qOfZ (zNat 2))
    RCA₀.fun_mem RCA₀.fun_mem (fun n k ↦ qValid_qSub (x.valid n k) (y.valid n k))
    (fun _ ↦ qValid_qOfZ _) fun n k ↦ ?_
  have h1 := abs_le.1 (RealQuot.abs_mk_sub_val_le (x.row n) k)
  have h2 := abs_le.1 (RealQuot.abs_mk_sub_val_le (y.row n) k)
  rw [QCode.mk_qSub (x.valid n k) (y.valid n k), QCode.mk_qOfZ_two, map_sub, map_ofNat]
  change |_ - (RealQuot.ofQ ((x.row n).val k) - RealQuot.ofQ ((y.row n).val k))| ≤ _
  rw [abs_le]
  constructor <;> linarith

/-- The products `cₙ · xₙ` of the rationals `cₙ` of a function of the model and the reals `xₙ` of a
sequence form a sequence of reals. -/
theorem exists_ofQ_mul {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) (hcv : ∀ n, qValid (c n))
    (x : RealSeq 𝔐) : ∃ z : RealSeq 𝔐, ∀ n, RealQuot.mk (z.row n) =
      RealQuot.ofQ (QCode.mk _ (hcv n)) * RealQuot.mk (x.row n) := by
  have := x.mem_funs
  refine exists_of_abs_sub_le (f := fun m ↦ qMul (c (π₁ m)) (x.seq m)) (b := fun n ↦ qAbs (c n))
    RCA₀.fun_mem RCA₀.fun_mem (fun n k ↦ qValid_qMul (by simpa using hcv n) (x.valid n k))
    (fun n ↦ qValid_qAbs (hcv n)) fun n k ↦ ?_
  have e : QCode.mk (qMul (c (π₁ ⟪n, k⟫)) (x.seq ⟪n, k⟫)) (qValid_qMul (by simpa using hcv n)
      (x.valid n k)) = QCode.mk _ (hcv n) * (x.row n).val k := by
    simp only [pi₁_pair]
    rfl
  rw [e, map_mul, ← _root_.mul_sub, abs_mul, QCode.mk_qAbs (hcv n), RealQuot.ofQ_abs]
  exact mul_le_mul_of_nonneg_left (RealQuot.abs_mk_sub_val_le _ _) (abs_nonneg _)

/-- The reals of the sequence `ofRat c` are the rationals with the codes `c n`. -/
lemma mk_row_ofRat {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) (hcv : ∀ n, qValid (c n)) (n : 𝔐.N) :
    RealQuot.mk ((ofRat c hc hcv).row n) = RealQuot.ofQ (QCode.mk _ (hcv n)) := by
  refine RealQuot.mk_eq_of fun k ↦ ?_
  rw [row_val, val_ofRat, ModelReal.val_ofQ, _root_.sub_self, abs_zero]
  have := QCode.twoInvPow_pos k
  positivity

/-- For a sequence `x` of reals, the products `q · x_⟪i, c⟫`, where `q` is the rational with the
code `c`, form a sequence of reals. -/
theorem exists_ofQ_mul_pair (x : RealSeq 𝔐) : ∃ z : RealSeq 𝔐, ∀ i c (hc : qValid c),
    RealQuot.mk (z.row ⟪i, c⟫) = RealQuot.ofQ (QCode.mk c hc) * RealQuot.mk (x.row ⟪i, c⟫) := by
  classical
  let g (n : 𝔐.N) : 𝔐.N := if qValid (π₂ n) then π₂ n else qOfZ (zNat 0)
  have hgv (n : 𝔐.N) : qValid (g n) := by
    unfold g
    split_ifs with h
    exacts [h, qValid_qOfZ _]
  obtain ⟨z, hz⟩ := exists_ofQ_mul (c := g) RCA₀.fun_mem hgv x
  refine ⟨z, fun i c hc ↦ ?_⟩
  have e : g ⟪i, c⟫ = c := by simp [g, hc]
  rw [hz]
  congr 2
  simp only [e]

end RealSeq

end ReverseMath
