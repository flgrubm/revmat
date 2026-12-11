module

public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.Levels
public import ReverseMath.Principles.Supremum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Bolzano–Weierstrass theorem

Every sequence of reals that is bounded in absolute value has a convergent subsequence. Over
[`RCA₀`](##ReverseMath.RCA₀) this is equivalent to arithmetical comprehension ([Simpson2009],
Theorem III.2.2); this file proves the direction from [`ACA`](##ReverseMath.ACA) ([Simpson2009],
Lemma III.2.1) and the reduction of the monotone convergence theorem to it. The reversal is in
[`Principles.Analysis`](##ReverseMath.Principles.Analysis).

## Main definitions

* `RealSeq.AbsBounded x`: `|x_n| ≤ b` for a natural number `b` of the model and all `n`.
* `BolzanoWeierstrass 𝔐`: every sequence of reals of the model that is bounded in absolute value
  has a subsequence `x_(g n)`, for a strictly increasing function `g` of the model, that
  converges.

## Main results

* `RCA₀.mct_of_bolzanoWeierstrass`: `BolzanoWeierstrass` proves
  [`MCT`](##ReverseMath.MCT): a bounded increasing sequence converges if a subsequence does.
* `RCA₀.bolzanoWeierstrass_of_aca`: [`ACA`](##ReverseMath.ACA) proves `BolzanoWeierstrass`.

## Implementation notes

* `BolzanoWeierstrass` from `ACA`: let `a = -b`. By arithmetical comprehension the set of levels
  `a + j · 2⁻ᵏ` that some `x_n` reaches for arbitrarily large `n` exists. For each `k` the last
  level `jₖ` in it gives a window `[p_k, p_k + 2⁻ᵏ)`, with `p_k = a + jₖ · 2⁻ᵏ`, that contains `x_n`
  for arbitrarily large `n` and no `x_n` above it from some `n` on. This is the limit superior of
  `x`. The `p_k` are the rationals of a real `L`. The set of pairs `⟪k, n⟫` with `x_n` in the `k`-th
  window exists by arithmetical comprehension, and a strictly increasing function through it,
  `RCA₀.exists_strictMono_mem`, gives the subsequence, which converges to `L`. This is the proof of
  [Simpson2009], Lemma III.2.1, with the dyadic levels of
  [`Principles.Levels`](##ReverseMath.Principles.Levels) in place of Simpson's `i · 2⁻ᵏ`.
* `RealSeq.AbsBounded` is two-sided boundedness; `RealSeq.Bounded` is boundedness above.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

namespace RealSeq

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- `x` is bounded in absolute value by a natural number `b` of the model: `|x_n| ≤ b` for all
`n`. -/
def AbsBounded (x : RealSeq 𝔐) : Prop := ∃ b : 𝔐.N, ∀ n, (x.row n).DistLe 0 (QCode.ofV b)

/-- A sequence bounded in absolute value is bounded above. -/
lemma AbsBounded.bounded {x : RealSeq 𝔐} (h : x.AbsBounded) : x.Bounded := by
  obtain ⟨b, hb⟩ := h
  refine ⟨b, fun n m ↦ ?_⟩
  have := (abs_le.1 (hb n m)).2
  rw [ModelReal.val_zero] at this
  rw [ModelReal.val_ofQ]
  linarith

/-- If `|x_n| ≤ b` then `-b ≤ x_n`. -/
lemma ofQ_neg_le_of_distLe {x : ModelReal 𝔐} {b : 𝔐.N} (h : x.DistLe 0 (QCode.ofV b)) :
    ModelReal.ofQ (-QCode.ofV b) ≤ x := by
  refine ModelReal.ofQ_le_iff.2 fun m ↦ ?_
  have := (abs_le.1 (h m)).1
  rw [ModelReal.val_zero] at this
  linarith

/-- A bounded increasing sequence is bounded in absolute value: `x₀ ≤ x_n ≤ b`, and `x₀` is
within `1` of its first rational. -/
lemma absBounded_of_increasing {x : RealSeq 𝔐} (hb : x.Bounded) (hinc : x.Increasing) :
    x.AbsBounded := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨c, hc⟩ := QCode.exists_ofV_lt (|x.val 0 0| + 1)
  refine ⟨b + c, fun n m ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · have h0 := hinc.mono 0 n m
    rw [_root_.zero_add] at h0
    have h1 := (abs_le.1 (x.abs_sub_le 0 (k := 0) (m := m) zero_le)).2
    rw [QCode.twoInvPow_zero] at h1
    have h2 := neg_abs_le (x.val 0 0)
    have hb0 : (0 : QCode 𝔐.N) ≤ QCode.ofV b := by
      rw [← map_zero (QCode.ofV (V := 𝔐.N))]; exact QCode.ofV_le_ofV.2 zero_le
    rw [map_add, ModelReal.val_zero]
    simp only [RealSeq.row_val] at h0 ⊢
    linarith
  · have h0 := hb n m
    have hc0 : (0 : QCode 𝔐.N) ≤ QCode.ofV c := by
      rw [← map_zero (QCode.ofV (V := 𝔐.N))]; exact QCode.ofV_le_ofV.2 zero_le
    rw [ModelReal.val_ofQ] at h0
    rw [map_add, ModelReal.val_zero]
    linarith

end RealSeq

section Principles

variable (𝔐 : Model.{u}) [RCA₀ 𝔐]

/-- The Bolzano–Weierstrass theorem: every sequence of reals of the model that is bounded in
absolute value has a convergent subsequence, given by a strictly increasing function of the model
([Simpson2009], Theorem III.2.2 (2)). -/
def BolzanoWeierstrass : Prop := ∀ x : RealSeq 𝔐, x.AbsBounded →
  ∃ g : 𝔐.N → 𝔐.N, ∃ hg : g ∈ 𝔐.funs, StrictMono g ∧ ∃ L, (x.comp g hg).Converges L

end Principles

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- `BolzanoWeierstrass` proves the monotone convergence theorem: if `x_(g n) → L` for a bounded
increasing `x`, then `x_n → L`. For a target `2⁻ᵏ` take `N` for the subsequence and `n ≥ g N`.
Then `x_(g N) ≤ x_n ≤ x_(g (n + N))` since `n ≤ g (n + N)`, and both ends are within `2⁻ᵏ`
of `L`. -/
theorem mct_of_bolzanoWeierstrass (h : BolzanoWeierstrass 𝔐) : MCT 𝔐 := by
  intro x hb hinc
  obtain ⟨g, hg, hmono, L, hL⟩ := h x (RealSeq.absBounded_of_increasing hb hinc)
  refine ⟨L, fun k ↦ ?_⟩
  obtain ⟨N, hN⟩ := hL k
  refine ⟨g N, fun n hn ↦ ?_⟩
  obtain ⟨i, hi⟩ := le_iff_exists_add.1
    ((le_add_right le_rfl).trans (le_apply_of_strictMono hg hmono (n + N)))
  obtain ⟨j, rfl⟩ := le_iff_exists_add.1 hn
  have hup := (x.distLe_row_comp g hg (g N + j + N) L _).1 (hN _ (by simp))
  have hlow := (x.distLe_row_comp g hg N L _).1 (hN N le_rfl)
  refine ModelReal.distLe_iff_leAdd.2 ⟨?_, ?_⟩
  · have hm := hinc.mono (g N + j) i
    rw [← hi] at hm
    have := hm.trans hup.leAdd
    rwa [_root_.zero_add] at this
  · have := hlow.symm.leAdd.trans (hinc.mono (g N) j)
    rwa [_root_.add_zero] at this

/-- The level `a = -b` is at or below every `x_n` of a sequence with `|x_n| ≤ b`. -/
private lemma aboveLevel_zero {x : RealSeq 𝔐} {b : 𝔐.N}
    (hb : ∀ n, (x.row n).DistLe 0 (QCode.ofV b)) (k n : 𝔐.N) :
    x.AboveLevel (-QCode.ofV b) 0 k n := by
  unfold RealSeq.AboveLevel
  rw [RealSeq.level_zero]
  exact RealSeq.ofQ_neg_le_of_distLe (hb n)

/-- **The last levels reached infinitely often**: for `|x_n| ≤ b` and `ACA`, the numbers `jₖ`
such that the level `-b + jₖ · 2⁻ᵏ` is reached by `x_n` for arbitrarily large `n`, and the level
`-b + (jₖ + 1) · 2⁻ᵏ` by no `x_n` from some `n` on, form a function of the model. -/
private lemma exists_infLevels (hA : ACA 𝔐) {x : RealSeq 𝔐} {b : 𝔐.N}
    (hb : ∀ n, (x.row n).DistLe 0 (QCode.ofV b)) :
    ∃ jm ∈ 𝔐.funs, ∀ k, (∀ N, ∃ n, N ≤ n ∧ x.AboveLevel (-QCode.ofV b) (jm k) k n) ∧
      ∃ N, ∀ n, N ≤ n → ¬x.AboveLevel (-QCode.ofV b) (jm k + 1) k n := by
  have := x.mem_funs
  have he : qValid (qNeg (qOfZ (zNat b))) := qValid_qNeg (qValid_qOfZ _)
  have ha : QCode.mk _ he = -QCode.ofV b := by
    rw [QCode.mk_qNeg (qValid_qOfZ _), QCode.mk_qOfZ_zNat]
  obtain ⟨Z, hZ, hZmem⟩ : ∃ Z ∈ 𝔐.sets, ∀ j k, ⟪j, k⟫ ∈ Z ↔
      ∀ N, ∃ n, N ≤ n ∧ x.AboveLevel (-QCode.ofV b) j k n := by
    refine ⟨{p | ∀ N, ∃ n, N ≤ n ∧ ∀ m, qLe (qAdd (qNeg (qOfZ (zNat b)))
      (qMul (qOfZ (zNat (π₁ p))) (qInvPow2 (π₂ p))))
      (qAdd (x.seq ⟪n, m⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))}, hA _ ?_, fun j k ↦ ?_⟩
    · rm_definability
    · simp only [Set.mem_ofPred_eq, pi₁_pair, pi₂_pair]
      rw [← ha]
      exact forall_congr' fun N ↦ exists_congr fun n ↦
        and_congr_right fun _ ↦ (x.aboveLevel_iff_code _ j k n).symm
  obtain ⟨jm, hjm, hjmZ⟩ := RealSeq.exists_boundary hZ
    (fun k ↦ (hZmem _ _).2 fun N ↦ ⟨N, le_rfl, aboveLevel_zero hb k N⟩)
    (fun k ↦ by
      obtain ⟨j, hj⟩ := RealSeq.exists_not_aboveLevel (RealSeq.AbsBounded.bounded ⟨b, hb⟩)
        (-QCode.ofV b) k
      exact ⟨j, fun h ↦ let ⟨n, _, hn⟩ := (hZmem _ _).1 h 0; hj n hn⟩)
  refine ⟨jm, hjm, fun k ↦ ⟨(hZmem _ _).1 (hjmZ k).1, ?_⟩⟩
  have := (hjmZ k).2
  rw [hZmem] at this
  push Not at this
  obtain ⟨N, hN⟩ := this
  exact ⟨N, fun n hn h ↦ (hN n hn) h⟩

/-- **The windows form a set**: the pairs `⟪k, n⟫` such that `x_n` is in the `k`-th window
`[p_k, p_k + 2⁻ᵏ)`, that is at or above the level `jm k` but not at or above the level `jm k + 1`,
form a set of the model. -/
private lemma exists_windowSet (hA : ACA 𝔐) (x : RealSeq 𝔐) {e : 𝔐.N} (he : qValid e)
    {jm : 𝔐.N → 𝔐.N} (hjm : jm ∈ 𝔐.funs) :
    ∃ W ∈ 𝔐.sets, ∀ k n, ⟪k, n⟫ ∈ W ↔ x.AboveLevel (QCode.mk e he) (jm k) k n ∧
      ¬x.AboveLevel (QCode.mk e he) (jm k + 1) k n := by
  have := x.mem_funs
  refine ⟨{p | (∀ m, qLe (qAdd e (qMul (qOfZ (zNat (jm (π₁ p)))) (qInvPow2 (π₁ p))))
      (qAdd (x.seq ⟪π₂ p, m⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))) ∧
    ¬∀ m, qLe (qAdd e (qMul (qOfZ (zNat (jm (π₁ p) + 1))) (qInvPow2 (π₁ p))))
      (qAdd (x.seq ⟪π₂ p, m⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))}, hA _ ?_, fun k n ↦ ?_⟩
  · rm_definability
  · simp only [Set.mem_ofPred_eq, pi₁_pair, pi₂_pair]
    rw [x.aboveLevel_iff_code he, x.aboveLevel_iff_code he]

/-- **`ACA` proves the Bolzano–Weierstrass theorem** ([Simpson2009], Lemma III.2.1). With the levels
`jm` of `exists_infLevels` and `p_k = a + jm k · 2⁻ᵏ`, the windows are compatible, so the `p_k` are
the rationals of a real `L` (`RealSeq.exists_levelReal`). Every window contains some `x_n` beyond
any index, so `RCA₀.exists_strictMono_mem` gives `g` with `x_(g k)` in the `k`-th window, hence
within `2 · 2⁻ᵏ` of `L`. -/
theorem bolzanoWeierstrass_of_aca (hA : ACA 𝔐) : BolzanoWeierstrass 𝔐 := by
  rintro x ⟨b, hb⟩
  obtain ⟨jm, hjm, hjmZ⟩ := exists_infLevels hA hb
  obtain ⟨e, he, ha⟩ : ∃ e, ∃ he : qValid e, QCode.mk e he = -QCode.ofV b :=
    ⟨_, qValid_qNeg (qValid_qOfZ (zNat b)), by
      rw [QCode.mk_qNeg (qValid_qOfZ _), QCode.mk_qOfZ_zNat]⟩
  simp only [← ha] at hjmZ
  -- the windows are compatible
  obtain ⟨L, hL⟩ := RealSeq.exists_levelReal he hjm fun k l ↦ by
    obtain ⟨N, hN⟩ := (hjmZ l).2
    obtain ⟨n, hn, hk⟩ := (hjmZ k).1 N
    refine ⟨n, hk, ?_⟩
    have := RealSeq.lt_of_not_aboveLevel (hN n hn)
    rwa [RealSeq.level_succ] at this
  obtain ⟨W, hW, hWmem⟩ := exists_windowSet hA x he hjm
  obtain ⟨g, hg, hmono, hgW⟩ := exists_strictMono_mem hW fun k s ↦ by
    obtain ⟨N, hN⟩ := (hjmZ k).2
    obtain ⟨n, hn, hk⟩ := (hjmZ k).1 (max N (s + 1))
    exact ⟨n, succ_le_iff_lt.1 ((le_max_right _ _).trans hn),
      (hWmem k n).2 ⟨hk, hN n ((le_max_left _ _).trans hn)⟩⟩
  refine ⟨g, hg, hmono, L, fun k ↦ ⟨k + 1, fun n hn ↦ ?_⟩⟩
  rw [x.distLe_row_comp g hg]
  obtain ⟨h1, h2⟩ := (hWmem n (g n)).1 (hgW n)
  have h2' := RealSeq.lt_of_not_aboveLevel h2
  rw [RealSeq.level_succ] at h2'
  have ht := QCode.twoInvPow_pos n
  have hx : (x.row (g n)).DistLe (ModelReal.ofQ (RealSeq.level (QCode.mk e he) (jm n) n))
      (QCode.twoInvPow n) :=
    ModelReal.distLe_ofQ_iff.2 ⟨ModelReal.le_trans (ModelReal.ofQ_le_ofQ.2 (by linarith)) h1,
      ModelReal.le_of_lt h2'⟩
  have hL' := (ModelReal.distLe_ofQ_val L n).symm
  rw [hL] at hL'
  refine (hx.trans hL').mono ?_
  have := QCode.twoInvPow_antitone hn
  rw [QCode.twoInvPow_succ] at this
  linarith [QCode.twoInvPow_pos k]

end RCA₀

end ReverseMath
