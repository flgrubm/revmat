module

public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.Levels
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Least upper bounds and monotone convergence

Every sequence of reals that is bounded above has a least upper bound, and every bounded increasing
sequence converges. Both are equivalent to arithmetical comprehension over
[`RCA₀`](##ReverseMath.RCA₀) ([Simpson2009], Theorem III.2.2); this file proves the directions from
[`ACA`](##ReverseMath.ACA) and the reduction of the second principle to the first. The reversals are
in [`Principles.Analysis`](##ReverseMath.Principles.Analysis). Sequences of reals are the objects of
[`Numbers.RealSeq`](##ReverseMath.Numbers.RealSeq).

## Main definitions

* `RealSeq.IsSup x s`: `s` is a least upper bound of the sequence `x`.
* `SeqSup 𝔐`: every bounded sequence of reals of the model has a least upper bound.
* `MCT 𝔐`: every bounded increasing sequence of reals of the model converges.

## Main results

* `RCA₀.seqSup_of_aca`: [`ACA`](##ReverseMath.ACA) proves `SeqSup`.
* `RCA₀.mct_of_seqSup`: `SeqSup` proves `MCT` (the supremum of an increasing sequence is its
  limit).
* `RCA₀.mct_of_aca`: `ACA` proves `MCT`.

## Implementation notes

* `SeqSup` from `ACA`: let `a = q₀ - 1`, a rational below `x₀`. The levels `a + j · 2⁻ᵏ` that some
  `x_n` reaches form a set by arithmetical comprehension. For each `k` the last level `jₖ` in the
  set exists since `x` is bounded; the rationals `a + jₖ · 2⁻ᵏ` form the supremum, which is at
  most `2⁻ᵏ` above a term of the sequence and above all of them.
* `RealSeq.IsSup` quantifies over all reals `b` of the model, as in [Simpson2009], Theorem III.2.2.
  `Bounded` is boundedness from above, which suffices for a supremum.

## See also

* [`Principles.Levels`](##ReverseMath.Principles.Levels): the dyadic levels.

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

/-- `s` is a least upper bound of the sequence `x`: `x_n ≤ s` for all `n`, and `s ≤ b` for every
real `b` of the model with `x_n ≤ b` for all `n`. -/
def IsSup (x : RealSeq 𝔐) (s : ModelReal 𝔐) : Prop :=
  (∀ n, x.row n ≤ s) ∧ ∀ b : ModelReal 𝔐, (∀ n, x.row n ≤ b) → s ≤ b

/-- **A supremum is approximated by terms**: for a rational `ε > 0` some `x_n` has `s ≤ x_n + ε`.

Proof: otherwise every `x_n` is below the real `b = s - ε`: if `x_n + ε < s_m` at one index `m`,
it stays so at larger indices, up to the slack `2⁻ᵐ` of the approximations. Then `s ≤ b` as `s`
is least, which is absurd. -/
lemma IsSup.exists_leAdd {x : RealSeq 𝔐} {s : ModelReal 𝔐} (h : x.IsSup s) {ε : QCode 𝔐.N}
    (hε : 0 < ε) : ∃ n, s.LeAdd (x.row n) ε := by
  by_contra hcon
  have hcon' (n : 𝔐.N) : ∃ m, (x.row n).val m + (ε + 2 * QCode.twoInvPow m) < s.val m := by
    have := not_exists.1 hcon n
    unfold ModelReal.LeAdd at this
    push Not at this
    exact this
  -- `b = s - ε` is an upper bound
  have hb : ∀ n, x.row n ≤ s + ModelReal.ofQ (-ε) := by
    intro n
    obtain ⟨m, hm⟩ := hcon' n
    refine ModelReal.le_iff_leAdd.2 (ModelReal.LeAdd.of_eventually (c := 1) zero_le_one m
      fun j hj ↦ ?_)
    have h1 := (ModelReal.val_le_val_add hj s).1
    have h2 := (ModelReal.val_le_val_add hj (x.row n)).2
    have h3 := (ModelReal.val_le_val_add (show j ≤ j + 1 by simp) s).1
    rw [ModelReal.val_add, ModelReal.val_ofQ]
    linarith
  have hs := ModelReal.le_iff_leAdd.1 (h.2 _ hb)
  refine not_le.2 hε (QCode.le_of_forall_mul_twoInvPow (c := 3) (by norm_num) 0 fun m _ ↦ ?_)
  have h1 := hs m
  have h2 := (ModelReal.val_le_val_add (show m ≤ m + 1 by simp) s).2
  rw [ModelReal.val_add, ModelReal.val_ofQ] at h1
  linarith

end RealSeq

section Principles

variable (𝔐 : Model.{u}) [RCA₀ 𝔐]

/-- The monotone convergence theorem: every bounded increasing sequence of reals of the model
converges ([Simpson2009], Theorem III.2.2 (5)). -/
def MCT : Prop := ∀ x : RealSeq 𝔐, x.Bounded → x.Increasing → ∃ L, x.Converges L

/-- Every sequence of reals of the model that is bounded above has a least upper bound
([Simpson2009], Theorem III.2.2 (4)). -/
def SeqSup : Prop := ∀ x : RealSeq 𝔐, x.Bounded → ∃ s, x.IsSup s

end Principles

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- `SeqSup` proves the monotone convergence theorem: the supremum `s` of an increasing sequence
is its limit. Some `x_N` has `s ≤ x_N + 2⁻ᵏ`, and for `n ≥ N` the term `x_n` lies in
`[x_N, s]`. -/
theorem mct_of_seqSup (h : SeqSup 𝔐) : MCT 𝔐 := by
  intro x hb hinc
  obtain ⟨s, hs⟩ := h x hb
  refine ⟨s, fun k ↦ ?_⟩
  obtain ⟨N, hN⟩ := hs.exists_leAdd (QCode.twoInvPow_pos k)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨i, rfl⟩ := le_iff_exists_add.1 hn
  have hle : (x.row (N + i)).LeAdd s (QCode.twoInvPow k) :=
    (ModelReal.le_iff_leAdd.1 (hs.1 _)).mono (QCode.twoInvPow_pos k).le
  have hge := hN.trans (hinc.mono N i)
  rw [add_zero] at hge
  exact ModelReal.distLe_iff_leAdd.2 ⟨hle, hge⟩

/-- The level `a = q₀ - 1` is reached by `x₀`, since `a < x₀`. -/
private lemma aboveLevel_zero (x : RealSeq 𝔐) (k : 𝔐.N) :
    x.AboveLevel (x.val 0 0 - 1) 0 k 0 := by
  unfold RealSeq.AboveLevel
  rw [ModelReal.ofQ_le_iff]
  intro m
  have h := x.abs_sub_le 0 (k := 0) (m := m) zero_le
  rw [QCode.twoInvPow_zero] at h
  have := QCode.twoInvPow_pos m
  have h1 := (abs_le.1 h).2
  simp only [RealSeq.level, map_zero, zero_mul, add_zero, RealSeq.row_val]
  linarith

/-- **The last reached levels**: with `ACA`, the levels `a + j · 2⁻ᵏ` reached by some term form a
set, and for each `k` the numbers `jₖ` with `a + jₖ · 2⁻ᵏ` reached and `a + (jₖ + 1) · 2⁻ᵏ` not
reached form a function of the model. -/
private lemma exists_lastLevels (hA : ACA 𝔐) {x : RealSeq 𝔐} (hb : x.Bounded) :
    ∃ jm ∈ 𝔐.funs, ∀ k, (∃ n, x.AboveLevel (x.val 0 0 - 1) (jm k) k n) ∧
      ∀ n, ¬x.AboveLevel (x.val 0 0 - 1) (jm k + 1) k n := by
  have := x.mem_funs
  have he := qValid_qSub (x.valid 0 0) (qValid_qOfZ (zNat (1 : 𝔐.N)))
  have ha : QCode.mk _ he = x.val 0 0 - 1 := by
    rw [QCode.mk_qSub (x.valid 0 0) (qValid_qOfZ _), QCode.mk_qOfZ_one]
    rfl
  obtain ⟨Z, hZ, hZmem⟩ : ∃ Z ∈ 𝔐.sets, ∀ j k, ⟪j, k⟫ ∈ Z ↔
      ∃ n, x.AboveLevel (x.val 0 0 - 1) j k n := by
    refine ⟨{p | ∃ n, ∀ m, qLe (qAdd (qSub (x.seq ⟪0, 0⟫) (qOfZ (zNat 1)))
      (qMul (qOfZ (zNat (π₁ p))) (qInvPow2 (π₂ p))))
      (qAdd (x.seq ⟪n, m⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))}, hA _ ?_, fun j k ↦ ?_⟩
    · rm_definability
    · simp only [Set.mem_ofPred_eq, pi₁_pair, pi₂_pair]
      rw [← ha]
      exact exists_congr fun n ↦ (x.aboveLevel_iff_code _ j k n).symm
  obtain ⟨jm, hjm, hjmZ⟩ := RealSeq.exists_boundary hZ
    (fun k ↦ (hZmem _ _).2 ⟨0, aboveLevel_zero x k⟩)
    (fun k ↦ let ⟨j, hj⟩ := RealSeq.exists_not_aboveLevel hb (x.val 0 0 - 1) k
      ⟨j, fun h ↦ let ⟨n, hn⟩ := (hZmem _ _).1 h; hj n hn⟩)
  exact ⟨jm, hjm, fun k ↦ ⟨(hZmem _ _).1 (hjmZ k).1,
    fun n hn ↦ (hjmZ k).2 ((hZmem _ _).2 ⟨n, hn⟩)⟩⟩

/-- **`ACA` proves that bounded sequences have a least upper bound** ([Simpson2009], Theorem
III.2.2, (1) → (4)). With the last reached levels `p_k = a + jₖ · 2⁻ᵏ` of `exists_lastLevels`, some
`x_n` has `p_k ≤ x_n` and every `x_n` is below `p_l + 2⁻ˡ`, so the `p_k` are the rationals of a real
`L`. Every `x_n` is below `L` up to `3 · 2⁻ᵏ` for all `k`, and every upper bound `b` is above some
`x_n ≥ p_k`, so `L ≤ b`. -/
theorem seqSup_of_aca (hA : ACA 𝔐) : SeqSup 𝔐 := by
  intro x hb
  obtain ⟨jm, hjm, hjmZ⟩ := exists_lastLevels hA hb
  have he := qValid_qSub (x.valid 0 0) (qValid_qOfZ (zNat (1 : 𝔐.N)))
  have ha : QCode.mk _ he = x.val 0 0 - 1 := by
    rw [QCode.mk_qSub (x.valid 0 0) (qValid_qOfZ _), QCode.mk_qOfZ_one]
    rfl
  simp only [← ha] at hjmZ
  have hup (l n : 𝔐.N) : x.row n < ModelReal.ofQ
      (RealSeq.level (QCode.mk _ he) (jm l) l + QCode.twoInvPow l) := by
    have := RealSeq.lt_of_not_aboveLevel ((hjmZ l).2 n)
    rwa [RealSeq.level_succ] at this
  obtain ⟨L, hL⟩ := RealSeq.exists_levelReal he hjm fun k l ↦
    let ⟨n, hn⟩ := (hjmZ k).1; ⟨n, hn, hup l n⟩
  refine ⟨L, fun n ↦ ?_, fun b hb ↦ ?_⟩
  · refine ModelReal.le_iff_leAdd.2 (ModelReal.LeAdd.of_eventually (c := 3) (by norm_num) 0
      fun j _ ↦ ?_)
    have h := ModelReal.le_ofQ_iff.1 (ModelReal.le_of_lt (hup j n)) j
    rw [hL]
    linarith
  · refine ModelReal.le_iff_leAdd.2 fun m ↦ ?_
    obtain ⟨n, hn⟩ := (hjmZ m).1
    have h := ModelReal.ofQ_le_iff.1 (ModelReal.le_trans hn (hb n)) m
    rw [hL]
    linarith

/-- `ACA` proves the monotone convergence theorem: it proves that the bounded sequence has a
supremum, which is its limit. -/
theorem mct_of_aca (hA : ACA 𝔐) : MCT 𝔐 := mct_of_seqSup (seqSup_of_aca hA)

end RCA₀

end ReverseMath
