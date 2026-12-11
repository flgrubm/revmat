module

public import ReverseMath.Numbers.RealSeq
public import ReverseMath.RCA0.Functions
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dyadic levels of a sequence of reals

Tools for the proofs from arithmetical comprehension that a bounded sequence of reals has a least
upper bound, a limit superior and a convergent subsequence ([Simpson2009], Lemma III.2.1 and Theorem
III.2.2). The *levels* `a + j · 2⁻ᵏ` above a rational anchor `a` form a grid. With arithmetical
comprehension, the set of levels that satisfy an arithmetical condition on the sequence exists; the
highest level `jₖ` in it, for each `k`, gives rationals that converge to a real.

## Main definitions

* `RealSeq.level a j k`: the level `a + j · 2⁻ᵏ`.
* `RealSeq.AboveLevel x a j k n`: `x_n` is at or above the level `a + j · 2⁻ᵏ`.

## Main results

* `RealSeq.lt_of_not_aboveLevel`: a term not at or above a level is below it.
* `RealSeq.aboveLevel_iff_code`: `AboveLevel` at the level of codes, which makes it arithmetical.
* `RealSeq.exists_not_aboveLevel`: a sequence bounded above stays below some level.
* `RealSeq.exists_boundary`: for a set `Z` of pairs `⟪j, k⟫` with `⟪0, k⟫ ∈ Z` and `⟪j, k⟫ ∉ Z` for
  some `j`, the numbers `jₖ` with `⟪jₖ, k⟫ ∈ Z` and `⟪jₖ + 1, k⟫ ∉ Z` form a function of the model.
* `RealSeq.exists_levelReal`: if the levels `a + jₖ · 2⁻ᵏ` are compatible with the sequence, they
  are the rationals of a real.

## See also

* [`Principles.Supremum`](##ReverseMath.Principles.Supremum) and
  [`Principles.BolzanoWeierstrass`](##ReverseMath.Principles.BolzanoWeierstrass): the users.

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

/-- The level `a + j · 2⁻ᵏ` above the anchor `a`. -/
noncomputable def level (a : QCode 𝔐.N) (j k : 𝔐.N) : QCode 𝔐.N :=
  a + QCode.ofV j * QCode.twoInvPow k

/-- Passing to the next level adds `2⁻ᵏ`. -/
lemma level_succ (a : QCode 𝔐.N) (j k : 𝔐.N) :
    level a (j + 1) k = level a j k + QCode.twoInvPow k := by
  unfold level
  rw [map_add, map_one]
  ring

/-- The level `0` is the anchor. -/
@[simp] lemma level_zero (a : QCode 𝔐.N) (k : 𝔐.N) : level a 0 k = a := by
  simp [level]

/-- `x_n` is at or above the level `a + j · 2⁻ᵏ`. -/
def AboveLevel (x : RealSeq 𝔐) (a : QCode 𝔐.N) (j k n : 𝔐.N) : Prop :=
  ModelReal.ofQ (level a j k) ≤ x.row n

/-- A term that is not at or above a level is below it. -/
lemma lt_of_not_aboveLevel {x : RealSeq 𝔐} {a : QCode 𝔐.N} {j k n : 𝔐.N}
    (h : ¬x.AboveLevel a j k n) : x.row n < ModelReal.ofQ (level a j k) :=
  not_not.1 h

/-- The class of the code of the level `a + j · 2⁻ᵏ`, for an anchor `a` given by a code `e`. -/
lemma mk_level {e : 𝔐.N} (he : qValid e) (j k : 𝔐.N) :
    QCode.mk (qAdd e (qMul (qOfZ (zNat j)) (qInvPow2 k)))
      (qValid_qAdd he (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k))) =
      level (QCode.mk e he) j k := by
  rw [QCode.mk_qAdd he (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)),
    QCode.mk_qMul (qValid_qOfZ _) (qValid_qInvPow2 k), QCode.mk_qOfZ_zNat j]
  rfl

/-- `AboveLevel` at the level of codes, which makes it arithmetical in `x`. -/
lemma aboveLevel_iff_code (x : RealSeq 𝔐) {e : 𝔐.N} (he : qValid e) (j k n : 𝔐.N) :
    x.AboveLevel (QCode.mk e he) j k n ↔ ∀ m, qLe
      (qAdd e (qMul (qOfZ (zNat j)) (qInvPow2 k)))
      (qAdd (x.seq ⟪n, m⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
  rw [AboveLevel, ← mk_level he j k]
  exact ModelReal.ofQ_mk_le_iff_code _

/-- **Sequences bounded above stay below some level**: for every `k` there is a level `j` that no
`x_n` reaches, since `x` is bounded and `j · 2⁻ᵏ` is eventually above the bound. -/
lemma exists_not_aboveLevel {x : RealSeq 𝔐} (hb : x.Bounded) (a : QCode 𝔐.N) (k : 𝔐.N) :
    ∃ j, ∀ n, ¬x.AboveLevel a j k n := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨j, hj⟩ := QCode.exists_ofV_lt ((QCode.ofV b - a) * QCode.ofV (Exp.exp k))
  refine ⟨j, fun n hn ↦ ?_⟩
  have hle := ModelReal.le_trans hn (ModelReal.le_iff_leAdd.2 (hb n))
  rw [ModelReal.ofQ_le_ofQ] at hle
  have hE : 0 < QCode.ofV (Exp.exp k) := by
    have := QCode.twoInvPow_pos k
    rw [QCode.twoInvPow_eq_inv] at this
    exact inv_pos.1 this
  have ht : QCode.ofV (Exp.exp k) * QCode.twoInvPow k = 1 := by
    rw [QCode.twoInvPow_eq_inv]
    exact mul_inv_cancel₀ hE.ne'
  have h2 := mul_lt_mul_of_pos_right hj (QCode.twoInvPow_pos k)
  have h3 : (QCode.ofV b - a) * QCode.ofV (Exp.exp k) * QCode.twoInvPow k =
      QCode.ofV b - a := by rw [mul_assoc, ht, mul_one]
  simp only [level] at hle
  linarith

/-- **The boundary of a set of levels**: let `Z` be a set of the model with `⟪0, k⟫ ∈ Z` and some
`⟪j, k⟫ ∉ Z`, for every `k`. The numbers `jₖ` with `⟪jₖ, k⟫ ∈ Z` and `⟪jₖ + 1, k⟫ ∉ Z` form a
function of the model: `jₖ + 1` is the least `j` with `⟪j, k⟫ ∉ Z`. -/
lemma exists_boundary {Z : Set 𝔐.N} (hZ : Z ∈ 𝔐.sets) (h0 : ∀ k, ⟪0, k⟫ ∈ Z)
    (hb : ∀ k, ∃ j, ⟪j, k⟫ ∉ Z) :
    ∃ jm ∈ 𝔐.funs, ∀ k, ⟪jm k, k⟫ ∈ Z ∧ ⟪jm k + 1, k⟫ ∉ Z := by
  have hleast (k : 𝔐.N) : ∃ j, ⟪j + 1, k⟫ ∉ Z ∧ ∀ j' < j, ¬⟪j' + 1, k⟫ ∉ Z := by
    obtain ⟨j, hj⟩ := hb k
    have hj0 : j ≠ 0 := fun h ↦ hj (h ▸ h0 k)
    obtain ⟨j', rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.2 hj0)
    exact RCA₀.least_number (P := fun j ↦ ⟪j + 1, k⟫ ∉ Z) hj
  choose jm hjm hjmmin using hleast
  have := hZ
  refine ⟨jm, RCA₀.fun_mem (hf := RCA₀.definableFn_of_least
    (P := fun k j ↦ ⟪j + 1, k⟫ ∉ Z) hjm hjmmin), fun k ↦ ⟨?_, hjm k⟩⟩
  rcases eq_zero_or_pos (jm k) with h | h
  · rw [h]; exact h0 k
  · obtain ⟨j', hj'⟩ := eq_succ_of_pos h
    have := not_not.1 (hjmmin k j' (by rw [hj']; exact lt_add_one j'))
    rwa [hj']

/-- **The levels form a real**: let `jm` be a function of the model such that the levels
`p_k = a + jm k · 2⁻ᵏ` of a sequence `x` are compatible: for all `k, l` some `x_n` has
`p_k ≤ x_n < p_l + 2⁻ˡ`. Then `p_k < p_l + 2⁻ˡ`, so `|p_k - p_(k+i)| ≤ 2⁻ᵏ`, and the `p_k` are the
rationals of a real. -/
lemma exists_levelReal {x : RealSeq 𝔐} {e : 𝔐.N} (he : qValid e) {jm : 𝔐.N → 𝔐.N}
    (hjm : jm ∈ 𝔐.funs)
    (hc : ∀ k l, ∃ n, ModelReal.ofQ (level (QCode.mk e he) (jm k) k) ≤ x.row n ∧
      x.row n < ModelReal.ofQ (level (QCode.mk e he) (jm l) l + QCode.twoInvPow l)) :
    ∃ L : ModelReal 𝔐, ∀ k, L.val k = level (QCode.mk e he) (jm k) k := by
  have hlt (k l : 𝔐.N) : level (QCode.mk e he) (jm k) k <
      level (QCode.mk e he) (jm l) l + QCode.twoInvPow l := by
    obtain ⟨n, h₁, h₂⟩ := hc k l
    exact ModelReal.ofQ_lt_ofQ.1 (ModelReal.lt_of_le_of_lt h₁ h₂)
  have hcau (k i : 𝔐.N) : |level (QCode.mk e he) (jm k) k -
      level (QCode.mk e he) (jm (k + i)) (k + i)| ≤ QCode.twoInvPow k := by
    have a1 := hlt k (k + i)
    have a2 := hlt (k + i) k
    have := QCode.twoInvPow_antitone (show k ≤ k + i by simp)
    rw [abs_le]
    constructor <;> linarith
  refine ⟨⟨fun k ↦ qAdd e (qMul (qOfZ (zNat (jm k))) (qInvPow2 k)),
    fun k ↦ qValid_qAdd he (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)),
    by
      have := hjm
      exact RCA₀.fun_mem,
    fun k i ↦ ?_⟩, fun k ↦ mk_level he (jm k) k⟩
  rw [mk_level he (jm k) k, mk_level he (jm (k + i)) (k + i)]
  exact hcau k i

end RealSeq

end ReverseMath
