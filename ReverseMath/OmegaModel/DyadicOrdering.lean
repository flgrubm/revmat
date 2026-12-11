module

public import ReverseMath.OmegaModel.Computable
public import ReverseMath.Principles.Ordering
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Linear orderings of `ℕ` by dyadic positions

A computable linear ordering of `ℕ` can be built in stages: at stage `s` the number `s` gets a
*position*, a rational number in `[0, 1]`, and `x ≤ y` in the ordering iff the position of `x` is
at most that of `y`. The ordering is linear as soon as different numbers get different positions,
and computable as soon as the positions are. This file provides such positions, the ordering they
define, and the enumeration of the r.e. (recursively enumerable) sets in stages, which lets a
construction react at stage `s` to what the r.e. sets have shown by then.

## Main definitions

* `Model.enumBy e s u`: `u` is enumerated into `W_e`, the `e`-th r.e. set, by stage `s`.
* `Model.dpos N x`: the position `N x / 2 ^ (x + 1)` of `x`, given the numerators `N`.
* `Model.IsPlacement N left`: the numerators place `0` and `1` at the positions `0` and `1`, and
  each `s ≥ 2` just to the right of an earlier number `left s`.
* `Model.posOrder N`: the ordering of `ℕ` by position.
* `Model.stages init f`: a construction in stages that places one number per stage and keeps a
  state of its own.

## Main results

* `Model.exists_enumBy_iff`: every r.e. set is `W_e` for some `e`.
* `Model.IsPlacement.dpos_injective`: different numbers get different positions.
* `Model.IsPlacement.dpos_mem`: `s` lies strictly between `left s` and every earlier number to the
  right of `left s`.
* `Model.posOrder_mem_recSets`, `Model.IsPlacement.lo_posOrder`: the ordering by position is
  computable if the numerators are, and it is a linear ordering of `ℕ`.
* `Model.primrec_stagesNum`: the numerators of a construction in stages are primitive recursive if
  each stage is.

## Implementation notes

The position of `x` is a fraction with denominator `2 ^ (x + 1)`, so it is given by its numerator
`N x`. The number `s ≥ 2` goes to the position of `left s` plus `2 ^ -(s + 1)`. For example, if
`left 2 = left 3 = 0`, then `2` goes to `1/8` and `3` to `1/16`, between `0` and `2`.

Over the common denominator `2 ^ (s + 1)`, the numerator of the position of `s` is odd, while that
of every `x < s` is even (it is `N x * 2 ^ (s - x)`). So `s` gets a new position, and no earlier
number lies strictly between `left s` and `s`, since no integer lies strictly between two
consecutive integers. Hence `s` lies inside every interval from `left s` to an earlier number
further right, however short. A construction that wants `s` inside such an interval chooses its
left end as `left s`.

## See also

* [`OmegaModel.Computable`](##ReverseMath.OmegaModel.Computable): `REC` and the universal r.e.
  relation `Halts`.
* [`OmegaModel.StableOrdering`](##ReverseMath.OmegaModel.StableOrdering) and
  [`OmegaModel.CohesiveOrdering`](##ReverseMath.OmegaModel.CohesiveOrdering): the orderings of
  Tennenbaum and of Lerman, built this way.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

open Nat.Partrec (Code)

/-! ## The r.e. sets in stages -/

/-- `u` is enumerated into `W_e`, the `e`-th r.e. set, by stage `s`: the `e`-th partial recursive
function halts on input `u` within `s` steps. This is Mathlib's `Nat.Partrec.Code.evaln`, which
also requires `u < s`. -/
def enumBy (e s u : ℕ) : Bool := (Code.evaln s (Denumerable.ofNat Code e) u).isSome

/-- An enumerated number stays enumerated at later stages. -/
lemma enumBy_mono {e k s u : ℕ} (h : k ≤ s) (hk : enumBy e k u = true) : enumBy e s u = true := by
  rw [enumBy, Option.isSome_iff_exists] at hk ⊢
  obtain ⟨x, hx⟩ := hk
  exact ⟨x, Nat.Partrec.Code.evaln_mono h hx⟩

/-- Every r.e. set is `W_e` for some `e`. -/
lemma exists_enumBy_iff {H : Set ℕ} (hH : REPred (· ∈ H)) :
    ∃ e, ∀ y, y ∈ H ↔ ∃ k, enumBy e k y = true := by
  obtain ⟨e, he⟩ := exists_halts hH
  refine ⟨e, fun y ↦ (he y).trans ?_⟩
  simp only [Halts, pair_eq_natPair, Nat.unpair_pair, Part.dom_iff_mem,
    Nat.Partrec.Code.evaln_complete, enumBy, Option.isSome_iff_exists]
  exact ⟨fun ⟨x, k, hx⟩ ↦ ⟨k, x, hx⟩, fun ⟨k, x, hx⟩ ↦ ⟨x, k, hx⟩⟩

/-- Exponentiation is primitive recursive. -/
lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

/-- The enumeration of the r.e. sets in stages is primitive recursive. -/
lemma primrec_enumBy : Primrec fun p : ℕ × ℕ × ℕ ↦ enumBy p.1 p.2.1 p.2.2 :=
  Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
    Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.snd)
      ((Primrec.ofNat Code).comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)

/-! ## Searching below a bound -/

/-- A search below `s` returns at most `s`. -/
lemma findIdx_range_le (p : ℕ → Bool) (s : ℕ) : (List.range s).findIdx p ≤ s := by
  simpa using List.findIdx_le_length (p := p) (xs := List.range s)

/-- A search below `s` that succeeds returns a solution. -/
lemma findIdx_range_spec {p : ℕ → Bool} {s : ℕ} (h : (List.range s).findIdx p < s) :
    p ((List.range s).findIdx p) = true := by
  have h' : (List.range s).findIdx p < (List.range s).length := by simpa using h
  simpa using List.findIdx_getElem (w := h')

/-- A search returns at most any solution. -/
lemma findIdx_range_le_of {p : ℕ → Bool} {s n : ℕ} (h : p n = true) :
    (List.range s).findIdx p ≤ n := by
  by_contra! hlt
  have := List.not_of_lt_findIdx hlt
  simp [h] at this

/-- A search below `s` succeeds if there is a solution below `s`. -/
lemma findIdx_range_lt_of {p : ℕ → Bool} {s n : ℕ} (hn : n < s) (h : p n = true) :
    (List.range s).findIdx p < s :=
  (findIdx_range_le_of h).trans_lt hn

/-! ## Positions -/

/-- The position of `x`, given the numerators `N`: the dyadic rational `N x / 2 ^ (x + 1)`. -/
def dpos (N : ℕ → ℕ) (x : ℕ) : ℚ := N x / 2 ^ (x + 1)

/-- The position of `x` is less than that of `y`, computed during a construction from the list `L`
of the numerators of the numbers placed so far. -/
def posLT (L : List ℕ) (x y : ℕ) : Bool :=
  decide (L.getD x 0 * 2 ^ (y + 1) < L.getD y 0 * 2 ^ (x + 1))

/-- The comparison of positions is primitive recursive. -/
lemma primrec_posLT : Primrec fun p : List ℕ × ℕ × ℕ ↦ posLT p.1 p.2.1 p.2.2 := by
  open Primrec in
  exact (nat_lt.comp
    (nat_mul.comp ((list_getD 0).comp fst (fst.comp snd))
      (primrec_pow.comp (const 2) (succ.comp (snd.comp snd))))
    (nat_mul.comp ((list_getD 0).comp fst (snd.comp snd))
      (primrec_pow.comp (const 2) (succ.comp (fst.comp snd))))).decide

variable {N : ℕ → ℕ}

/-- At scale `2 ^ (s + 1)`, the position of `x ≤ s` has numerator `N x * 2 ^ (s - x)`. -/
lemma dpos_eq {x s : ℕ} (h : x ≤ s) : dpos N x = (N x * 2 ^ (s - x) : ℕ) / 2 ^ (s + 1) := by
  have h2 : (2 : ℚ) ^ (s + 1) = 2 ^ (s - x) * 2 ^ (x + 1) := by
    rw [← pow_add]
    congr 1
    omega
  rw [dpos, h2, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_comm (N x : ℚ),
    mul_div_mul_left _ _ (by positivity)]

/-- Comparing positions at a common scale `2 ^ (s + 1)`. -/
lemma dpos_lt_dpos_iff {x y s : ℕ} (hx : x ≤ s) (hy : y ≤ s) :
    dpos N x < dpos N y ↔ N x * 2 ^ (s - x) < N y * 2 ^ (s - y) := by
  rw [dpos_eq hx, dpos_eq hy, div_lt_div_iff_of_pos_right (by positivity), Nat.cast_lt]

/-- Comparing positions by cross-multiplication. -/
lemma dpos_le_dpos_iff (x y : ℕ) : dpos N x ≤ dpos N y ↔ N x * 2 ^ (y + 1) ≤ N y * 2 ^ (x + 1) := by
  rw [dpos, dpos, div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast

/-- `posLT` compares positions, as long as the list holds the numerators of the compared
numbers. -/
lemma posLT_eq {L : List ℕ} {x y : ℕ} (hx : L.getD x 0 = N x) (hy : L.getD y 0 = N y) :
    posLT L x y = decide (dpos N x < dpos N y) := by
  rw [posLT, hx, hy, decide_eq_decide, dpos, dpos, div_lt_div_iff₀ (by positivity) (by positivity)]
  norm_cast

/-! ## Constructions in stages

The orderings of Tennenbaum and of Lerman are built the same way: each stage updates a state of
the construction (a table of intervals, a memory of strategies) and places one number. -/

/-- A construction in stages, with states in `σ` starting from `init`. At stage `s`, `f s c L`
takes the state `c` and the list `L` of the numerators of the positions of `0, …, s - 1`, and
returns the new state and the numerator of the position of `s`. The result is the state and the
list of numerators after `s` stages. -/
def stages {σ : Type*} (init : σ) (f : ℕ → σ → List ℕ → σ × ℕ) (s : ℕ) : σ × List ℕ :=
  Nat.rec (init, []) (fun s st ↦ ((f s st.1 st.2).1, st.2 ++ [(f s st.1 st.2).2])) s

/-- The numerator of `x` in a construction in stages, fixed at stage `x`. -/
def stagesNum {σ : Type*} (init : σ) (f : ℕ → σ → List ℕ → σ × ℕ) (x : ℕ) : ℕ :=
  (f x (stages init f x).1 (stages init f x).2).2

section Stages

variable {σ : Type*} {init : σ} {f : ℕ → σ → List ℕ → σ × ℕ}

/-- One stage of a construction in stages. -/
lemma stages_succ (s : ℕ) : stages init f (s + 1) =
    ((f s (stages init f s).1 (stages init f s).2).1,
      (stages init f s).2 ++ [stagesNum init f s]) := rfl

/-- After `s` stages, `s` numerators are known. -/
lemma length_stages (s : ℕ) : (stages init f s).2.length = s := by
  induction s with
  | zero => rfl
  | succ s ih => simp [stages_succ, ih]

/-- After `s` stages, the list holds the numerators of `0, …, s - 1`. -/
lemma getD_stages {x s : ℕ} (h : x < s) : (stages init f s).2.getD x 0 = stagesNum init f x := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [stages_succ, List.getD_append _ _ _ _ (by rw [length_stages]; exact h), ih h]
    · rw [stages_succ, List.getD_append_right _ _ _ _ (by rw [length_stages]), length_stages]
      simp

/-- After `s` stages, `posLT` on the list of numerators compares the positions of the numbers
already placed. -/
lemma posLT_stages {x y s : ℕ} (hx : x < s) (hy : y < s) :
    posLT (stages init f s).2 x y =
      decide (dpos (stagesNum init f) x < dpos (stagesNum init f) y) :=
  posLT_eq (getD_stages hx) (getD_stages hy)

/-- A construction in stages is primitive recursive if each stage is. -/
lemma primrec_stages [Primcodable σ] (hf : Primrec fun p : ℕ × σ × List ℕ ↦ f p.1 p.2.1 p.2.2) :
    Primrec (stages init f) := by
  open Primrec in
  have hf₂ : Primrec₂ fun (s : ℕ) (st : σ × List ℕ) ↦ f s st.1 st.2 :=
    hf.comp (pair fst (pair (fst.comp snd) (snd.comp snd)))
  exact nat_rec₁ _ (pair (fst.comp hf₂) (list_concat.comp (snd.comp snd) (snd.comp hf₂)))

/-- The numerators of a construction in stages are primitive recursive if each stage is. -/
lemma primrec_stagesNum [Primcodable σ]
    (hf : Primrec fun p : ℕ × σ × List ℕ ↦ f p.1 p.2.1 p.2.2) : Primrec (stagesNum init f) := by
  open Primrec in
  exact snd.comp (hf.comp (pair Primrec.id (primrec_stages hf)))

end Stages

/-- The numerators `N` place `0` and `1` at the positions `0` and `1`, and each `s ≥ 2` just to the
right of an earlier number `left s`: at the position `dpos N (left s) + 2 ^ -(s + 1)`. -/
structure IsPlacement (N left : ℕ → ℕ) : Prop where
  /-- `0` is at position `0`. -/
  zero : N 0 = 0
  /-- `1` is at position `1`. -/
  one : N 1 = 4
  /-- `left s` is placed before `s`. -/
  left_lt {s : ℕ} : 2 ≤ s → left s < s
  /-- `s` is placed just to the right of `left s`. -/
  eq {s : ℕ} : 2 ≤ s → N s = N (left s) * 2 ^ (s - left s) + 1

namespace IsPlacement

variable {left : ℕ → ℕ} (hN : IsPlacement N left)
include hN

/-- `0` is at the left end of `[0, 1]`. -/
lemma dpos_zero : dpos N 0 = 0 := by simp [dpos, hN.zero]

/-- `1` is at the right end of `[0, 1]`. -/
lemma dpos_one : dpos N 1 = 1 := by
  simp only [dpos, hN.one]
  norm_num

/-- From `2` on, the numerators are odd. -/
lemma odd {s : ℕ} (hs : 2 ≤ s) : N s % 2 = 1 := by
  rw [hN.eq hs]
  obtain ⟨k, hk⟩ : ∃ k, s - left s = k + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (by have := hN.left_lt hs; omega)).symm⟩
  rw [hk, pow_succ, ← mul_assoc]
  omega

/-- Different numbers get different positions. Written over the common denominator `2 ^ (y + 1)`,
the position of `y ≥ 2` has an odd numerator, and that of an earlier `x` an even one. -/
theorem dpos_injective : Function.Injective (dpos N) := by
  have key {x y : ℕ} (hxy : x < y) : dpos N x ≠ dpos N y := by
    intro h
    rcases Nat.lt_or_ge y 2 with hy | hy
    · obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 1 := by omega
      rw [hN.dpos_zero, hN.dpos_one] at h
      exact zero_ne_one h
    · rw [dpos_eq hxy.le, dpos_eq le_rfl, div_left_inj₀ (by positivity), Nat.cast_inj,
        Nat.sub_self, pow_zero, mul_one] at h
      obtain ⟨k, hk⟩ : ∃ k, y - x = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
      have := hN.odd hy
      rw [← h, hk, pow_succ, ← mul_assoc] at this
      omega
  intro x y h
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd h (key hxy)
  · exact hxy
  · exact absurd h.symm (key hxy)

/-- `s ≥ 2` lies strictly between `left s` and every earlier number `r` to the right of
`left s`. -/
theorem dpos_mem {s r : ℕ} (hs : 2 ≤ s) (hr : r < s) (hlr : dpos N (left s) < dpos N r) :
    dpos N (left s) < dpos N s ∧ dpos N s < dpos N r := by
  have hl := hN.left_lt hs
  rw [dpos_lt_dpos_iff hl.le hr.le] at hlr
  rw [dpos_lt_dpos_iff hl.le le_rfl, dpos_lt_dpos_iff le_rfl hr.le, Nat.sub_self, pow_zero,
    mul_one, hN.eq hs]
  obtain ⟨k, hk⟩ : ∃ k, s - left s = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  obtain ⟨k', hk'⟩ : ∃ k, s - r = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (by omega)).symm⟩
  rw [hk, hk', pow_succ, pow_succ, ← mul_assoc, ← mul_assoc] at hlr ⊢
  constructor <;> omega

end IsPlacement

/-! ## The ordering by position -/

/-- The ordering of `ℕ` by position: `x ≤ y` iff the position of `x` is at most that of `y`. -/
def posOrder (N : ℕ → ℕ) : Set ℕ := {p | dpos N (π₁ p) ≤ dpos N (π₂ p)}

/-- The definition of `posOrder N`. -/
lemma pair_mem_posOrder {x y : ℕ} : ⟪x, y⟫ ∈ posOrder N ↔ dpos N x ≤ dpos N y := by
  simp [posOrder]

/-- On `ℕ`, Foundation's projections are those of `Nat.unpair`. -/
private lemma unpair_eq (p : ℕ) : Nat.unpair p = (π₁ p, π₂ p) := by
  conv_lhs => rw [← pair_unpair p, pair_eq_natPair]
  exact Nat.unpair_pair _ _

/-- The ordering by position is computable if the numerators are. -/
theorem posOrder_mem_recSets (hN : Primrec N) : posOrder N ∈ recSets := by
  open Primrec in
  have h : PrimrecPred fun p : ℕ ↦
      N (Nat.unpair p).1 * 2 ^ ((Nat.unpair p).2 + 1) ≤
        N (Nat.unpair p).2 * 2 ^ ((Nat.unpair p).1 + 1) :=
    nat_le.comp
      (nat_mul.comp (hN.comp (fst.comp unpair))
        (primrec_pow.comp (const 2) (succ.comp (snd.comp unpair))))
      (nat_mul.comp (hN.comp (snd.comp unpair))
        (primrec_pow.comp (const 2) (succ.comp (fst.comp unpair))))
  refine (h.of_eq fun p ↦ ?_).computablePred
  rw [unpair_eq, ← dpos_le_dpos_iff]
  rfl

/-- Every number is in the field of the ordering by position. -/
lemma mem_field_posOrder (x : ℕ) : x ∈ field (𝔐 := REC) (posOrder N) :=
  mem_field.2 (pair_mem_posOrder.2 le_rfl)

/-- The ordering by position of a placement is a linear ordering of `ℕ`. -/
theorem IsPlacement.lo_posOrder {left : ℕ → ℕ} (hN : IsPlacement N left) :
    LO (𝔐 := REC) (posOrder N) where
  left_mem_field _ := mem_field_posOrder _
  right_mem_field _ := mem_field_posOrder _
  antisymm h h' :=
    hN.dpos_injective (le_antisymm (pair_mem_posOrder.1 h) (pair_mem_posOrder.1 h'))
  trans h h' := pair_mem_posOrder.2 ((pair_mem_posOrder.1 h).trans (pair_mem_posOrder.1 h'))
  total {i j} _ _ := (le_total (dpos N i) (dpos N j)).imp pair_mem_posOrder.2
    pair_mem_posOrder.2

end Model

end ReverseMath
