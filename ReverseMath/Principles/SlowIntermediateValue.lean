module

public import ReverseMath.Numbers.SlowRealFunction
public import ReverseMath.Principles.LimitHomogeneousBounding
import ReverseMath.Principles.IntermediateValue
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The intermediate value theorem for reals without a rate

Over [`RCA₀`](##ReverseMath.RCA₀), the intermediate value theorem for reals **without a rate**
([`Numbers.SlowReal`](##ReverseMath.Numbers.SlowReal)) is equivalent to the bounding scheme `BΣ⁰₂`
([FreundPischkeUftring2026], Theorem 3.8). For the reals **with a rate** it is provable in `RCA₀`
([`Principles.IntermediateValue`](##ReverseMath.Principles.IntermediateValue)). So this theorem
needs more without a rate, since `RCA₀` does not prove `BΣ⁰₂` ([Hirschfeldt2014], §4.6; not
formalized here).

The reason is the sign of a real. The usual proof halves the interval again and again and needs the
sign of `f` at each midpoint `q`. With a rate, a search through the rationals of `f(q)` finds the
sign if `f(q)` is not `0`. Without a rate, the rationals of `f(q)` can change their sign many times
before they settle, and no search tells which change is the last one.

`BΣ⁰₂` says that if every `j < a` has an `m` with `θ(j, m)`, for a `Σ⁰₂` formula `θ`, then one bound
on `m` works for all `j < a`. Here it gives one index from which on the signs at finitely many
points have settled.

## Main definitions

* `SlowIntermediateValue 𝔐`: if `f` is continuous on `[0, 1]` and `f(0) < 0 < f(1)`, then
  `f(x) = 0` for some `x` in `[0, 1]`.

## Main results

* `RCA₀.slowIntermediateValue_iff_bSigma0_two`: `SlowIntermediateValue` is equivalent to `BΣ⁰₂`.

## Implementation notes

* **`BΣ⁰₂` to the theorem: bisection with errors.** The sign of the real `f(q)` cannot be computed,
  but the sign of its `n`-th rational `f(q)_n` can. For every `n`, do `n` steps of the bisection of
  `[0, 1]` with the signs of the rationals `f(q)_n` at the midpoints `q`, and let `x_n` be the left
  end of the last interval. The midpoints are of the form `j / 2ᵏ`. If `f` is `0` at one of them,
  the theorem holds. Otherwise the sign of `f(q)_n` is that of `f(q)` for each `q` and all large
  `n`. For the finitely many points `j / 2ᵏ` in `[0, 1]` with a given `k`, `BΣ⁰₂` gives one index
  from which on all these signs are right. From there on the first `k` steps do not change any more,
  so `x_n` stays in one interval of length `2⁻ᵏ`, with `f < 0` at the left end and `f > 0` at the
  right end. Hence the `x_n` are a Cauchy sequence and represent a real `x`. There are points
  arbitrarily close to `x` where `f` is negative, and others where it is positive, so `f(x) = 0`.
* **The theorem to `BΣ⁰₂`: a jump that avoids every point.** If `BΣ⁰₂` fails, there is a function
  `V` with values below some number `b` such that for every number `v`, either `V i < v` for all
  large `i`, or `V i > v` for all large `i`. This is
  [`RCA₀.exists_bounded_of_not_bSigma0_two`](##ReverseMath.RCA₀.exists_bounded_of_not_bSigma0_two).
  Let `f(q)_i` be `-1` if `q ≤ V i / b`, and `1` otherwise. So the `i`-th approximation of `f` jumps
  at the point `V i / b`, and this point moves with `i`. For every real `x`, the jump is eventually
  on one side of `x` and of all rationals near `x`. From then on `f(q)_i` is constant near `x`, so
  `f` is continuous at `x`. But `f(0) = -1` and `f(1) = 1`, and `f` has no other values.

## See also

* [`Principles.LimitHomogeneousBounding`](##ReverseMath.Principles.LimitHomogeneousBounding): the
  function `V`.

## References

* [FreundPischkeUftring2026]
* [Hirschfeldt2014], §4.6
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

/-- The intermediate value theorem for reals **without a rate**: if `f` is continuous on `[0, 1]`
and `f(0) < 0 < f(1)`, then `f(x) = 0` for some real `x` with `0 ≤ x ≤ 1`
([FreundPischkeUftring2026], Theorem 3.8 (ii)). -/
def SlowIntermediateValue (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ (f : SlowRealFun 𝔐) (h : f.ContinuousOnUnit),
    f.eval 0 h.inDom_zero < 0 → 0 < f.eval 1 h.inDom_one →
    ∃ x, ∃ hx : f.InDom x, 0 ≤ x ∧ x ≤ 1 ∧ SlowReal.REq (f.eval x hx) 0

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Bisection with errors -/

/-- The code of the rational `j 2⁻ᵏ`. -/
private noncomputable def dy (j k : 𝔐.N) : 𝔐.N := qMul (qOfZ (zNat j)) (qInvPow2 k)

private lemma qValid_dy (j k : 𝔐.N) : qValid (dy j k) :=
  qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)

private lemma mk_dy (j k : 𝔐.N) :
    QCode.mk (dy j k) (qValid_dy j k) = QCode.ofV j * QCode.twoInvPow k := by
  unfold dy
  rw [QCode.mk_qMul (qValid_qOfZ _) (qValid_qInvPow2 k), QCode.mk_qOfZ_zNat]
  rfl

private lemma mk_dy_mem {j k : 𝔐.N} (h : j ≤ Exp.exp k) :
    0 ≤ QCode.mk (dy j k) (qValid_dy j k) ∧ QCode.mk (dy j k) (qValid_dy j k) ≤ 1 := by
  have h0 : (0 : QCode 𝔐.N) ≤ QCode.ofV j := by
    rw [← map_zero QCode.ofV]; exact QCode.ofV_le_ofV.2 zero_le
  have hp := QCode.twoInvPow_pos k
  rw [mk_dy]
  refine ⟨by positivity, ?_⟩
  rw [QCode.twoInvPow_eq_inv, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (QCode.ofV_le_ofV.2 h) (h0.trans (QCode.ofV_le_ofV.2 h))

/-- `f(q)_n < 0` for the dyadic rational `q = j 2⁻ᵏ`. -/
private def NegAt (f : SlowRealFun 𝔐) (n j k : 𝔐.N) : Prop :=
  qLt (f.seq ⟪dy j k, n⟫) (qOfZ (zNat 0))

private lemma negAt_iff {f : SlowRealFun 𝔐} {n j k : 𝔐.N} : NegAt f n j k ↔ f.val (dy j k) n < 0 :=
  (QCode.mk_lt_mk (hx := f.valid _ _) (hy := qValid_qOfZ _)).symm

/-- The sign of `f(q)_n`, for `q = j 2⁻ᵏ`, is eventually the sign of `f(q)`, unless `f(q) = 0`. -/
private lemma eventually_negAt {f : SlowRealFun 𝔐} {x : SlowReal 𝔐} (hx : f.InDom x)
    (h0 : ¬SlowReal.REq (f.eval x hx) 0) {j k : 𝔐.N}
    (hjk : SlowRealQuot.mk x = SlowRealQuot.ofQ (QCode.mk (dy j k) (qValid_dy j k))) :
    ∃ N, ∀ n, N ≤ n → (NegAt f n j k ↔ f.eval x hx < 0) := by
  have hne : SlowRealQuot.mk (f.eval x hx) ≠ 0 := fun h ↦ h0 (SlowRealQuot.mk_eq_zero_iff.1 h)
  obtain ⟨ε, hε, hlt⟩ := SlowRealQuot.exists_ofQ_lt (abs_pos.2 hne)
  obtain ⟨δ, hδ, N, hN⟩ := hx.exists_abs_eval_sub_le hε
  refine ⟨N, fun n hn ↦ ?_⟩
  have h₁ := abs_le.1 (hN _ (qValid_dy j k)
    (by rw [hjk, _root_.sub_self, abs_zero]; exact SlowRealQuot.ofQ_pos.2 hδ) n hn)
  rw [negAt_iff, ← SlowRealQuot.mk_lt_mk, ← SlowRealQuot.ofQ_lt_ofQ (𝔐 := 𝔐), map_zero]
  change _ ↔ SlowRealQuot.mk (f.eval x hx) < 0
  constructor <;> intro h <;> rcases lt_abs.1 hlt with h' | h' <;> linarith [h₁.1, h₁.2]

/-- **The bisections**: a function `J` of the model such that the interval
`[J ⟪n, k⟫ / 2ᵏ, (J ⟪n, k⟫ + 1) / 2ᵏ]` is the result of halving `[0, 1]` for `k` times, where `f` is
replaced by the function `q ↦ f(q)_n`. Each step keeps the right half if this function is negative
at the midpoint, and the left half otherwise. -/
private lemma exists_bisections (f : SlowRealFun 𝔐) : ∃ J ∈ 𝔐.funs, (∀ n, J ⟪n, 0⟫ = 0) ∧
    (∀ n k, NegAt f n (2 * J ⟪n, k⟫ + 1) (k + 1) → J ⟪n, k + 1⟫ = 2 * J ⟪n, k⟫ + 1) ∧
    ∀ n k, ¬NegAt f n (2 * J ⟪n, k⟫ + 1) (k + 1) → J ⟪n, k + 1⟫ = 2 * J ⟪n, k⟫ := by
  classical
  have := f.mem_funs
  obtain ⟨J, hJ, hJ0, hJS⟩ := RCA₀.exists_rec₂ (fun _ ↦ (0 : 𝔐.N))
    (g := fun n k s ↦ if NegAt f n (2 * s + 1) (k + 1) then 2 * s + 1 else 2 * s)
    (hg := by unfold NegAt dy; rm_definability)
  exact ⟨J, hJ, hJ0, fun n k h ↦ by rw [hJS, ite_eq_left h],
    fun n k h ↦ by rw [hJS, ite_eq_right h]⟩

/-- The value of `f` at the dyadic rational `j 2⁻ᵏ` is negative. -/
private def Low (f : SlowRealFun 𝔐) (j k : 𝔐.N) : Prop :=
  ∃ hx : f.InDom (SlowReal.ofQ (QCode.mk (dy j k) (qValid_dy j k))), f.eval _ hx < 0

/-- The numbers `2 j / 2ᵏ⁺¹` and `j / 2ᵏ` are equal, so `f` has the same sign there. -/
private lemma low_two_mul {f : SlowRealFun 𝔐} {j k : 𝔐.N} : Low f (2 * j) (k + 1) ↔ Low f j k := by
  have e : QCode.mk (dy (2 * j) (k + 1)) (qValid_dy _ _) = QCode.mk (dy j k) (qValid_dy _ _) := by
    rw [mk_dy, mk_dy, QCode.twoInvPow_succ, map_mul, map_ofNat]; ring
  unfold Low
  rw [e]

/-- The condition `f(0) < 0 < f(1)`, for the dyadic rationals `0 / 2⁰` and `1 / 2⁰`. -/
private lemma low_zero_and_not_low_one {f : SlowRealFun 𝔐} (h : f.ContinuousOnUnit)
    (h0 : f.eval 0 h.inDom_zero < 0) (h1 : 0 < f.eval 1 h.inDom_one) :
    Low f 0 0 ∧ ¬Low f 1 0 := by
  have e0 : QCode.mk (dy (0 : 𝔐.N) 0) (qValid_dy _ _) = 0 := by simp [mk_dy]
  have e1 : QCode.mk (dy (1 : 𝔐.N) 0) (qValid_dy _ _) = 1 := by simp [mk_dy]
  unfold Low
  rw [e0, e1]
  exact ⟨⟨h.inDom_zero, h0⟩, fun ⟨_, h'⟩ ↦ h1.not_gt h'⟩

/-- **One index for all signs with denominator at most `2ᵏ`.** Suppose `f` has no zero in `[0, 1]`.
By `BΣ⁰₂` there is `N` such that for all `n ≥ N` the rational `f(q)_n` is negative iff the real
`f(q)` is, for all `q = j 2^(-k')` in `[0, 1]` with `k' ≤ k`. The bounding scheme is applied to the
`Π⁰₁` statement that the sign of `f(q)_n` does not change from `N` on. -/
private lemma exists_forall_negAt_iff (hB : BSigma0 2 𝔐) {f : SlowRealFun 𝔐}
    (h : f.ContinuousOnUnit)
    (hno : ∀ x hx, 0 ≤ x → x ≤ 1 → ¬SlowReal.REq (f.eval x hx) 0) (k : 𝔐.N) :
    ∃ N, ∀ n, N ≤ n → ∀ k' ≤ k, ∀ j ≤ Exp.exp k', NegAt f n j k' ↔ Low f j k' := by
  have hsign {j k : 𝔐.N} (hj : j ≤ Exp.exp k) : ∃ N, ∀ n, N ≤ n → (NegAt f n j k ↔ Low f j k) := by
    have h₀ := SlowReal.ofQ_le_ofQ (𝔐 := 𝔐).2 (mk_dy_mem hj).1
    have h₁ := SlowReal.ofQ_le_ofQ (𝔐 := 𝔐).2 (mk_dy_mem hj).2
    have hx := h _ h₀ h₁
    exact (eventually_negAt hx (hno _ hx h₀ h₁) rfl).imp fun N hN n hn ↦
      (hN n hn).trans ⟨fun h ↦ ⟨hx, h⟩, fun h ↦ h.2⟩
  have := f.mem_funs
  obtain ⟨N, hN⟩ := (bSigma0_succ_iff_bPi0.1 hB)
    (fun p N ↦ ∀ n n', N ≤ n → N ≤ n' → π₁ p ≤ Exp.exp (π₂ p) →
      NegAt f n (π₁ p) (π₂ p) → NegAt f n' (π₁ p) (π₂ p))
    (by unfold NegAt dy; rm_definability) (⟪Exp.exp k, k⟫ + 1) fun p _ ↦ by
      by_cases hp : π₁ p ≤ Exp.exp (π₂ p)
      · obtain ⟨N, hN⟩ := hsign hp
        exact ⟨N, fun n n' hn hn' _ h ↦ (hN n' hn').2 ((hN n hn).1 h)⟩
      · exact ⟨0, fun _ _ _ _ h ↦ absurd h hp⟩
  refine ⟨N, fun n hn k' hk j hj ↦ ?_⟩
  obtain ⟨N₁, hN₁, hc⟩ := hN ⟪j, k'⟫ (lt_succ_iff_le.2
    (pair_le_pair (hj.trans (exp_monotone_le.2 hk)) hk))
  simp only [pi₁_pair, pi₂_pair] at hc
  obtain ⟨N₂, hN₂⟩ := hsign hj
  rw [← hN₂ (max n N₂) (le_max_right _ _)]
  have hn₁ := hN₁.le.trans hn
  exact ⟨hc _ _ hn₁ (hn₁.trans (le_max_left _ _)) hj, hc _ _ (hn₁.trans (le_max_left _ _)) hn₁ hj⟩

/-- **The bisections become constant.** Suppose `f` has no zero in `[0, 1]`, and `f(0) < 0 < f(1)`.
Under `BΣ⁰₂`, for every `k` there is `N` such that for all `n ≥ N` the first `k` steps of the
bisection with the rationals `f(q)_n` are the same and lead to an interval `[a, b]` with `f(a) < 0`
and not `f(b) < 0`. By induction on the number of steps, with `N` from
`exists_forall_negAt_iff`. -/
private lemma exists_bisection_eq (hB : BSigma0 2 𝔐) {f : SlowRealFun 𝔐} (h : f.ContinuousOnUnit)
    (h0 : f.eval 0 h.inDom_zero < 0) (h1 : 0 < f.eval 1 h.inDom_one)
    (hno : ∀ x hx, 0 ≤ x → x ≤ 1 → ¬SlowReal.REq (f.eval x hx) 0) {J : 𝔐.N → 𝔐.N}
    (hJ : J ∈ 𝔐.funs) (hJ0 : ∀ n, J ⟪n, 0⟫ = 0)
    (hJ1 : ∀ n k, NegAt f n (2 * J ⟪n, k⟫ + 1) (k + 1) → J ⟪n, k + 1⟫ = 2 * J ⟪n, k⟫ + 1)
    (hJ2 : ∀ n k, ¬NegAt f n (2 * J ⟪n, k⟫ + 1) (k + 1) → J ⟪n, k + 1⟫ = 2 * J ⟪n, k⟫)
    (hJe : ∀ n k, J ⟪n, k⟫ + 1 ≤ Exp.exp k) (k : 𝔐.N) :
    ∃ N j, j + 1 ≤ Exp.exp k ∧
      ∀ n, N ≤ n → J ⟪n, k⟫ = j ∧ NegAt f n j k ∧ ¬NegAt f n (j + 1) k := by
  obtain ⟨N, hN⟩ := exists_forall_negAt_iff hB h hno k
  have hodd (n k' : 𝔐.N) : 2 * J ⟪n, k'⟫ + 1 ≤ Exp.exp (k' + 1) := by
    have : 2 * (J ⟪n, k'⟫ + 1) ≤ 2 * Exp.exp k' := by gcongr; exact hJe n k'
    rw [exp_succ]
    exact le_trans (by rw [mul_add, _root_.mul_one]; gcongr; exact one_le_two) this
  have hconst {n : 𝔐.N} (hn : N ≤ n) (k' : 𝔐.N) : k' ≤ k → J ⟪n, k'⟫ = J ⟪N, k'⟫ := by
    refine RCA₀.induction (P := fun k' ↦ k' ≤ k → J ⟪n, k'⟫ = J ⟪N, k'⟫)
      (fun _ ↦ by rw [hJ0, hJ0]) (fun k' ih hk ↦ ?_) k'
    have ih := ih ((lt_add_one k').le.trans hk)
    have hs := ((hN n hn _ hk _ (hodd n k')).trans (ih ▸ hN N le_rfl _ hk _ (ih ▸ hodd n k')).symm)
    by_cases hneg : NegAt f n (2 * J ⟪n, k'⟫ + 1) (k' + 1)
    · rw [hJ1 n k' hneg, hJ1 N k' (ih ▸ hs.1 hneg), ih]
    · rw [hJ2 n k' hneg, hJ2 N k' (fun h ↦ hneg (hs.2 (ih ▸ h))), ih]
  have hinv (k' : 𝔐.N) : k' ≤ k → NegAt f N (J ⟪N, k'⟫) k' ∧ ¬NegAt f N (J ⟪N, k'⟫ + 1) k' := by
    have := f.mem_funs
    refine RCA₀.induction (P := fun k' ↦ k' ≤ k →
      NegAt f N (J ⟪N, k'⟫) k' ∧ ¬NegAt f N (J ⟪N, k'⟫ + 1) k') (fun hk ↦ ?_)
      (fun k' ih hk ↦ ?_) k' (by unfold NegAt dy; rm_definability)
    · rw [hJ0, _root_.zero_add, hN N le_rfl 0 hk 0 zero_le, hN N le_rfl 0 hk 1 (by simp)]
      exact low_zero_and_not_low_one h h0 h1
    · have hk' := (lt_add_one k').le.trans hk
      obtain ⟨ih1, ih2⟩ := ih hk'
      have hJle := hJe N k'
      have hlow := (hN N le_rfl k' hk' _ (le_self_add.trans hJle)).1 ih1
      have hhigh := fun h ↦ ih2 ((hN N le_rfl k' hk' _ hJle).2 h)
      have hlt := hJe N (k' + 1)
      by_cases hneg : NegAt f N (2 * J ⟪N, k'⟫ + 1) (k' + 1)
      · have e : 2 * J ⟪N, k'⟫ + 1 + 1 = 2 * (J ⟪N, k'⟫ + 1) := by ring
        rw [hJ1 N k' hneg] at hlt ⊢
        refine ⟨hneg, fun h ↦ hhigh ?_⟩
        rw [← low_two_mul, ← e]
        exact (hN N le_rfl _ hk _ hlt).1 h
      · rw [hJ2 N k' hneg] at hlt ⊢
        exact ⟨(hN N le_rfl _ hk _ (le_self_add.trans hlt)).2 (low_two_mul.2 hlow), hneg⟩
  obtain ⟨hl, hr⟩ := hinv k le_rfl
  refine ⟨N, J ⟪N, k⟫, hJe N k, fun n hn ↦ ⟨hconst hn k le_rfl, ?_, fun h ↦ hr ?_⟩⟩
  · exact (hN n hn k le_rfl _ (le_self_add.trans (hJe N k))).2
      ((hN N le_rfl k le_rfl _ (le_self_add.trans (hJe N k))).1 hl)
  · exact (hN N le_rfl k le_rfl _ (hJe N k)).2 ((hN n hn k le_rfl _ (hJe N k)).1 h)

/-- **A zero from signs.** Suppose that for every `η > 0` and all large `n` there are rationals `a`
and `b` within `η` of `x_n` with `f(a)_n < 0 ≤ f(b)_n`. Then `f(x) = 0`: for large `n` the rational
`f(x_n)_n` is close to both `f(a)_n` and `f(b)_n`. -/
private lemma rEq_zero_of_signs {f : SlowRealFun 𝔐} {x : SlowReal 𝔐} (hx : f.InDom x)
    (h : ∀ η > 0, ∃ N, ∀ n, N ≤ n → ∃ a b, ∃ ha : qValid a, ∃ hb : qValid b,
      |x.val n - QCode.mk a ha| ≤ η ∧ |x.val n - QCode.mk b hb| ≤ η ∧
        f.val a n < 0 ∧ 0 ≤ f.val b n) : SlowReal.REq (f.eval x hx) 0 := by
  refine SlowReal.rEq_iff_near.2 fun ε hε ↦ ?_
  obtain ⟨δ, hδ, N, hN⟩ := hx ε hε
  have hδ' : 0 < δ / 3 := by positivity
  obtain ⟨N', hN'⟩ := h (δ / 3) hδ'
  obtain ⟨M, hM⟩ := x.exists_abs_mk_sub_ofQ_val_le hδ'
  refine ⟨max N (max N' M), fun n hn ↦ ?_⟩
  have hnN := (le_max_left _ _).trans hn
  obtain ⟨a, b, ha, hb, hxa, hxb, hfa, hfb⟩ :=
    hN' n (((le_max_left _ _).trans (le_max_right _ _)).trans hn)
  have hnM := hM n (((le_max_right _ _).trans (le_max_right _ _)).trans hn)
  have hball {q : 𝔐.N} (hq : qValid q) (hqn : |x.val n - QCode.mk q hq| ≤ δ / 3) :
      |SlowRealQuot.mk x - SlowRealQuot.ofQ (QCode.mk q hq)| < SlowRealQuot.ofQ δ := by
    have h₂ : |(SlowRealQuot.ofQ (x.val n) : SlowRealQuot 𝔐) - SlowRealQuot.ofQ (QCode.mk q hq)| ≤
        SlowRealQuot.ofQ (δ / 3) := by
      rw [← map_sub, abs_le, ← map_neg, SlowRealQuot.ofQ_le_ofQ, SlowRealQuot.ofQ_le_ofQ]
      exact abs_le.1 hqn
    have h₃ : (SlowRealQuot.ofQ (δ / 3) : SlowRealQuot 𝔐) + SlowRealQuot.ofQ (δ / 3)
        < SlowRealQuot.ofQ δ := by
      rw [← map_add, SlowRealQuot.ofQ_lt_ofQ]; linarith
    linarith [abs_sub_le (SlowRealQuot.mk x) (SlowRealQuot.ofQ (x.val n))
      (SlowRealQuot.ofQ (QCode.mk q hq))]
  have hxn := hball (x.valid n) (show |x.val n - x.val n| ≤ _ by
    rw [_root_.sub_self, abs_zero]; exact hδ'.le)
  have h₁ := abs_lt.1 (hN _ _ (x.valid n) ha hxn (hball ha hxa) n n hnN hnN)
  have h₂ := abs_lt.1 (hN _ _ (x.valid n) hb hxn (hball hb hxb) n n hnN hnN)
  rw [SlowRealFun.val_eval, SlowReal.val_zero, _root_.sub_zero, abs_lt]
  constructor <;> linarith [h₁.2, h₂.1]

/-- **The diagonal of the bisections.** Under the assumptions of `exists_bisection_eq`, let
`x_n = c_n 2⁻ⁿ` be the left end after `n` steps of the bisection with the rationals `f(q)_n`. For
every `k` there is an interval `[a, b]` of length `2⁻ᵏ` such that `|a - x_n| ≤ 2⁻ᵏ` and
`f(a)_n < 0 ≤ f(b)_n` for all large `n`. -/
private lemma exists_diagonal (hB : BSigma0 2 𝔐) {f : SlowRealFun 𝔐} (h : f.ContinuousOnUnit)
    (h0 : f.eval 0 h.inDom_zero < 0) (h1 : 0 < f.eval 1 h.inDom_one)
    (hno : ∀ x hx, 0 ≤ x → x ≤ 1 → ¬SlowReal.REq (f.eval x hx) 0) :
    ∃ c ∈ 𝔐.funs, (∀ n, c n ≤ Exp.exp n) ∧ ∀ k, ∃ N j, ∀ n, N ≤ n →
      |QCode.mk (dy j k) (qValid_dy _ _) - QCode.mk (dy (c n) n) (qValid_dy _ _)| ≤
        QCode.twoInvPow k ∧ NegAt f n j k ∧ ¬NegAt f n (j + 1) k := by
  obtain ⟨J, hJ, hJ0, hJ1, hJ2⟩ := exists_bisections f
  have hJS (n k : 𝔐.N) : J ⟪n, k + 1⟫ = 2 * J ⟪n, k⟫ ∨ J ⟪n, k + 1⟫ = 2 * J ⟪n, k⟫ + 1 := by
    by_cases hneg : NegAt f n (2 * J ⟪n, k⟫ + 1) (k + 1)
    · exact .inr (hJ1 n k hneg)
    · exact .inl (hJ2 n k hneg)
  have hJJ (n k i : 𝔐.N) := RCA₀.bisection_nested (J := fun k ↦ J ⟪n, k⟫) RCA₀.fun_mem (hJS n) k i
  have hJe (n k : 𝔐.N) : J ⟪n, k⟫ + 1 ≤ Exp.exp k := by
    simpa [hJ0] using (hJJ n 0 k).2
  refine ⟨fun n ↦ J ⟪n, n⟫, RCA₀.fun_mem, fun n ↦ le_self_add.trans (hJe n n), fun k ↦ ?_⟩
  obtain ⟨N, j, -, hN⟩ := exists_bisection_eq hB h h0 h1 hno hJ hJ0 hJ1 hJ2 hJe k
  refine ⟨max N k, j, fun n hn ↦ ?_⟩
  obtain ⟨rfl, hneg⟩ := hN n ((le_max_left _ _).trans hn)
  refine ⟨?_, hneg⟩
  obtain ⟨i, rfl⟩ := le_iff_exists_add.1 ((le_max_right N k).trans hn)
  have := RCA₀.abs_sub_le_of_nested 0 (w := 1) zero_le_one (k := k)
    (hJJ (k + i) k i).1 (hJJ (k + i) k i).2
  simpa only [mk_dy, _root_.zero_add, _root_.mul_one] using this

/-- **`BΣ⁰₂` implies the intermediate value theorem** for reals without a rate
([FreundPischkeUftring2026], Theorem 3.8). Suppose `f` has no zero, and let `x_n` be the left end
after `n` steps of the bisection with the rationals `f(q)_n`. By `exists_diagonal`, for every
`k` and all large `n` the rational `x_n` is in one interval `[a, b]` of length `2⁻ᵏ`, with
`f(a)_n < 0 ≤ f(b)_n`. So the `x_n` are a Cauchy sequence and represent a real `x`. If `k` is large,
then `a` and `b` are close to `x`, so `f(x)` is close to the rationals `f(a)_n` and `f(b)_n`, which
have different signs. Hence `f(x) = 0`, a contradiction. -/
theorem BSigma0.slowIntermediateValue (hB : BSigma0 2 𝔐) : SlowIntermediateValue 𝔐 := by
  intro f h h0 h1
  by_contra! hno
  have hno (x hx) (h₀ : 0 ≤ x) (h₁ : x ≤ 1) := hno x hx h₀ h₁
  obtain ⟨c, hc, hce, hclose⟩ := exists_diagonal hB h h0 h1 hno
  let x : SlowReal 𝔐 :=
    { seq := fun n ↦ dy (c n) n
      valid := fun _ ↦ qValid_dy _ _
      mem_funs := RCA₀.fun_mem (by unfold dy; rm_definability)
      cauchy := fun ε hε ↦ by
        obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt (half_pos hε)
        obtain ⟨N, j, hN⟩ := hclose k
        refine ⟨N, fun m n hm hn ↦ abs_lt.2 ?_⟩
        have h₁ := abs_le.1 (hN m hm).1
        have h₂ := abs_le.1 (hN n hn).1
        constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2] }
  have hxv (n : 𝔐.N) : x.val n = QCode.mk (dy (c n) n) (qValid_dy _ _) := rfl
  have hmem (n : 𝔐.N) := mk_dy_mem (hce n)
  have hx0 : 0 ≤ x := SlowReal.le_of_eventually 0 fun n _ ↦ by
    rw [SlowReal.val_zero]; exact (hmem n).1
  have hx1 : x ≤ 1 := SlowReal.le_of_eventually 0 fun n _ ↦ by
    rw [SlowReal.val_one]; exact (hmem n).2
  have hx := h x hx0 hx1
  refine hno x hx hx0 hx1 (rEq_zero_of_signs hx fun η hη ↦ ?_)
  obtain ⟨k, hk⟩ := QCode.exists_twoInvPow_lt (half_pos hη)
  obtain ⟨N, j, hN⟩ := hclose k
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨hab, hl, hr⟩ := hN n hn
  have hp := QCode.twoInvPow_pos k
  have hab := abs_le.1 hab
  rw [← hxv] at hab
  have e : QCode.mk (dy (j + 1) k) (qValid_dy _ _) =
      QCode.mk (dy j k) (qValid_dy _ _) + QCode.twoInvPow k := by
    rw [mk_dy, mk_dy, map_add, map_one]; ring
  refine ⟨_, _, qValid_dy j k, qValid_dy (j + 1) k, ?_, ?_, negAt_iff.1 hl,
    _root_.not_lt.1 fun h ↦ hr (negAt_iff.2 h)⟩
  · exact abs_le.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩
  · rw [e]; exact abs_le.2 ⟨by linarith [hab.2], by linarith [hab.1]⟩

/-! ### A function whose jump avoids every point -/

/-- Every rational `t ≥ 0` has an integer part. -/
private lemma exists_floor {t : QCode 𝔐.N} (ht : 0 ≤ t) :
    ∃ z : 𝔐.N, QCode.ofV z ≤ t ∧ t < QCode.ofV z + 1 := by
  have hcode (z : 𝔐.N) : QCode.ofV z ≤ t ↔ qLe (qOfZ (zNat z)) t.rep := by
    rw [← QCode.mk_le_mk (hx := qValid_qOfZ _) (hy := t.valid_rep), QCode.mk_rep,
      QCode.mk_qOfZ_zNat]
  obtain ⟨B, hB⟩ := QCode.exists_ofV_lt t
  obtain ⟨z, hz, hmax⟩ := RCA₀.exists_greatest (φ := fun z ↦ qLe (qOfZ (zNat z)) t.rep) (n := B)
    ⟨0, (hcode 0).1 (by rwa [map_zero])⟩
    fun z hz ↦ QCode.ofV_lt_ofV.1 (((hcode z).2 hz).trans_lt hB)
  refine ⟨z, (hcode z).2 hz, ?_⟩
  rw [← map_one QCode.ofV, ← map_add, ← _root_.not_le, hcode]
  exact fun h ↦ absurd (hmax _ h) (not_le.2 (lt_add_one z))

/-- **A natural number near `b x`**: for a real `x ≥ 0` and a number `b` there are `z` and a
rational `δ > 0` such that `|b q - z| < 1` for all rationals `q` at distance less than `δ` from `x`.
Proof: let `r` be a rational close to `b x`, and `z` the greatest number with `z ≤ r + 1/2`. -/
private lemma exists_near_mul {x : SlowReal 𝔐} (hx : 0 ≤ x) {b : 𝔐.N} (hb : 0 < b) :
    ∃ z : 𝔐.N, ∃ δ > 0, ∀ q, ∀ hq : qValid q,
      |SlowRealQuot.mk x - SlowRealQuot.ofQ (QCode.mk q hq)| < SlowRealQuot.ofQ δ →
      |QCode.ofV b * QCode.mk q hq - QCode.ofV z| < 1 := by
  have hb' : (0 : QCode 𝔐.N) < QCode.ofV b := by
    rw [← map_zero QCode.ofV]; exact QCode.ofV_lt_ofV.2 hb
  obtain ⟨δ, hδ0, hbδ⟩ : ∃ δ > 0, QCode.ofV b * δ = 1 / 4 :=
    ⟨(QCode.ofV b)⁻¹ / 4, by positivity, by
      rw [mul_div_assoc', _root_.mul_inv_cancel₀ hb'.ne']⟩
  obtain ⟨N, hN⟩ := x.exists_abs_mk_sub_ofQ_val_le hδ0
  have hN := hN N le_rfl
  set r := x.val N
  have hr : -δ ≤ r := by
    have h₀ : (0 : SlowRealQuot 𝔐) ≤ SlowRealQuot.mk x := hx
    have := (abs_le.1 hN).2
    rw [← SlowRealQuot.ofQ_le_ofQ (𝔐 := 𝔐), map_neg]
    linarith
  have hbr := mul_le_mul_of_nonneg_left hr hb'.le
  rw [mul_neg, hbδ] at hbr
  obtain ⟨z, hz, hz'⟩ := exists_floor (t := QCode.ofV b * r + 1 / 2) (by linarith)
  refine ⟨z, δ / 4, by positivity, fun q hq hxq ↦ ?_⟩
  have hqr : |QCode.mk q hq - r| ≤ δ + δ / 4 := by
    rw [abs_le, ← SlowRealQuot.ofQ_le_ofQ (𝔐 := 𝔐), ← SlowRealQuot.ofQ_le_ofQ (𝔐 := 𝔐), map_neg,
      map_sub, map_add]
    have h₁ := abs_le.1 hN
    have h₂ := abs_lt.1 hxq
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hqr := abs_le.1 hqr
  have h₁ := mul_le_mul_of_nonneg_left hqr.1 hb'.le
  have h₂ := mul_le_mul_of_nonneg_left hqr.2 hb'.le
  have e : QCode.ofV b * (δ + δ / 4) = 5 / 16 := by
    rw [show QCode.ofV b * (δ + δ / 4) = QCode.ofV b * δ * (5 / 4) by ring, hbδ]; norm_num
  rw [mul_neg, e, _root_.mul_sub] at h₁
  rw [e, _root_.mul_sub] at h₂
  rw [abs_lt]
  constructor <;> linarith

open Classical in
/-- The function `f` with `f(q)_i = -1` if `b q ≤ V i`, and `f(q)_i = 1` otherwise: the `i`-th
approximation jumps from `-1` to `1` at the point `V i / b`. -/
private noncomputable def stepFun {V : 𝔐.N → 𝔐.N} (hV : V ∈ 𝔐.funs) (b : 𝔐.N) : SlowRealFun 𝔐 where
  seq p := if qLe (qMul (qOfZ (zNat b)) (π₁ p)) (qOfZ (zNat (V (π₂ p)))) then qNeg (qOfZ (zNat 1))
    else qOfZ (zNat 1)
  valid q i := by
    split_ifs
    · exact qValid_qNeg (qValid_qOfZ _)
    · exact qValid_qOfZ _
  mem_funs := RCA₀.fun_mem

private lemma val_stepFun_of_le {V : 𝔐.N → 𝔐.N} (hV : V ∈ 𝔐.funs) {b q i : 𝔐.N} (hq : qValid q)
    (h : QCode.ofV b * QCode.mk q hq ≤ QCode.ofV (V i)) : (stepFun hV b).val q i = -1 := by
  rw [← QCode.mk_qOfZ_zNat, ← QCode.mk_qOfZ_zNat, ← QCode.mk_qMul, QCode.mk_le_mk] at h
  simp only [SlowRealFun.val, stepFun, pi₁_pair, pi₂_pair, h, ↓reduceIte]
  rfl

private lemma val_stepFun_of_lt {V : 𝔐.N → 𝔐.N} (hV : V ∈ 𝔐.funs) {b q i : 𝔐.N} (hq : qValid q)
    (h : QCode.ofV (V i) < QCode.ofV b * QCode.mk q hq) : (stepFun hV b).val q i = 1 := by
  rw [← _root_.not_le, ← QCode.mk_qOfZ_zNat, ← QCode.mk_qOfZ_zNat, ← QCode.mk_qMul,
    QCode.mk_le_mk] at h
  simp only [SlowRealFun.val, stepFun, pi₁_pair, pi₂_pair, h, ↓reduceIte]
  rfl

/-- **The function is continuous.** Suppose that for every number `v`, either `V i < v` for all
large `i`, or `V i > v` for all large `i`. Then every real `x ≥ 0` is in the domain of `stepFun`.
Let `z` be a number with `|b q - z| < 1` for all `q` near `x` (`exists_near_mul`). If `V i < z` for
all large `i`, then `V i ≤ z - 1 < b q`, so `f(q)_i = 1`. If `V i > z` for all large `i`, then
`b q < z + 1 ≤ V i`, so `f(q)_i = -1`. -/
private lemma inDom_stepFun {V : 𝔐.N → 𝔐.N} (hV : V ∈ 𝔐.funs) {b : 𝔐.N} (hb : 0 < b)
    (hlim : ∀ v, ∃ i₁, (∀ i, i₁ ≤ i → V i < v) ∨ ∀ i, i₁ ≤ i → v < V i) {x : SlowReal 𝔐}
    (hx : 0 ≤ x) : (stepFun hV b).InDom x := by
  intro ε hε
  obtain ⟨z, δ, hδ, hz⟩ := exists_near_mul hx hb
  obtain ⟨N, hN⟩ := hlim z
  obtain ⟨c, hc⟩ : ∃ c, ∀ q, ∀ hq : qValid q,
      |SlowRealQuot.mk x - SlowRealQuot.ofQ (QCode.mk q hq)| < SlowRealQuot.ofQ δ →
      ∀ i, N ≤ i → (stepFun hV b).val q i = c := by
    rcases hN with hN | hN
    · refine ⟨1, fun q hq hxq i hi ↦ val_stepFun_of_lt hV hq ?_⟩
      have h₁ := (abs_lt.1 (hz q hq hxq)).1
      have h₂ := QCode.ofV_le_ofV.2 (succ_le_iff_lt.2 (hN i hi))
      rw [map_add, map_one] at h₂
      linarith
    · refine ⟨-1, fun q hq hxq i hi ↦ val_stepFun_of_le hV hq ?_⟩
      have h₁ := (abs_lt.1 (hz q hq hxq)).2
      have h₂ := QCode.ofV_le_ofV.2 (succ_le_iff_lt.2 (hN i hi))
      rw [map_add, map_one] at h₂
      linarith
  refine ⟨δ, hδ, N, fun q r hq hr hxq hxr i j hi hj ↦ ?_⟩
  rwa [hc q hq hxq i hi, hc r hr hxr j hj, _root_.sub_self, abs_zero]

/-- **The intermediate value theorem implies `BΣ⁰₂`** ([FreundPischkeUftring2026], Theorem 3.8). If
`BΣ⁰₂` fails, let `V` and `b` be as in
[`RCA₀.exists_bounded_of_not_bSigma0_two`](##ReverseMath.RCA₀.exists_bounded_of_not_bSigma0_two),
and `f` the function `stepFun` for them. It is continuous by `inDom_stepFun`, with `f(0) = -1` and
`f(1) = 1`. Every rational of a value `f(x)` is `1` or `-1`, so `f(x)` is not `0`. -/
theorem SlowIntermediateValue.bSigma0_two (h : SlowIntermediateValue 𝔐) : BSigma0 2 𝔐 := by
  by_contra hB
  obtain ⟨V, hV, b, hVb, hlim⟩ := RCA₀.exists_bounded_of_not_bSigma0_two hB
  have hb : 0 < b := pos_of_gt (hVb 0)
  have hcont : (stepFun hV b).ContinuousOnUnit := fun x hx _ ↦ inDom_stepFun hV hb hlim hx
  have h0 : (stepFun hV b).eval 0 hcont.inDom_zero < 0 := by
    refine SlowReal.lt_iff_exists.2 ⟨1 / 2, by positivity, 0, fun n _ ↦ ?_⟩
    have e : QCode.mk _ ((0 : SlowReal 𝔐).valid n) = 0 := SlowReal.val_zero n
    rw [SlowRealFun.val_eval, val_stepFun_of_le hV ((0 : SlowReal 𝔐).valid n) (by
      rw [e, MulZeroClass.mul_zero, ← map_zero QCode.ofV]; exact QCode.ofV_le_ofV.2 zero_le),
      SlowReal.val_zero]
    norm_num
  have h1 : 0 < (stepFun hV b).eval 1 hcont.inDom_one := by
    refine SlowReal.lt_iff_exists.2 ⟨1 / 2, by positivity, 0, fun n _ ↦ ?_⟩
    have e : QCode.mk _ ((1 : SlowReal 𝔐).valid n) = 1 := SlowReal.val_one n
    rw [SlowRealFun.val_eval, val_stepFun_of_lt hV ((1 : SlowReal 𝔐).valid n) (by
      rw [e, _root_.mul_one]; exact QCode.ofV_lt_ofV.2 (hVb n)), SlowReal.val_zero]
    norm_num
  obtain ⟨x, hx, -, -, hzero⟩ := h (stepFun hV b) hcont h0 h1
  obtain ⟨N, hN⟩ := SlowReal.rEq_iff_near.1 hzero 1 one_pos
  have hN := hN N le_rfl
  rw [SlowRealFun.val_eval, SlowReal.val_zero, _root_.sub_zero] at hN
  rcases le_or_gt (QCode.ofV b * QCode.mk _ (x.valid N)) (QCode.ofV (V N)) with hle | hlt
  · rw [val_stepFun_of_le hV (x.valid N) hle, abs_neg, abs_one] at hN
    exact hN.ne rfl
  · rw [val_stepFun_of_lt hV (x.valid N) hlt, abs_one] at hN
    exact hN.ne rfl

/-- **The intermediate value theorem for reals without a rate is equivalent to `BΣ⁰₂`**, over `RCA₀`
([FreundPischkeUftring2026], Theorem 3.8). -/
theorem RCA₀.slowIntermediateValue_iff_bSigma0_two : SlowIntermediateValue 𝔐 ↔ BSigma0 2 𝔐 :=
  ⟨SlowIntermediateValue.bSigma0_two, BSigma0.slowIntermediateValue⟩

end ReverseMath
