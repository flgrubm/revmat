module

public import ReverseMath.Numbers.RealSeq
public import ReverseMath.Principles.ACA
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Convergence theorems of real analysis

The monotone convergence theorem and sequential completeness of the reals are each equivalent to
arithmetical comprehension over [`RCA₀`](##ReverseMath.RCA₀) ([Simpson2009], §III.2). Sequences of
reals are the objects of [`Numbers.RealSeq`](##ReverseMath.Numbers.RealSeq).

## Main definitions

* `MCT 𝔐`: every bounded increasing sequence of reals of the model converges.
* `CauchyComplete 𝔐`: every Cauchy sequence of reals of the model converges.

## Main results

* `RCA₀.mct_of_aca`, `RCA₀.cauchyComplete_of_aca`: [`ACA`](##ReverseMath.ACA) proves both.
* `RCA₀.rangeInj_of_mct`, `RCA₀.rangeInj_of_cauchyComplete`: each proves
  [`RangeInj`](##ReverseMath.RangeInj).
* `RCA₀.mct_iff_aca`, `RCA₀.cauchyComplete_iff_aca`: over `RCA₀`, `MCT ↔ ACA` and
  `CauchyComplete ↔ ACA`.
* `aca₀_iff_mct`, `aca₀_iff_cauchyComplete`: `ACA₀` is `RCA₀` plus either principle.
* `RCA₀.exists_rec₂`: primitive recursion on the second coordinate of a pair, with a parameter.
* `RCA₀.range_mem_of_converges`: if the partial sums `∑_{i < n} 2^(-f i)` of a function `f`
  converge, the range of `f` exists.

## Implementation notes

* `CauchyComplete` from `ACA`: the least moduli of Cauchy convergence form a function, which
  speeds `x` up to a fast Cauchy sequence; its limit is `RealSeq.fastLim`.
* `MCT` from `ACA`: the levels `a + j · 2⁻ᵏ` that the sequence reaches form a set; the first level
  `jₖ` it misses gives the rationals `a + jₖ · 2⁻ᵏ`, which form the limit.
* Reversals follow [Simpson2009], §III.2: for an injection `f` the partial sums
  `c_n = ∑_{i < n} 2^(-f i)` are increasing, bounded by `2` and Cauchy. With limit `L`, a value
  `j` is in the range iff it is `f i` for some `i < n`, for the (any) `n` with `L < c_n + 2⁻ʲ`.
  This is `Σ⁰₁` and `Π⁰₁` at once.
* The bound `c_n ≤ 2` uses injectivity: the sums over `{i < n | B ≤ f i}` are at most `2 · 2⁻ᴮ`,
  by downward induction on `B`. The same sums show that the tails of the series become small.
  The partial sums are a function of the model by `RCA₀.exists_rec₂`.

## See also

* [`Principles.ACA`](##ReverseMath.Principles.ACA): `RangeInj` and `ACA ↔ RangeInj`.

## References

* [Simpson2009], §III.2
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

section Principles

variable (𝔐 : Model.{u}) [RCA₀ 𝔐]

/-- The monotone convergence theorem: every bounded increasing sequence of reals of the model
converges ([Simpson2009], §III.2). -/
def MCT : Prop := ∀ x : RealSeq 𝔐, x.Bounded → x.Increasing → ∃ L, x.Converges L

/-- Sequential completeness: every Cauchy sequence of reals of the model converges
([Simpson2009], §III.2). -/
def CauchyComplete : Prop := ∀ x : RealSeq 𝔐, x.Cauchy → ∃ L, x.Converges L

end Principles

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Arithmetical comprehension proves sequential completeness -/

/-- `N` is a modulus of Cauchy convergence of `x` for `2⁻ᵏ`: `|x_n - x_n'| ≤ 2⁻ᵏ` for
`n, n' ≥ N`. -/
private def CauchyMod (x : RealSeq 𝔐) (k N : 𝔐.N) : Prop :=
  ∀ n n', N ≤ n → N ≤ n' → (x.row n).DistLe (x.row n') (QCode.twoInvPow k)

/-- `CauchyMod` at the level of codes, which makes it arithmetical in `x`. -/
private lemma cauchyMod_iff_code (x : RealSeq 𝔐) (k N : 𝔐.N) : CauchyMod x k N ↔
    ∀ n n', N ≤ n → N ≤ n' → ∀ m, qLe (qAbs (qSub (x.seq ⟪n, m⟫) (x.seq ⟪n', m⟫)))
      (qAdd (qInvPow2 k) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    ModelReal.distLe_iff_code (qValid_qInvPow2 k)

/-- **Least moduli**: with `ACA`, a Cauchy sequence has moduli `g k` of convergence for `2⁻ᵏ` that
form an increasing function `g` of the model. The set of pairs `⟪k, N⟫` with `CauchyMod x k N`
exists by arithmetical comprehension, and `g k` is the least `N` in it. -/
private lemma exists_leastModulus (hA : ACA 𝔐) {x : RealSeq 𝔐} (hx : x.Cauchy) :
    ∃ g ∈ 𝔐.funs, (∀ k, CauchyMod x k (g k)) ∧ ∀ k i, g k ≤ g (k + i) := by
  have := x.mem_funs
  obtain ⟨Z, hZ, hZmem⟩ : ∃ Z ∈ 𝔐.sets, ∀ k N, ⟪k, N⟫ ∈ Z ↔ CauchyMod x k N := by
    refine ⟨{p | CauchyMod x (π₁ p) (π₂ p)}, hA _ ?_, fun k N ↦ by simp⟩
    simp only [cauchyMod_iff_code]
    rm_definability
  have hleast (k : 𝔐.N) : ∃ N, ⟪k, N⟫ ∈ Z ∧ ∀ N' < N, ⟪k, N'⟫ ∉ Z := by
    obtain ⟨N, hN⟩ := hx k
    exact RCA₀.least_number (P := fun N ↦ ⟪k, N⟫ ∈ Z) ((hZmem k N).2 hN)
  choose g hg hgmin using hleast
  have hgMod (k : 𝔐.N) : CauchyMod x k (g k) := (hZmem k (g k)).1 (hg k)
  refine ⟨g, RCA₀.fun_mem (hf := RCA₀.definableFn_of_least
    (P := fun k N ↦ ⟪k, N⟫ ∈ Z) hg hgmin), hgMod, fun k i ↦ ?_⟩
  by_contra h
  push Not at h
  refine hgmin k _ h ((hZmem _ _).2 fun n n' hn hn' ↦ ?_)
  exact ((hgMod (k + i)) n n' hn hn').mono (QCode.twoInvPow_antitone (by simp))

/-- `ACA` proves that Cauchy sequences converge: the moduli `g k` of `exists_leastModulus` speed
`x` up to the fast Cauchy sequence `n ↦ x_(g n)`, whose limit `fastLim` ([Simpson2009], §II.4) is
the limit of `x`. -/
theorem cauchyComplete_of_aca (hA : ACA 𝔐) : CauchyComplete 𝔐 := by
  intro x hx
  obtain ⟨g, hgfn, hgMod, hgmono⟩ := exists_leastModulus hA hx
  set y := x.comp g hgfn with hy
  have hyrow (n : 𝔐.N) (L : ModelReal 𝔐) (ε : QCode 𝔐.N) :
      (y.row n).DistLe L ε ↔ (x.row (g n)).DistLe L ε := by
    unfold ModelReal.DistLe
    simp only [RealSeq.row_val, hy, RealSeq.val_comp]
  have hyfast : y.FastCauchy := fun k i m ↦ by
    have := hgMod k (g k) (g (k + i)) le_rfl (hgmono k i) m
    simpa only [RealSeq.row_val, hy, RealSeq.val_comp] using this
  refine ⟨RealSeq.fastLim y hyfast, fun k ↦ ⟨g (k + 1), fun n hn ↦ ?_⟩⟩
  have h1 := hgMod (k + 1) n (g (k + 1)) hn le_rfl
  have h2 := (hyrow (k + 1) _ _).1 (RealSeq.distLe_fastLim hyfast (k + 1))
  refine (h1.trans h2).mono (le_of_eq ?_)
  rw [QCode.twoInvPow_succ]
  ring

/-! ### Arithmetical comprehension proves the monotone convergence theorem

For a bounded increasing sequence `x`, let `a = q₀ - 1` be a rational below `x₀`. The levels
`a + j · 2⁻ᵏ` that some `x_n` reaches form a set `Z` by arithmetical comprehension. For each `k`
the first level `jₖ` outside `Z` exists since `x` is bounded; the rationals `a + jₖ · 2⁻ᵏ` bound the
sequence from above and lie within `2⁻ᵏ` of some `x_n`, so they form a real, the limit. -/

/-- The level `a + j · 2⁻ᵏ` above the anchor `a = q₀ - 1` of a sequence of reals. -/
private noncomputable def level (x : RealSeq 𝔐) (j k : 𝔐.N) : QCode 𝔐.N :=
  x.val 0 0 - 1 + QCode.ofV j * QCode.twoInvPow k

/-- The level `a + j · 2⁻ᵏ` is attained: `ofQ (a + j · 2⁻ᵏ) ≤ x_n` for some `n`. -/
private def Attained (x : RealSeq 𝔐) (j k : 𝔐.N) : Prop :=
  ∃ n, ModelReal.ofQ (level x j k) ≤ x.row n

/-- The class of the code of `a + j · 2⁻ᵏ`. -/
private lemma mk_level (x : RealSeq 𝔐) (j k : 𝔐.N) :
    QCode.mk (qAdd (qSub (x.seq ⟪0, 0⟫) (qOfZ (zNat 1))) (qMul (qOfZ (zNat j)) (qInvPow2 k)))
      (qValid_qAdd (qValid_qSub (x.valid 0 0) (qValid_qOfZ _))
        (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k))) = level x j k := by
  rw [QCode.mk_qAdd (qValid_qSub (x.valid 0 0) (qValid_qOfZ _))
      (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)),
    QCode.mk_qSub (x.valid 0 0) (qValid_qOfZ _), QCode.mk_qMul (qValid_qOfZ _) (qValid_qInvPow2 k),
    QCode.mk_qOfZ_zNat (1 : 𝔐.N), QCode.mk_qOfZ_zNat j, map_one]
  rfl

/-- `Attained` at the level of codes, which makes it arithmetical in `x`. -/
private lemma attained_iff_code (x : RealSeq 𝔐) (j k : 𝔐.N) : Attained x j k ↔ ∃ n, ∀ m, qLe
    (qAdd (qSub (x.seq ⟪0, 0⟫) (qOfZ (zNat 1))) (qMul (qOfZ (zNat j)) (qInvPow2 k)))
    (qAdd (x.seq ⟪n, m⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) :=
  exists_congr fun _ ↦ by rw [← mk_level x j k]; exact ModelReal.ofQ_mk_le_iff_code _

/-- With `ACA`, the attained levels form a set. -/
private lemma exists_attainedSet (hA : ACA 𝔐) (x : RealSeq 𝔐) :
    ∃ Z ∈ 𝔐.sets, ∀ j k, ⟪j, k⟫ ∈ Z ↔ Attained x j k := by
  have := x.mem_funs
  refine ⟨{p | Attained x (π₁ p) (π₂ p)}, hA _ ?_, fun j k ↦ by simp⟩
  simp only [attained_iff_code]
  rm_definability

/-- The level `a` (`j = 0`) is attained by `x₀`, since `a = q₀ - 1 < x₀`. -/
private lemma attained_zero (x : RealSeq 𝔐) (k : 𝔐.N) : Attained x 0 k := by
  refine ⟨0, ?_⟩
  rw [ModelReal.ofQ_le_iff]
  intro m
  have h := x.abs_sub_le 0 (k := 0) (m := m) zero_le
  rw [QCode.twoInvPow_zero] at h
  have := QCode.twoInvPow_pos m
  have h1 := (abs_le.1 h).2
  simp only [level, map_zero, zero_mul, add_zero, RealSeq.row_val]
  linarith

/-- Some level is not attained, since `x` is bounded: a level `j` with `j · 2⁻ᵏ` above the bound
`b - a`. -/
private lemma exists_not_attained {x : RealSeq 𝔐} (hb : x.Bounded) (k : 𝔐.N) :
    ∃ j, ¬Attained x j k := by
  obtain ⟨b, hb⟩ := hb
  obtain ⟨j, hj⟩ := QCode.exists_ofV_lt ((QCode.ofV b - (x.val 0 0 - 1)) * QCode.ofV (Exp.exp k))
  refine ⟨j, fun ⟨n, hn⟩ ↦ ?_⟩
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
  have h3 : (QCode.ofV b - (x.val 0 0 - 1)) * QCode.ofV (Exp.exp k) * QCode.twoInvPow k =
      QCode.ofV b - (x.val 0 0 - 1) := by rw [mul_assoc, ht, mul_one]
  simp only [level] at hle
  linarith

/-- **First unattained levels**: the numbers `jₖ` such that `⟪jₖ, k⟫` is the first pair outside
`Z` form a function of the model. At the levels `a + jₖ · 2⁻ᵏ` every `x_n` is below, and `x` comes
within `2⁻ᵏ` of the level from below. -/
private lemma exists_levels (hA : ACA 𝔐) {x : RealSeq 𝔐} (hb : x.Bounded) :
    ∃ js ∈ 𝔐.funs, (∀ k n, x.row n < ModelReal.ofQ (level x (js k) k)) ∧
      ∀ k, ∃ n, ModelReal.ofQ (level x (js k) k - QCode.twoInvPow k) ≤ x.row n := by
  obtain ⟨Z, hZ, hZmem⟩ := exists_attainedSet hA x
  have hleast (k : 𝔐.N) : ∃ j, ⟪j, k⟫ ∉ Z ∧ ∀ j' < j, ¬⟪j', k⟫ ∉ Z := by
    obtain ⟨j, hj⟩ := exists_not_attained hb k
    exact RCA₀.least_number (P := fun j ↦ ⟪j, k⟫ ∉ Z) (fun h ↦ hj ((hZmem _ _).1 h))
  choose js hjs hjsmin using hleast
  have hjsfn : js ∈ 𝔐.funs := RCA₀.fun_mem (hf := RCA₀.definableFn_of_least
    (P := fun k j ↦ ⟪j, k⟫ ∉ Z) hjs hjsmin)
  refine ⟨js, hjsfn, fun k n ↦ ?_, fun k ↦ ?_⟩
  · -- a level that `x_n` reaches would be in `Z`
    by_contra hc
    exact hjs k ((hZmem _ _).2 ⟨n, hc⟩)
  · -- `jₖ = j + 1` for an attained level `j`, and `a + (j + 1) · 2⁻ᵏ - 2⁻ᵏ = a + j · 2⁻ᵏ`
    have h0 : js k ≠ 0 := fun h ↦ hjs k (by rw [h]; exact (hZmem _ _).2 (attained_zero x k))
    obtain ⟨j, hj⟩ := eq_succ_of_pos (pos_iff_ne_zero.2 h0)
    obtain ⟨n, hn⟩ : Attained x j k :=
      (hZmem _ _).1 (not_not.1 (hjsmin k j (by rw [hj]; exact lt_add_one j)))
    refine ⟨n, ?_⟩
    rwa [hj, level, map_add, map_one, show x.val 0 0 - 1 + (QCode.ofV j + 1) * QCode.twoInvPow k -
      QCode.twoInvPow k = level x j k by unfold level; ring]

/-- **The levels form a real**: if the levels `a + jₖ · 2⁻ᵏ` of a function `js` of the model bound
the sequence from above and come within `2⁻ᵏ` of some `x_n`, they are the rationals of a real:
`|q_k - q_(k+i)| ≤ 2⁻ᵏ` since `q_k - 2⁻ᵏ ≤ x_n < q_(k+i)` and vice versa. -/
private lemma exists_levelReal {x : RealSeq 𝔐} {js : 𝔐.N → 𝔐.N} (hjs : js ∈ 𝔐.funs)
    (hup : ∀ k n, x.row n < ModelReal.ofQ (level x (js k) k))
    (hlow : ∀ k, ∃ n, ModelReal.ofQ (level x (js k) k - QCode.twoInvPow k) ≤ x.row n) :
    ∃ L : ModelReal 𝔐, ∀ k, L.val k = level x (js k) k := by
  have hcau (k i : 𝔐.N) : |level x (js k) k - level x (js (k + i)) (k + i)| ≤
      QCode.twoInvPow k := by
    obtain ⟨n₁, h₁⟩ := hlow k
    obtain ⟨n₂, h₂⟩ := hlow (k + i)
    have a1 := ModelReal.lt_of_le_of_lt h₁ (hup (k + i) n₁)
    have a2 := ModelReal.lt_of_le_of_lt h₂ (hup k n₂)
    rw [ModelReal.ofQ_lt_ofQ] at a1 a2
    have := QCode.twoInvPow_antitone (show k ≤ k + i by simp)
    rw [abs_le]
    constructor <;> linarith
  refine ⟨⟨fun k ↦ qAdd (qSub (x.seq ⟪0, 0⟫) (qOfZ (zNat 1)))
      (qMul (qOfZ (zNat (js k))) (qInvPow2 k)),
    fun k ↦ qValid_qAdd (qValid_qSub (x.valid 0 0) (qValid_qOfZ _))
      (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 k)),
    by
      have := hjs
      exact RCA₀.fun_mem,
    fun k i ↦ ?_⟩, fun k ↦ mk_level x (js k) k⟩
  rw [mk_level x (js k) k, mk_level x (js (k + i)) (k + i)]
  exact hcau k i

/-- `ACA` proves the monotone convergence theorem: the real `L` of the levels `a + jₖ · 2⁻ᵏ` is
the limit. For `n ≥ N`, where `x_N` is within `2⁻⁽ᵏ⁺¹⁾` of the level `q_(k+1)`, `x_n` lies in
`[q_(k+1) - 2⁻⁽ᵏ⁺¹⁾, q_(k+1)]` since `x` is increasing, so `|x_n - L| ≤ 2 · 2⁻⁽ᵏ⁺¹⁾ = 2⁻ᵏ`. -/
theorem mct_of_aca (hA : ACA 𝔐) : MCT 𝔐 := by
  intro x hb hinc
  obtain ⟨js, hjs, hup, hlow⟩ := exists_levels hA hb
  obtain ⟨L, hL⟩ := exists_levelReal hjs hup hlow
  refine ⟨L, fun k ↦ ?_⟩
  obtain ⟨N, hN⟩ := hlow (k + 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨i, rfl⟩ := le_iff_exists_add.1 hn
  have hlow' := ModelReal.le_trans hN (ModelReal.le_iff_leAdd.2 (hinc.mono N i))
  have hup' := ModelReal.le_of_lt (hup (k + 1) (N + i))
  have ht := QCode.twoInvPow_pos (k + 1)
  have hd : (x.row (N + i)).DistLe (ModelReal.ofQ (level x (js (k + 1)) (k + 1)))
      (QCode.twoInvPow (k + 1)) :=
    ModelReal.distLe_ofQ_iff.2 ⟨hlow',
      ModelReal.le_trans hup' (ModelReal.ofQ_le_ofQ.2 (by linarith))⟩
  have hL' : (ModelReal.ofQ (level x (js (k + 1)) (k + 1))).DistLe L (QCode.twoInvPow (k + 1)) := by
    have := (ModelReal.distLe_ofQ_val L (k + 1)).symm
    rwa [hL] at this
  refine (hd.trans hL').mono (le_of_eq ?_)
  rw [QCode.twoInvPow_succ]
  ring

/-! ### Partial sums with a parameter -/

/-- Subtraction of definable functions (truncated at `0`) is definable. -/
private lemma definableFn_sub {k : ℕ} {f g : (Fin k → 𝔐.N) → 𝔐.N} (hf : Model.DefinableFn f)
    (hg : Model.DefinableFn g) : Model.DefinableFn fun v ↦ f v - g v :=
  Model.DefinableFn.comp₂ (g := fun a b ↦ a - b) (Model.DefinableFn.of_firstOrder inferInstance)
    hf hg

attribute [local rm_definability] definableFn_sub

/-- **Recursion on the second coordinate with a parameter**: the function `S ⟪n, k⟫` with
`S ⟪n, 0⟫ = a n` and `S ⟪n, k + 1⟫ = g n k (S ⟪n, k⟫)` for `g` with a definable graph. It is
obtained from primitive recursion on the pair `⟪n, k⟫` with the sequence of earlier values as the
state. -/
theorem exists_rec₂ (a : 𝔐.N → 𝔐.N) {g : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N}
    (ha : Model.DefinableFn (k := 1) fun v ↦ a (v 0) := by rm_definability)
    (hg : Model.DefinableFn (k := 3) fun v ↦ g (v 0) (v 1) (v 2) := by rm_definability) :
    ∃ S ∈ 𝔐.funs, (∀ n, S ⟪n, 0⟫ = a n) ∧ ∀ n k, S ⟪n, k + 1⟫ = g n k (S ⟪n, k⟫) := by
  classical
  -- the table of the values below `p`
  obtain ⟨t, ht, ht0, htS⟩ := RCA₀.primrec (∅ : 𝔐.N)
    (g := fun p s ↦ s ⁀' (if π₂ p = 0 then a (π₁ p)
      else g (π₁ p) (π₂ p - 1) (znth s ⟪π₁ p, π₂ p - 1⟫)))
  have htE (n : 𝔐.N) : Seq (t n) ∧ lh (t n) = n := by
    refine RCA₀.induction (P := fun n ↦ Seq (t n) ∧ lh (t n) = n) ?_ (fun n ⟨h₁, h₂⟩ ↦ ?_) n
    · rw [ht0]
      exact ⟨seq_empty, lh_empty⟩
    · rw [htS]
      exact ⟨h₁.seqCons _, by rw [h₁.lh_seqCons, h₂]⟩
  have htstable (n : 𝔐.N) : ∀ i < n, znth (t n) i = znth (t (i + 1)) i := by
    refine RCA₀.induction (P := fun n ↦ ∀ i < n, znth (t n) i = znth (t (i + 1)) i)
      (fun i hi ↦ absurd hi (not_neg i)) (fun n ih i hi ↦ ?_) n
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
    · rw [← ih i hi, htS, (htE n).1.znth_seqCons_of_lt (by rwa [(htE n).2])]
    · rfl
  have hval (p : 𝔐.N) : znth (t (p + 1)) p = if π₂ p = 0 then a (π₁ p)
      else g (π₁ p) (π₂ p - 1) (znth (t p) ⟪π₁ p, π₂ p - 1⟫) := by
    have h := (htE p).1.znth_seqCons_lh
      (x := if π₂ p = 0 then a (π₁ p) else g (π₁ p) (π₂ p - 1) (znth (t p) ⟪π₁ p, π₂ p - 1⟫))
    rw [(htE p).2] at h
    rw [htS]
    exact h
  refine ⟨fun p ↦ znth (t (p + 1)) p, RCA₀.fun_mem, fun n ↦ ?_, fun n k ↦ ?_⟩
  · change znth (t (⟪n, 0⟫ + 1)) ⟪n, 0⟫ = a n
    simp only [hval, pi₁_pair, pi₂_pair, ite_true]
  · have hk : ¬(k + 1 = 0) := by simp
    change znth (t (⟪n, k + 1⟫ + 1)) ⟪n, k + 1⟫ = g n k (znth (t (⟪n, k⟫ + 1)) ⟪n, k⟫)
    rw [hval ⟪n, k + 1⟫, pi₁_pair, pi₂_pair]
    simp only [hk, ↓reduceIte, add_sub_self]
    rw [htstable ⟪n, k + 1⟫ ⟪n, k⟫ (pair_lt_pair_right n (lt_add_one k))]

/-! ### The range of a function from a limit of partial sums

Let `c n = ∑_{i < n} 2^(-f i)` and `c n → L`. A number `j` is in the range of `f` iff it is among
`f 0, …, f (n - 1)` for the (any) `n` with `L < c n + 2⁻ʲ`, since a later value `j` would add `2⁻ʲ`
to the sum. "Some `n`" gives a `Σ⁰₁` and "every `n`" a `Π⁰₁` definition of the range. -/

/-- `L < c n + 2⁻ʲ`. -/
private def Below (c : 𝔐.N → QCode 𝔐.N) (L : ModelReal 𝔐) (n j : 𝔐.N) : Prop :=
  ∃ m, L.val m + 2 * QCode.twoInvPow m < c n + QCode.twoInvPow j

/-- The partial sums increase, by induction on `i`. -/
private lemma mono_of_step {f cf : 𝔐.N → 𝔐.N} (hcf : cf ∈ 𝔐.funs) (hv : ∀ n, qValid (cf n))
    (hstep : ∀ n, QCode.mk (cf (n + 1)) (hv _) = QCode.mk (cf n) (hv n) + QCode.twoInvPow (f n))
    (n i : 𝔐.N) : QCode.mk (cf n) (hv n) ≤ QCode.mk (cf (n + i)) (hv (n + i)) := by
  set c : 𝔐.N → QCode 𝔐.N := fun n ↦ QCode.mk (cf n) (hv n) with hc
  have h0 : qLe (cf n) (cf (n + 0)) := by
    rw [_root_.add_zero]
    exact (QCode.mk_le_mk (hx := hv n) (hy := hv n)).1 le_rfl
  have hs (i : 𝔐.N) (hi : qLe (cf n) (cf (n + i))) : qLe (cf n) (cf (n + (i + 1))) := by
    have h1 : c n ≤ c (n + i) := (QCode.mk_le_mk (hx := hv n) (hy := hv (n + i))).2 hi
    have h2 : c (n + i + 1) = c (n + i) + QCode.twoInvPow (f (n + i)) := hstep (n + i)
    have h3 := QCode.twoInvPow_pos (f (n + i))
    rw [← _root_.add_assoc]
    exact (QCode.mk_le_mk (hx := hv n) (hy := hv (n + i + 1))).1 (show c n ≤ c (n + i + 1) by
      linarith)
  exact (QCode.mk_le_mk (hx := hv n) (hy := hv (n + i))).2
    (RCA₀.induction (P := fun i ↦ qLe (cf n) (cf (n + i))) h0 hs i)

/-- Some `n` has `L < c n + 2⁻ʲ`: take `n` with `|c n - L| ≤ 2⁻⁽ʲ⁺²⁾`. -/
private lemma exists_below {c : 𝔐.N → QCode 𝔐.N} {L : ModelReal 𝔐}
    (hLc : ∀ k, ∃ N, ∀ n, N ≤ n → ∀ m,
      |c n - L.val m| ≤ QCode.twoInvPow k + 2 * QCode.twoInvPow m) (j : 𝔐.N) :
    ∃ n, Below c L n j := by
  obtain ⟨N, hN⟩ := hLc (j + 1 + 1)
  refine ⟨N, j + 1 + 1 + 1 + 1, ?_⟩
  have h := (abs_le.1 (hN N le_rfl (j + 1 + 1 + 1 + 1))).1
  have e1 : QCode.twoInvPow (j + 1 + 1) = QCode.twoInvPow j / 4 := by
    simp only [QCode.twoInvPow_succ]; ring
  have e2 : QCode.twoInvPow (j + 1 + 1 + 1 + 1) = QCode.twoInvPow j / 16 := by
    simp only [QCode.twoInvPow_succ]; ring
  have := QCode.twoInvPow_pos j
  rw [e1, e2] at h
  rw [e2]
  linarith

/-- A value `j = f i` with `i ≥ n` contradicts `L < c n + 2⁻ʲ`: the sums from `n` on would reach
`c n + 2⁻ʲ`, which is at most `L`. -/
private lemma lt_of_below {f : 𝔐.N → 𝔐.N} {c : 𝔐.N → QCode 𝔐.N} {L : ModelReal 𝔐}
    (hmono : ∀ n i, c n ≤ c (n + i))
    (hstep : ∀ n, c (n + 1) = c n + QCode.twoInvPow (f n))
    (hLc : ∀ k, ∃ N, ∀ n, N ≤ n → ∀ m,
      |c n - L.val m| ≤ QCode.twoInvPow k + 2 * QCode.twoInvPow m)
    {n j : 𝔐.N} (hn : Below c L n j) {i : 𝔐.N} (hi : f i = j) : i < n := by
  by_contra hni
  push Not at hni
  obtain ⟨m, hm⟩ := hn
  obtain ⟨i', rfl⟩ := le_iff_exists_add.1 hni
  have h1 := hmono n i'
  have h2 : c (n + i' + 1) = c (n + i') + QCode.twoInvPow j := by
    rw [← hi]; exact hstep _
  have h4 : c (n + i' + 1) ≤ L.val m + 2 * QCode.twoInvPow m := by
    refine QCode.le_of_forall_mul_twoInvPow (c := 1) zero_le_one 0 fun k _ ↦ ?_
    obtain ⟨N, hN⟩ := hLc k
    have h5 := hmono (n + i' + 1) N
    have h6 := (abs_le.1 (hN (n + i' + 1 + N) (by simp) m)).2
    linarith
  linarith

/-- `Below` at the level of codes, which makes it arithmetical. -/
private lemma below_iff_code {cf : 𝔐.N → 𝔐.N} (hv : ∀ n, qValid (cf n)) (L : ModelReal 𝔐)
    (n j : 𝔐.N) : Below (fun n ↦ QCode.mk (cf n) (hv n)) L n j ↔ ∃ m, qLt
      (qAdd (L.seq m) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (qAdd (cf n) (qInvPow2 j)) := by
  refine exists_congr fun m ↦ ?_
  have h2 := qValid_qAdd (L.valid m) (qValid_qMul (qValid_qOfZ (zNat (2 : 𝔐.N)))
    (qValid_qInvPow2 m))
  rw [← QCode.mk_lt_mk (hx := h2) (hy := qValid_qAdd (hv n) (qValid_qInvPow2 j)),
    QCode.mk_add_two_mul_twoInvPow (L.valid m), QCode.mk_qAdd (hv n) (qValid_qInvPow2 j)]
  rfl

/-- **The reversal step**: let `cf` be a function of the model with valid rational codes
`c n` and `c (n + 1) = c n + 2⁻ᶠ⁽ⁿ⁾`, so that `c n` is the partial sum `∑_{i < n} 2^(-f i)`. If
`c n → L`, the range of `f` is a set of the model: `j` is in the range iff `j = f i` for some
`i < n`, for some `n` with `L < c n + 2⁻ʲ` (`Σ⁰₁`) iff for every such `n` (`Π⁰₁`). -/
theorem range_mem_of_converges {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) {cf : 𝔐.N → 𝔐.N}
    (hcf : cf ∈ 𝔐.funs) (hv : ∀ n, qValid (cf n))
    (hstep : ∀ n, QCode.mk (cf (n + 1)) (hv _) = QCode.mk (cf n) (hv n) + QCode.twoInvPow (f n))
    (L : ModelReal 𝔐) (hL : (RealSeq.ofRat cf hcf hv).Converges L) :
    {j | ∃ i, f i = j} ∈ 𝔐.sets := by
  have := L.mem_funs
  set c : 𝔐.N → QCode 𝔐.N := fun n ↦ QCode.mk (cf n) (hv n) with hc
  have hmono := mono_of_step hcf hv hstep
  have hLc (k : 𝔐.N) : ∃ N, ∀ n, N ≤ n → ∀ m,
      |c n - L.val m| ≤ QCode.twoInvPow k + 2 * QCode.twoInvPow m := by
    obtain ⟨N, hN⟩ := hL k
    refine ⟨N, fun n hn m ↦ ?_⟩
    have h := hN n hn m
    rwa [RealSeq.row_val, RealSeq.val_ofRat] at h
  have hE := exists_below hLc
  have hS {n j : 𝔐.N} (hn : Below c L n j) {i : 𝔐.N} (hi : f i = j) : i < n :=
    lt_of_below hmono hstep hLc hn hi
  have hσ : 𝔐.DefinablePred (𝚺⁰ 1) fun j ↦ ∃ n, (∃ m, qLt
      (qAdd (L.seq m) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (qAdd (cf n) (qInvPow2 j))) ∧
      ∃ i < n, f i = j := by
    rm_definability
  have hπ : 𝔐.DefinablePred (𝚷⁰ 1) fun j ↦ ∀ n, (∀ m, ¬qLt
      (qAdd (L.seq m) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (qAdd (cf n) (qInvPow2 j))) ∨
      ∃ i < n, f i = j := by
    rm_definability
  refine RCA₀.setOf_mem (P := fun j ↦ ∃ i, f i = j) (hσ.of_iff fun v ↦ Iff.symm ?_)
    (hπ.of_iff fun v ↦ Iff.symm ?_)
  · refine ⟨fun ⟨i, hi⟩ ↦ ?_, fun ⟨n, _, i, _, hi⟩ ↦ ⟨i, hi⟩⟩
    obtain ⟨n, hn⟩ := hE (v 0)
    exact ⟨n, (below_iff_code hv L _ _).1 hn, i, hS hn hi, hi⟩
  · refine ⟨fun ⟨i, hi⟩ n ↦ ?_, fun h ↦ ?_⟩
    · by_cases hn : ∃ m, qLt (qAdd (L.seq m) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))
          (qAdd (cf n) (qInvPow2 (v 0)))
      · exact .inr ⟨i, hS ((below_iff_code hv L _ _).2 hn) hi, hi⟩
      · exact .inl (not_exists.1 hn)
    · obtain ⟨n, hn⟩ := hE (v 0)
      rcases h n with h | ⟨i, _, hi⟩
      · exact absurd ((below_iff_code hv L _ _).1 hn) (by simpa using h)
      · exact ⟨i, hi⟩

/-! ### Partial sums of `2⁻ᶠ⁽ⁱ⁾` for an injective function -/

open Classical in
/-- The family of partial sums `S ⟪B, n⟫ = ∑_{i < n, B ≤ f i} 2^(-f i)`, as rational codes, with
the recursion that defines it. -/
private structure SumData (f : 𝔐.N → 𝔐.N) where
  /-- The codes of the partial sums. -/
  S : 𝔐.N → 𝔐.N
  /-- `S` is a function of the model. -/
  mem : S ∈ 𝔐.funs
  /-- The empty sum is `0`. -/
  zero : ∀ B, S ⟪B, 0⟫ = qOfZ (zNat 0)
  /-- Adding the term `2⁻ᶠ⁽ⁱ⁾` if `B ≤ f i`. -/
  succ : ∀ B i, S ⟪B, i + 1⟫ =
    qAdd (S ⟪B, i⟫) (if B ≤ f i then qInvPow2 (f i) else qOfZ (zNat 0))

/-- The partial sums exist: `RCA₀` recursion with a parameter. -/
private lemma exists_sumData {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) : Nonempty (SumData f) := by
  classical
  obtain ⟨S, hS, h0, h1⟩ := exists_rec₂ (𝔐 := 𝔐) (fun _ ↦ qOfZ (zNat (0 : 𝔐.N)))
    (g := fun B i s ↦ qAdd s (if B ≤ f i then qInvPow2 (f i) else qOfZ (zNat 0)))
  exact ⟨⟨S, hS, h0, h1⟩⟩

namespace SumData

/-- All partial sums are valid rational codes. -/
private lemma valid {f : 𝔐.N → 𝔐.N} (D : SumData f) (B n : 𝔐.N) :
    qValid (D.S ⟪B, n⟫) := by
  classical
  have hS := D.mem
  refine RCA₀.induction (P := fun n ↦ qValid (D.S ⟪B, n⟫)) ?_ (fun n hn ↦ ?_) n
  · rw [D.zero]
    exact qValid_qOfZ _
  · rw [D.succ]
    refine qValid_qAdd hn ?_
    split_ifs
    · exact qValid_qInvPow2 _
    · exact qValid_qOfZ _

end SumData

open Classical in
/-- The weight of the term `i` in the sum at level `B`: `2⁻ᶠ⁽ⁱ⁾` if `B ≤ f i`, else `0`. -/
private noncomputable def weight (f : 𝔐.N → 𝔐.N) (B i : 𝔐.N) : QCode 𝔐.N :=
  if B ≤ f i then QCode.twoInvPow (f i) else 0

/-- The weight is `2⁻ᶠ⁽ⁱ⁾` for `B ≤ f i`. -/
private lemma weight_of_le {f : 𝔐.N → 𝔐.N} {B i : 𝔐.N} (h : B ≤ f i) :
    weight f B i = QCode.twoInvPow (f i) := by
  unfold weight; simp [h]

/-- The weight is `0` for `f i < B`. -/
private lemma weight_of_lt {f : 𝔐.N → 𝔐.N} {B i : 𝔐.N} (h : f i < B) : weight f B i = 0 := by
  unfold weight; simp [not_le.2 h]

/-- The weights are nonnegative. -/
private lemma weight_nonneg (f : 𝔐.N → 𝔐.N) (B i : 𝔐.N) : 0 ≤ weight f B i := by
  unfold weight
  split_ifs
  · exact (QCode.twoInvPow_pos _).le
  · exact le_rfl

/-- The partial sum `∑_{i < n, B ≤ f i} 2^(-f i)` as a rational. -/
private noncomputable def SumData.T {f : 𝔐.N → 𝔐.N} (D : SumData f) (B n : 𝔐.N) : QCode 𝔐.N :=
  QCode.mk (D.S ⟪B, n⟫) (D.valid B n)

/-- The empty sum. -/
private lemma SumData.T_zero {f : 𝔐.N → 𝔐.N} (D : SumData f) (B : 𝔐.N) : D.T B 0 = 0 := by
  unfold SumData.T
  rw [show QCode.mk (D.S ⟪B, 0⟫) (D.valid B 0) = QCode.mk (qOfZ (zNat 0)) (qValid_qOfZ _) from
    QCode.mk_eq_mk.2 (by rw [D.zero]; exact qEq_refl _)]
  rfl

/-- Adding one term.

Proof: the recursion equation `D.succ` for the code `S ⟪B, n + 1⟫` adds the code of the weight to
`S ⟪B, n⟫`; read it in the rationals (`QCode.mk_qAdd`). -/
private lemma SumData.T_succ {f : 𝔐.N → 𝔐.N} (D : SumData f) (B n : 𝔐.N) :
    D.T B (n + 1) = D.T B n + weight f B n := by
  classical
  have hw : qValid (if B ≤ f n then qInvPow2 (f n) else qOfZ (zNat (0 : 𝔐.N))) := by
    split_ifs
    · exact qValid_qInvPow2 _
    · exact qValid_qOfZ _
  unfold SumData.T
  rw [show QCode.mk (D.S ⟪B, n + 1⟫) (D.valid B (n + 1)) =
      QCode.mk (qAdd (D.S ⟪B, n⟫) (if B ≤ f n then qInvPow2 (f n) else qOfZ (zNat 0)))
        (qValid_qAdd (D.valid B n) hw) from
    QCode.mk_eq_mk.2 (by rw [D.succ]; exact qEq_refl _), QCode.mk_qAdd (D.valid B n) hw]
  congr 1
  unfold weight
  split_ifs
  · rfl
  · rfl

/-- The partial sums are nonnegative.

Proof: induction on `n`: the empty sum is `0`, and each step adds a nonnegative weight. -/
private lemma SumData.T_nonneg {f : 𝔐.N → 𝔐.N} (D : SumData f) (B n : 𝔐.N) : 0 ≤ D.T B n := by
  have hS := D.mem
  have h := RCA₀.induction (P := fun n ↦ qLe (qOfZ (zNat 0)) (D.S ⟪B, n⟫))
    (by rw [D.zero]; exact (QCode.mk_le_mk (hx := qValid_qOfZ _) (hy := qValid_qOfZ _)).1 le_rfl)
    (fun n hn ↦ by
      have h1 := (QCode.mk_le_mk (hx := qValid_qOfZ (zNat (0 : 𝔐.N))) (hy := D.valid B n)).2 hn
      have h2 := D.T_succ B n
      have h3 : 0 ≤ weight f B n := by
        unfold weight
        split_ifs
        · exact (QCode.twoInvPow_pos _).le
        · exact le_rfl
      exact (QCode.mk_le_mk (hx := qValid_qOfZ (zNat (0 : 𝔐.N))) (hy := D.valid B (n + 1))).1 (by
        change (0 : QCode 𝔐.N) ≤ D.T B (n + 1)
        change (0 : QCode 𝔐.N) ≤ D.T B n at h1
        linarith)) n
  exact (QCode.mk_le_mk (hx := qValid_qOfZ (zNat (0 : 𝔐.N))) (hy := D.valid B n)).2 h

/-- Induction step of `SumData.T_inv`: adding the term `n` preserves the two claims. If `f n < B`
both weights vanish; if `f n = B`, then `B` is new by injectivity and only the level `B` gains
`2⁻ᴮ`; if `B < f n`, both gain `2⁻ᶠ⁽ⁿ⁾`. -/
private lemma SumData.T_inv_step {f : 𝔐.N → 𝔐.N} (D : SumData f) (hinj : Function.Injective f)
    (B n : 𝔐.N) (h1 : D.T B n ≤ D.T (B + 1) n + QCode.twoInvPow B)
    (h2 : (∀ i < n, f i ≠ B) → D.T B n = D.T (B + 1) n) :
    D.T B (n + 1) ≤ D.T (B + 1) (n + 1) + QCode.twoInvPow B ∧
      ((∀ i < n + 1, f i ≠ B) → D.T B (n + 1) = D.T (B + 1) (n + 1)) := by
  rw [D.T_succ, D.T_succ]
  have ht := QCode.twoInvPow_pos B
  rcases lt_trichotomy (f n) B with hlt | heq | hgt
  · -- both weights vanish
    rw [weight_of_lt hlt, weight_of_lt (hlt.trans (lt_add_one B))]
    refine ⟨by linarith, fun h ↦ ?_⟩
    rw [h2 fun i hi ↦ h i (hi.trans (lt_add_one n))]
  · -- `f n = B`: `B` is new, by injectivity
    have hnew : ∀ i < n, f i ≠ B := fun i hi hfi ↦
      (hi.ne (hinj (hfi.trans heq.symm)))
    rw [weight_of_le heq.ge, heq, weight_of_lt (heq ▸ lt_add_one B), h2 hnew]
    refine ⟨by linarith, fun h ↦ absurd heq (h n (lt_add_one n))⟩
  · -- `B < f n`: both weights are `2⁻ᶠ⁽ⁿ⁾`
    rw [weight_of_le hgt.le, weight_of_le (succ_le_iff_lt.2 hgt)]
    refine ⟨by linarith, fun h ↦ ?_⟩
    rw [h2 fun i hi ↦ h i (hi.trans (lt_add_one n))]

/-- **Distinct exponents**: for injective `f`, the sum at level `B` is at most the sum at level
`B + 1` plus `2⁻ᴮ`, and equal to it if `B` is not among `f 0, …, f (n - 1)`.

Proof: induction on `n` inside the model, on the codes of the sums; the step is
`SumData.T_inv_step`. -/
private lemma SumData.T_inv {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (hinj : Function.Injective f)
    (D : SumData f) (B n : 𝔐.N) :
    D.T B n ≤ D.T (B + 1) n + QCode.twoInvPow B ∧
      ((∀ i < n, f i ≠ B) → D.T B n = D.T (B + 1) n) := by
  have hS := D.mem
  have hP (n : 𝔐.N) : (qLe (D.S ⟪B, n⟫) (qAdd (D.S ⟪B + 1, n⟫) (qInvPow2 B)) ∧
      ((∀ i < n, f i ≠ B) → qEq (D.S ⟪B, n⟫) (D.S ⟪B + 1, n⟫))) ↔
      (D.T B n ≤ D.T (B + 1) n + QCode.twoInvPow B ∧
        ((∀ i < n, f i ≠ B) → D.T B n = D.T (B + 1) n)) := by
    have hv := qValid_qAdd (D.valid (B + 1) n) (qValid_qInvPow2 B)
    refine and_congr ?_ (imp_congr_right fun _ ↦ ?_)
    · rw [← QCode.mk_le_mk (hx := D.valid B n) (hy := hv),
        QCode.mk_qAdd (D.valid (B + 1) n) (qValid_qInvPow2 B)]
      rfl
    · rw [← QCode.mk_eq_mk (hx := D.valid B n) (hy := D.valid (B + 1) n)]
      rfl
  refine (hP n).1 (RCA₀.induction (P := fun n ↦ qLe (D.S ⟪B, n⟫)
      (qAdd (D.S ⟪B + 1, n⟫) (qInvPow2 B)) ∧
      ((∀ i < n, f i ≠ B) → qEq (D.S ⟪B, n⟫) (D.S ⟪B + 1, n⟫))) ?_ (fun n hn ↦ ?_) n)
  · refine (hP 0).2 ⟨?_, fun _ ↦ ?_⟩
    · rw [D.T_zero, D.T_zero, zero_add]
      exact (QCode.twoInvPow_pos B).le
    · rw [D.T_zero, D.T_zero]
  · obtain ⟨h1, h2⟩ := (hP n).1 hn
    exact (hP (n + 1)).2 (D.T_inv_step hinj B n h1 h2)

/-- Terms of the sum at level `B` vanish if all values `f i` are below `B`.

Proof: induction on `n`: every weight `weight f B i` with `f i < B` is `0`. -/
private lemma SumData.T_eq_zero {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (D : SumData f) (B n : 𝔐.N)
    (h : ∀ i < n, f i < B) : D.T B n = 0 := by
  have hS := D.mem
  have hP (n : 𝔐.N) : ((∀ i < n, f i < B) → qEq (D.S ⟪B, n⟫) (qOfZ (zNat 0))) ↔
      ((∀ i < n, f i < B) → D.T B n = 0) := by
    refine imp_congr_right fun _ ↦ ?_
    rw [← QCode.mk_eq_mk (hx := D.valid B n) (hy := qValid_qOfZ (zNat (0 : 𝔐.N)))]
    rfl
  have := (hP n).1 (RCA₀.induction (P := fun n ↦ (∀ i < n, f i < B) →
      qEq (D.S ⟪B, n⟫) (qOfZ (zNat 0))) ?_ (fun n hn ↦ ?_) n) h
  · exact this
  · intro _
    rw [D.zero]
    exact qEq_refl _
  · intro hn'
    have h1 := (hP n).1 hn fun i hi ↦ hn' i (hi.trans (lt_add_one n))
    refine (hP (n + 1)).2 (fun _ ↦ ?_) hn'
    rw [D.T_succ, h1, weight_of_lt (hn' n (lt_add_one n)), add_zero]

/-- **The sums are bounded**: if all `f i` with `i < n` are below `K`, then the sum at level `B`
is at most `2 · 2⁻ᴮ` whenever `K ≤ B + d`, for every `d`. The induction on `d` goes down from
levels `B ≥ K`, where the sum is empty. -/
private lemma SumData.T_le {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (hinj : Function.Injective f)
    (D : SumData f) (n K : 𝔐.N) (hK : ∀ i < n, f i < K) (d : 𝔐.N) :
    ∀ B, K ≤ B + d → D.T B n ≤ 2 * QCode.twoInvPow B := by
  have hS := D.mem
  have hP (d : 𝔐.N) : (∀ B, K ≤ B + d → qLe (D.S ⟪B, n⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 B))) ↔
      (∀ B, K ≤ B + d → D.T B n ≤ 2 * QCode.twoInvPow B) := by
    refine forall_congr' fun B ↦ imp_congr_right fun _ ↦ ?_
    rw [← QCode.mk_le_mk (hx := D.valid B n)
      (hy := qValid_qMul (qValid_qOfZ (zNat (2 : 𝔐.N))) (qValid_qInvPow2 B)),
      QCode.mk_qMul (qValid_qOfZ (zNat (2 : 𝔐.N))) (qValid_qInvPow2 B), QCode.mk_qOfZ_two]
    rfl
  refine (hP d).1 (RCA₀.pi01_induction (P := fun d ↦ ∀ B, K ≤ B + d →
      qLe (D.S ⟪B, n⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 B))) ?_ (fun d hd ↦ ?_) d)
  · refine (hP 0).2 fun B hB ↦ ?_
    rw [D.T_eq_zero hf B n fun i hi ↦ (hK i hi).trans_le (by simpa using hB)]
    have := QCode.twoInvPow_pos B
    linarith
  · refine (hP (d + 1)).2 fun B hB ↦ ?_
    have h1 := (hP d).1 hd (B + 1) (by rw [show B + 1 + d = B + (d + 1) by ring]; exact hB)
    have h2 := (D.T_inv hf hinj B n).1
    rw [QCode.twoInvPow_succ] at h1
    linarith

/-- The sums at level `B` are at most `2 · 2⁻ᴮ`, for every length `n` (this uses that `f` is
injective). -/
private lemma SumData.T_le_two {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (hinj : Function.Injective f)
    (D : SumData f) (B n : 𝔐.N) : D.T B n ≤ 2 * QCode.twoInvPow B := by
  obtain ⟨K, hK⟩ : ∃ K, ∀ i < n, f i < K := by
    obtain ⟨b, hb⟩ := RCA₀.bounding (R := fun i y ↦ f i < y) (a := n)
      (fun i _ ↦ ⟨f i + 1, lt_add_one _⟩)
    exact ⟨b, fun i hi ↦ let ⟨_, hy, h⟩ := hb i hi; h.trans hy⟩
  exact D.T_le hf hinj n K hK K B (by simp)

/-- The partial sums are increasing in `n`.

Proof: induction on `i`: passing from `n + i` to `n + i + 1` adds a nonnegative weight. -/
private lemma SumData.T_mono {f : 𝔐.N → 𝔐.N} (D : SumData f) (B n i : 𝔐.N) :
    D.T B n ≤ D.T B (n + i) := by
  have hS := D.mem
  have hP (i : 𝔐.N) : qLe (D.S ⟪B, n⟫) (D.S ⟪B, n + i⟫) ↔ D.T B n ≤ D.T B (n + i) :=
    (QCode.mk_le_mk (hx := D.valid B n) (hy := D.valid B (n + i))).symm
  refine (hP i).1 (RCA₀.induction (P := fun i ↦ qLe (D.S ⟪B, n⟫) (D.S ⟪B, n + i⟫)) ?_
    (fun i hi ↦ ?_) i)
  · rw [_root_.add_zero]
    exact (QCode.mk_le_mk (hx := D.valid B n) (hy := D.valid B n)).1 le_rfl
  · have h1 := (hP i).1 hi
    have h2 := D.T_succ B (n + i)
    have h3 := weight_nonneg f B (n + i)
    rw [← _root_.add_assoc]
    exact (QCode.mk_le_mk (hx := D.valid B n) (hy := D.valid B (n + i + 1))).1 (by
      change D.T B n ≤ D.T B (n + i + 1)
      linarith)

/-- The bound `∑_{i < n} 2^(-f i) ≤ 2`. -/
private lemma SumData.T_zero_le {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (hinj : Function.Injective f)
    (D : SumData f) (n : 𝔐.N) : D.T 0 n ≤ 2 := by
  have := D.T_le_two hf hinj 0 n
  rwa [QCode.twoInvPow_zero, mul_one] at this

/-- The sums at level `0` add `2⁻ᶠ⁽ⁿ⁾`. -/
private lemma SumData.T_zero_succ {f : 𝔐.N → 𝔐.N} (D : SumData f) (n : 𝔐.N) :
    D.T 0 (n + 1) = D.T 0 n + QCode.twoInvPow (f n) := by
  rw [D.T_succ, weight_of_le zero_le]

/-- The sums at level `0` cannot exceed every multiple of `2⁻ᴮ`: they are at most `2`, but
`(2 · 2ᴮ + 1) · 2⁻ᴮ = 2 + 2⁻ᴮ`. -/
private lemma SumData.false_of_unbounded_sum {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinj : Function.Injective f) (D : SumData f) (B : 𝔐.N)
    (key : ∀ m : 𝔐.N, ∃ n, QCode.ofV m * QCode.twoInvPow B ≤ D.T 0 n) : False := by
  obtain ⟨n, hn⟩ := key (2 * Exp.exp B + 1)
  have h1 := D.T_zero_le hf hinj n
  have hE : QCode.ofV (Exp.exp B) * QCode.twoInvPow B = 1 := by
    have := QCode.twoInvPow_pos B
    rw [QCode.twoInvPow_eq_inv] at this ⊢
    exact mul_inv_cancel₀ (inv_pos.1 this).ne'
  have := QCode.twoInvPow_pos B
  rw [map_add, map_mul, map_one, map_ofNat] at hn
  have h5 : (2 * QCode.ofV (Exp.exp B) + 1) * QCode.twoInvPow B = 2 + QCode.twoInvPow B := by
    rw [add_mul, mul_assoc, hE]
    ring
  linarith

/-- For injective `f`, every level `B` is eventually exceeded by the values `f i`: otherwise
`2⁻ᴮ` would be added infinitely often to the partial sums, which are at most `2`. -/
private lemma SumData.exists_large {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinj : Function.Injective f) (D : SumData f) (B : 𝔐.N) :
    ∃ N, ∀ i, N ≤ i → B ≤ f i := by
  by_contra hcon
  push Not at hcon
  have hS := D.mem
  have hP (m : 𝔐.N) : (∃ n, qLe (qMul (qOfZ (zNat m)) (qInvPow2 B)) (D.S ⟪0, n⟫)) ↔
      ∃ n, QCode.ofV m * QCode.twoInvPow B ≤ D.T 0 n := by
    refine exists_congr fun n ↦ ?_
    rw [← QCode.mk_le_mk (hx := qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 B))
      (hy := D.valid 0 n), QCode.mk_qMul (qValid_qOfZ _) (qValid_qInvPow2 B),
      QCode.mk_qOfZ_zNat]
    rfl
  have key (m : 𝔐.N) : ∃ n, QCode.ofV m * QCode.twoInvPow B ≤ D.T 0 n := by
    refine (hP m).1 (RCA₀.induction (P := fun m ↦ ∃ n, qLe (qMul (qOfZ (zNat m)) (qInvPow2 B))
      (D.S ⟪0, n⟫)) ?_ (fun m hm ↦ ?_) m)
    · refine (hP 0).2 ⟨0, ?_⟩
      rw [map_zero, zero_mul]
      exact D.T_nonneg 0 0
    · obtain ⟨n, hn⟩ := (hP m).1 hm
      obtain ⟨i, hi, hfi⟩ := hcon n
      refine (hP (m + 1)).2 ⟨i + 1, ?_⟩
      have h1 := D.T_mono 0 n
      obtain ⟨j, rfl⟩ := le_iff_exists_add.1 hi
      have h2 := D.T_zero_succ (n + j)
      have h3 := QCode.twoInvPow_antitone (show f (n + j) ≤ B from hfi.le)
      have h4 := D.T_mono 0 n j
      rw [map_add, map_one]
      linarith
  exact D.false_of_unbounded_sum hf hinj B key

/-- The tail of the sum at level `0` beyond `N` is the tail of the sum at level `k` when all
`f i`, `i ≥ N`, are at least `k`.

Proof: induction on `i`: the next term of both sums is the same weight `2⁻ᶠ⁽ᴺ⁺ⁱ⁾`, since
`k ≤ f (N + i)`, so the inequality persists. -/
private lemma SumData.tail_eq {f : 𝔐.N → 𝔐.N} (D : SumData f) (k N : 𝔐.N)
    (hN : ∀ i, N ≤ i → k ≤ f i) (i : 𝔐.N) :
    D.T 0 (N + i) + D.T k N ≤ D.T k (N + i) + D.T 0 N := by
  have hS := D.mem
  have hP (i : 𝔐.N) : qLe (qAdd (D.S ⟪0, N + i⟫) (D.S ⟪k, N⟫))
      (qAdd (D.S ⟪k, N + i⟫) (D.S ⟪0, N⟫)) ↔
      D.T 0 (N + i) + D.T k N ≤ D.T k (N + i) + D.T 0 N := by
    rw [← QCode.mk_le_mk (hx := qValid_qAdd (D.valid 0 (N + i)) (D.valid k N))
      (hy := qValid_qAdd (D.valid k (N + i)) (D.valid 0 N)),
      QCode.mk_qAdd (D.valid 0 (N + i)) (D.valid k N),
      QCode.mk_qAdd (D.valid k (N + i)) (D.valid 0 N)]
    rfl
  refine (hP i).1 (RCA₀.induction (P := fun i ↦ qLe (qAdd (D.S ⟪0, N + i⟫) (D.S ⟪k, N⟫))
    (qAdd (D.S ⟪k, N + i⟫) (D.S ⟪0, N⟫))) ?_ (fun i hi ↦ ?_) i)
  · refine (hP 0).2 ?_
    rw [_root_.add_zero]
    exact le_of_eq (by ring)
  · refine (hP (i + 1)).2 ?_
    have h1 := (hP i).1 hi
    rw [← _root_.add_assoc, D.T_succ 0, D.T_succ k, weight_of_le (zero_le : 0 ≤ f (N + i)),
      weight_of_le (hN (N + i) (by simp))]
    linarith

/-- Beyond some `N`, the sums at level `0` grow by at most `2 · 2⁻ᵏ`. -/
private lemma SumData.tail_le {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (hinj : Function.Injective f)
    (D : SumData f) (k : 𝔐.N) :
    ∃ N, ∀ n, N ≤ n → D.T 0 n ≤ D.T 0 N + 2 * QCode.twoInvPow k := by
  obtain ⟨N, hN⟩ := D.exists_large hf hinj k
  refine ⟨N, fun n hn ↦ ?_⟩
  obtain ⟨i, rfl⟩ := le_iff_exists_add.1 hn
  have h1 := D.tail_eq k N hN i
  have h2 := D.T_le_two hf hinj k (N + i)
  have h3 := D.T_nonneg k N
  linarith

/-- **Partial sums of an injection**: for injective `f` there is a function `cf` of the model with
valid rational codes such that `c n` is the class of `cf n` and `c (n + 1) = c n + 2⁻ᶠ⁽ⁿ⁾`,
that is `c n = ∑_{i < n} 2^(-f i)`. The sums are bounded by `2`, increasing, and for each `k` the
tail beyond a suitable `N` adds at most `2 · 2⁻ᵏ`. -/
private lemma exists_partialSums {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinj : Function.Injective f) :
    ∃ cf : 𝔐.N → 𝔐.N, ∃ _ : cf ∈ 𝔐.funs, ∃ hv : ∀ n, qValid (cf n),
      (∀ n, QCode.mk (cf (n + 1)) (hv _) = QCode.mk (cf n) (hv n) + QCode.twoInvPow (f n)) ∧
      (∀ n, QCode.mk (cf n) (hv n) ≤ 2) ∧
      (∀ n i, QCode.mk (cf n) (hv n) ≤ QCode.mk (cf (n + i)) (hv (n + i))) ∧
      ∀ k, ∃ N, ∀ n, N ≤ n →
        QCode.mk (cf n) (hv n) ≤ QCode.mk (cf N) (hv N) + 2 * QCode.twoInvPow k := by
  obtain ⟨D⟩ := exists_sumData hf
  have hS := D.mem
  refine ⟨fun n ↦ D.S ⟪0, n⟫, RCA₀.fun_mem, fun n ↦ D.valid 0 n, fun n ↦ D.T_zero_succ n,
    fun n ↦ D.T_zero_le hf hinj n, fun n i ↦ D.T_mono 0 n i, fun k ↦ D.tail_le hf hinj k⟩

/-! ### The reversals -/

/-- The sequence of partial sums of an injection, as a sequence of reals: bounded by `2`. -/
private lemma partialSums_bounded {cf : 𝔐.N → 𝔐.N} (hcf : cf ∈ 𝔐.funs)
    (hv : ∀ n, qValid (cf n)) (h2 : ∀ n, QCode.mk (cf n) (hv n) ≤ 2) :
    (RealSeq.ofRat cf hcf hv).Bounded := by
  refine ⟨2, fun n m ↦ ?_⟩
  rw [RealSeq.row_val, RealSeq.val_ofRat, ModelReal.val_ofQ, map_ofNat]
  have := QCode.twoInvPow_pos m
  have := h2 n
  linarith

/-- The sequence of partial sums of an injection is increasing. -/
private lemma partialSums_increasing {f : 𝔐.N → 𝔐.N} {cf : 𝔐.N → 𝔐.N} (hcf : cf ∈ 𝔐.funs)
    (hv : ∀ n, qValid (cf n))
    (hstep : ∀ n, QCode.mk (cf (n + 1)) (hv _) = QCode.mk (cf n) (hv n) + QCode.twoInvPow (f n)) :
    (RealSeq.ofRat cf hcf hv).Increasing := by
  intro n m
  rw [RealSeq.row_val, RealSeq.row_val, RealSeq.val_ofRat, RealSeq.val_ofRat, hstep]
  have := QCode.twoInvPow_pos m
  have := QCode.twoInvPow_pos (f n)
  linarith

/-- The sequence of partial sums of an injection is Cauchy.

Proof: for `k`, take `N` with every later partial sum at most `c N + 2 · 2⁻⁽ᵏ⁺¹⁾`. The partial sums
from `N` on increase, so they lie in `[c N, c N + 2⁻ᵏ]` and differ pairwise by at most `2⁻ᵏ`. -/
private lemma partialSums_cauchy {cf : 𝔐.N → 𝔐.N} (hcf : cf ∈ 𝔐.funs)
    (hv : ∀ n, qValid (cf n))
    (hmono : ∀ n i, QCode.mk (cf n) (hv n) ≤ QCode.mk (cf (n + i)) (hv (n + i)))
    (htail : ∀ k, ∃ N, ∀ n, N ≤ n →
      QCode.mk (cf n) (hv n) ≤ QCode.mk (cf N) (hv N) + 2 * QCode.twoInvPow k) :
    (RealSeq.ofRat cf hcf hv).Cauchy := by
  intro k
  obtain ⟨N, hN⟩ := htail (k + 1)
  refine ⟨N, fun n n' hn hn' m ↦ ?_⟩
  rw [RealSeq.row_val, RealSeq.row_val, RealSeq.val_ofRat, RealSeq.val_ofRat]
  have e : 2 * QCode.twoInvPow (k + 1) = QCode.twoInvPow k := by
    rw [QCode.twoInvPow_succ]; ring
  obtain ⟨i, rfl⟩ := le_iff_exists_add.1 hn
  obtain ⟨i', rfl⟩ := le_iff_exists_add.1 hn'
  have h1 := hmono N i
  have h2 := hmono N i'
  have h3 := hN (N + i) (by simp)
  have h4 := hN (N + i') (by simp)
  have := QCode.twoInvPow_pos m
  rw [e] at h3 h4
  rw [abs_le]
  constructor <;> linarith

/-- The range of an injection exists if the partial sums `∑_{i < n} 2^(-f i)` converge. -/
private lemma range_of_partialSums {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinj : Function.Injective f) (H : ∀ x : RealSeq 𝔐, x.Bounded → x.Increasing → x.Cauchy →
      ∃ L, x.Converges L) : Set.range f ∈ 𝔐.sets := by
  obtain ⟨cf, hcf, hv, hstep, h2, hmono, htail⟩ := exists_partialSums hf hinj
  obtain ⟨L, hL⟩ := H _ (partialSums_bounded hcf hv h2) (partialSums_increasing hcf hv hstep)
    (partialSums_cauchy hcf hv hmono htail)
  exact range_mem_of_converges hf hcf hv hstep L hL

/-- `MCT` implies `RangeInj`: the partial sums `∑_{i < n} 2^(-f i)` of an injection `f` are bounded
and increasing, and the range of `f` is computed from their limit
([Simpson2009], §III.2). -/
theorem rangeInj_of_mct (h : MCT 𝔐) : RangeInj 𝔐 :=
  fun _ hf hinj ↦ range_of_partialSums hf hinj fun x hb hi _ ↦ h x hb hi

/-- `CauchyComplete` implies `RangeInj`: the partial sums `∑_{i < n} 2^(-f i)` of an injection `f`
form a Cauchy sequence, and the range of `f` is computed from their limit
([Simpson2009], §III.2). -/
theorem rangeInj_of_cauchyComplete (h : CauchyComplete 𝔐) : RangeInj 𝔐 :=
  fun _ hf hinj ↦ range_of_partialSums hf hinj fun x _ _ hc ↦ h x hc

/-- Over `RCA₀`, the monotone convergence theorem is equivalent to arithmetical comprehension
([Simpson2009], §III.2). -/
theorem mct_iff_aca : MCT 𝔐 ↔ ACA 𝔐 :=
  ⟨fun h ↦ aca_iff_rangeInj.2 (rangeInj_of_mct h), mct_of_aca⟩

/-- Over `RCA₀`, sequential completeness of the reals is equivalent to arithmetical comprehension
([Simpson2009], §III.2). -/
theorem cauchyComplete_iff_aca : CauchyComplete 𝔐 ↔ ACA 𝔐 :=
  ⟨fun h ↦ aca_iff_rangeInj.2 (rangeInj_of_cauchyComplete h), cauchyComplete_of_aca⟩

end RCA₀

/-- `ACA₀` is `RCA₀` plus the monotone convergence theorem ([Simpson2009], §III.2). -/
theorem aca₀_iff_mct (𝔐 : Model.{u}) : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, MCT 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.mct_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.mct_iff_aca.1 h⟩⟩

/-- `ACA₀` is `RCA₀` plus sequential completeness of the reals
([Simpson2009], §III.2). -/
theorem aca₀_iff_cauchyComplete (𝔐 : Model.{u}) : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, CauchyComplete 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.cauchyComplete_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.cauchyComplete_iff_aca.1 h⟩⟩

end ReverseMath
