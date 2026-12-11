module

public import ReverseMath.Numbers.SlowRealSup
public import ReverseMath.Principles.RamseyBounding
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Finite sets of reals without a rate

Over [`RCA₀`](##ReverseMath.RCA₀), the statement that every finite set of reals without a rate
([`Numbers.SlowReal`](##ReverseMath.Numbers.SlowReal)) is bounded is equivalent to the bounding
scheme `BΣ⁰₂`, and so is the statement that every nonempty finite set of such reals has a maximum
([FreundPischkeUftring2026], Lemma 2.13). Finite means: indexed by the numbers below a number `a` of
the model. `BΣ⁰₂` says that if every `n < a` has an `m` with `θ(n, m)`, for a `Σ⁰₂` formula `θ`,
then one bound on `m` works for all `n < a`.

## Main definitions

* `SlowRealFamily 𝔐`: a family of reals, given by a double sequence of rationals with Cauchy rows.
* `FiniteSlowRealsBounded 𝔐`, `FiniteSlowRealsMax 𝔐`: the two statements.

## Main results

* `RCA₀.finiteSlowRealsBounded_iff_bSigma0_two`, `RCA₀.finiteSlowRealsMax_iff_bSigma0_two`: each is
  equivalent to `BΣ⁰₂`.

## Implementation notes

* **Why bounds need `BΣ⁰₂`.** A single real is bounded in `RCA₀`
  ([`SlowReal.bdd`](##ReverseMath.SlowReal.bdd)). For a family, the bound of the `n`-th real depends
  on the index from which on its rationals are close together, which is not computable from `n`. For
  finitely many reals, one index that works for all of them is an instance of `BΣ⁰₂`. A real with
  the rate `2⁻ᵏ` does not have this problem: it is within `1` of its first rational.
* **The pigeonhole principle.** The proofs use `BΣ⁰₂` in the form of the infinite pigeonhole
  principle: every coloring of the numbers with `k` colors, for any `k` of the model, has an
  infinite set of one color (`RT¹_k`; the equivalence is Hirst's theorem,
  [`RCA₀.rt1_all_iff_bSigma0_two`](##ReverseMath.RCA₀.rt1_all_iff_bSigma0_two)).
* **`BΣ⁰₂` from bounds.** Suppose a coloring with `k` colors uses each color only finitely often.
  For each color `n` let `x_n` be the number after the last occurrence of `n`. The function that
  gives `x_n` need not be in the model, but `x_n` is a real without a rate: its `i`-th rational is
  the number after the last occurrence before `i`, which changes only finitely often. A common bound
  `b` of the `x_n` lies after the last occurrence of every color, but the number `b` has a color
  too.
* For a sequence whose rows are uniformly Cauchy ([`SlowRealSeq`](##ReverseMath.SlowRealSeq)) one
  index works for all rows, so its first `a` reals are bounded in `RCA₀`.

## References

* [FreundPischkeUftring2026]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Families of reals -/

/-- A family `(x_n)` of reals without a rate: one function `seq` of the model with `seq ⟪n, i⟫` the
`i`-th rational `x_(n,i)` of the `n`-th real. Each row is a Cauchy sequence, but the rows need not
be **uniformly** Cauchy, as they are in a [`SlowRealSeq`](##ReverseMath.SlowRealSeq). -/
structure SlowRealFamily (𝔐 : Model.{u}) [RCA₀ 𝔐] where
  /-- The codes: `seq ⟪n, i⟫` is the code of the `i`-th rational of the `n`-th real. -/
  seq : 𝔐.N → 𝔐.N
  /-- Each code is a valid rational code. -/
  valid : ∀ n i, qValid (seq ⟪n, i⟫)
  /-- The family is a function of the model. -/
  mem_funs : seq ∈ 𝔐.funs
  /-- Each row is a Cauchy sequence. -/
  cauchy : ∀ n, SeqCauchy fun i ↦ QCode.mk (seq ⟪n, i⟫) (valid n i)

namespace SlowRealFamily

variable (x : SlowRealFamily 𝔐)

/-- The `n`-th real of the family. -/
noncomputable def row (n : 𝔐.N) : SlowReal 𝔐 where
  seq i := x.seq ⟪n, i⟫
  valid i := x.valid n i
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy := x.cauchy n

/-- The family of the absolute values `|x_n|`. -/
noncomputable def abs : SlowRealFamily 𝔐 where
  seq p := qAbs (x.seq p)
  valid n i := qValid_qAbs (x.valid n i)
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy n := (x.row n).abs.cauchy

/-- The `n`-th real of `x.abs` is `|x_n|`. -/
lemma row_abs (n : 𝔐.N) : x.abs.row n = (x.row n).abs := rfl

end SlowRealFamily

/-! ### The principles -/

section Principles

variable (𝔐)

/-- Every finite set of reals without a rate is bounded: for a family `(x_n)` and a number `a` of
the model there is a number `b` of the model with `|x_n| ≤ b` for all `n < a`. -/
def FiniteSlowRealsBounded : Prop := ∀ (x : SlowRealFamily 𝔐) (a : 𝔐.N),
  ∃ b : 𝔐.N, ∀ n < a, (x.row n).abs ≤ SlowReal.ofQ (QCode.ofV b)

/-- Every nonempty finite set of reals without a rate has a maximum: for a family `(x_n)` and a
number `a > 0` of the model there is `m < a` with `x_n ≤ x_m` for all `n < a`. -/
def FiniteSlowRealsMax : Prop := ∀ (x : SlowRealFamily 𝔐) (a : 𝔐.N), 0 < a →
  ∃ m < a, ∀ n < a, x.row n ≤ x.row m

end Principles

/-! ### Maxima from the pigeonhole principle -/

/-- `BΣ⁰₂` gives maxima of finite sets of reals ([FreundPischkeUftring2026], Lemma 2.13). Let `c i`
be the index `n < a` for which the `i`-th rational `x_(n,i)` is greatest. By the infinite pigeonhole
principle, which `BΣ⁰₂` implies, `c` takes some value `m` infinitely often. Then `x_m` is the
maximum: for every `n < a` the inequality `x_(n,i) ≤ x_(m,i)` holds for infinitely many `i`, hence
up to every `ε > 0` for all large `i`, since both rows are Cauchy. -/
theorem BSigma0.finiteSlowRealsMax (h : BSigma0 2 𝔐) : FiniteSlowRealsMax 𝔐 := by
  intro x a ha
  obtain ⟨a, rfl⟩ := eq_succ_of_pos ha
  obtain ⟨c, hc, hcmax⟩ := RCA₀.exists_argmax (b := fun _ ↦ a) x.mem_funs RCA₀.fun_mem x.valid
  obtain ⟨H, -, hinf, m, hm⟩ := h.rt1 (a + 1) c hc fun i ↦ lt_succ_iff_le.2 (hcmax i).1
  have hma : m < a + 1 := by
    obtain ⟨i, hi, -⟩ := hinf 0
    exact hm i hi ▸ lt_succ_iff_le.2 (hcmax i).1
  refine ⟨m, hma, fun n hn ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (x.row n).cauchy_val (ε / 2) (by positivity)
  obtain ⟨M, hM⟩ := (x.row m).cauchy_val (ε / 2) (by positivity)
  obtain ⟨i, hi, hlt⟩ := hinf (max N M)
  have hNi := (le_max_left N M).trans hlt.le
  have hMi := (le_max_right N M).trans hlt.le
  have h₁ : (x.row n).val i ≤ (x.row m).val i := by
    have := (hcmax i).2 n (lt_succ_iff_le.1 hn)
    simp only [hm i hi] at this
    exact this
  refine ⟨max N M, fun j hj ↦ ?_⟩
  have h₂ := abs_lt.1 (hN j i ((le_max_left _ _).trans hj) hNi)
  have h₃ := abs_lt.1 (hM j i ((le_max_right _ _).trans hj) hMi)
  linarith [h₂.2, h₃.1]

/-- If finite sets of reals have maxima, they are bounded: the maximum of the `|x_n|` is below some
number of the model, by the Archimedean property. -/
theorem FiniteSlowRealsMax.bounded (h : FiniteSlowRealsMax 𝔐) : FiniteSlowRealsBounded 𝔐 := by
  intro x a
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, fun n hn ↦ absurd hn (not_neg n)⟩
  obtain ⟨m, -, hm⟩ := h x.abs a (pos_iff_ne_zero.2 ha)
  obtain ⟨b, hb⟩ := SlowRealQuot.exists_lt_ofV (SlowRealQuot.mk (x.abs.row m))
  exact ⟨b, fun n hn ↦ SlowRealQuot.mk_le_mk.1
    ((SlowRealQuot.mk_le_mk.2 (hm n hn)).trans hb.le)⟩

/-! ### The pigeonhole principle from bounds -/

/-- **The last occurrences of the colors**: for a coloring `c` there is a function `S` of the model
such that `S ⟪n, i⟫ = j + 1` for the last `j < i` of color `n`, and `S ⟪n, i⟫ = 0` if there is none.
It is given by recursion on `i`. -/
private lemma exists_lastOccurrence {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) :
    ∃ S ∈ 𝔐.funs, (∀ n i, c i = n → S ⟪n, i + 1⟫ = i + 1) ∧
      ∀ n i, c i ≠ n → S ⟪n, i + 1⟫ = S ⟪n, i⟫ := by
  classical
  obtain ⟨S, hS, -, hSs⟩ := RCA₀.exists_rec₂ (fun _ ↦ (0 : 𝔐.N))
    (g := fun n i s ↦ if c i = n then i + 1 else s)
  exact ⟨S, hS, fun n i h ↦ by rw [hSs, ite_eq_left h], fun n i h ↦ by rw [hSs, ite_eq_right h]⟩

/-- If finite sets of reals are bounded, then the infinite pigeonhole principle `RT¹_k` holds for
every number `k` of the model. Suppose every color of `c : ℕ → k` occurs only finitely often. Let
`x_(n,i) = j + 1` for the last `j < i` of color `n`, and `0` if there is none. The row `n` is
eventually constant, hence a real without a rate. A bound `b` of these `k` reals is impossible: the
number `b` has a color `n = c b`, and `x_(n,i) ≥ b + 1` for all `i > b`. -/
theorem FiniteSlowRealsBounded.rt1 (h : FiniteSlowRealsBounded 𝔐) (k : 𝔐.N) : RT1 𝔐 k := by
  intro c hc hck
  by_contra hno
  have hfin (n : 𝔐.N) : ∃ m, ∀ i, m < i → c i ≠ n := by
    by_contra! hne
    exact hno ⟨{i | c i = n}, RCA₀.setOf_mem, fun m ↦ let ⟨i, hi, hin⟩ := hne m; ⟨i, hin, hi⟩,
      n, fun i hi ↦ hi⟩
  obtain ⟨S, hS, hSpos, hSneg⟩ := exists_lastOccurrence hc
  -- rows are eventually constant
  have hconst {n m : 𝔐.N} (hm : ∀ i, m < i → c i ≠ n) (j : 𝔐.N) :
      S ⟪n, m + 1 + j⟫ = S ⟪n, m + 1⟫ := by
    refine RCA₀.induction (P := fun j ↦ S ⟪n, m + 1 + j⟫ = S ⟪n, m + 1⟫) (by simp)
      (fun j ih ↦ ?_) j
    rw [← _root_.add_assoc, hSneg n _ (hm _ ((lt_add_one m).trans_le le_self_add)), ih]
  let x : SlowRealFamily 𝔐 :=
    { seq := fun p ↦ qOfZ (zNat (S p))
      valid := fun _ _ ↦ qValid_qOfZ _
      mem_funs := RCA₀.fun_mem
      cauchy := fun n ε hε ↦ by
        obtain ⟨m, hm⟩ := hfin n
        refine ⟨m + 1, fun i j hi hj ↦ ?_⟩
        obtain ⟨i, rfl⟩ := le_iff_exists_add.1 hi
        obtain ⟨j, rfl⟩ := le_iff_exists_add.1 hj
        simpa only [hconst hm, _root_.sub_self, abs_zero] using hε }
  have hval (n i : 𝔐.N) : (x.row n).val i = QCode.ofV (S ⟪n, i⟫) := QCode.mk_qOfZ_zNat _
  obtain ⟨b, hb⟩ := h x k
  -- the row of the color `c b` exceeds `b`
  have hlow (j : 𝔐.N) : b + 1 ≤ S ⟪c b, b + 1 + j⟫ := by
    refine RCA₀.induction (P := fun j ↦ b + 1 ≤ S ⟪c b, b + 1 + j⟫) ?_ (fun j ih ↦ ?_) j
    · rw [_root_.add_zero, hSpos _ _ rfl]
    · rw [← _root_.add_assoc]
      by_cases hcj : c (b + 1 + j) = c b
      · rw [hSpos _ _ hcj]
        exact le_self_add.trans (le_self_add (a := b + 1 + j) (b := 1))
      · rwa [hSneg _ _ hcj]
  have h₁ : SlowRealQuot.ofQ (QCode.ofV (b + 1)) ≤ SlowRealQuot.mk (x.row (c b)) := by
    refine SlowRealQuot.ofQ_le_mk_of_eventually (b + 1) fun i hi ↦ ?_
    obtain ⟨j, rfl⟩ := le_iff_exists_add.1 hi
    rw [hval]
    exact QCode.ofV_le_ofV.2 (hlow j)
  have h₂ := SlowRealQuot.mk_le_mk.2 (hb (c b) (hck b))
  rw [SlowRealQuot.mk_abs, SlowRealQuot.mk_ofQ] at h₂
  have h₃ := SlowRealQuot.ofQ_le_ofQ.1 (h₁.trans ((le_abs_self _).trans h₂))
  exact absurd (QCode.ofV_le_ofV.1 h₃) (not_le.2 (lt_add_one b))

/-! ### The equivalences -/

namespace RCA₀

/-- **Finite sets of reals without a rate are bounded iff `BΣ⁰₂` holds**, over `RCA₀`
([FreundPischkeUftring2026], Lemma 2.13). -/
theorem finiteSlowRealsBounded_iff_bSigma0_two : FiniteSlowRealsBounded 𝔐 ↔ BSigma0 2 𝔐 :=
  ⟨fun h ↦ RT1.bSigma0_two h.rt1, fun h ↦ h.finiteSlowRealsMax.bounded⟩

/-- **Nonempty finite sets of reals without a rate have maxima iff `BΣ⁰₂` holds**, over `RCA₀`
([FreundPischkeUftring2026], Lemma 2.13). -/
theorem finiteSlowRealsMax_iff_bSigma0_two : FiniteSlowRealsMax 𝔐 ↔ BSigma0 2 𝔐 :=
  ⟨fun h ↦ finiteSlowRealsBounded_iff_bSigma0_two.1 h.bounded, BSigma0.finiteSlowRealsMax⟩

end RCA₀

end ReverseMath
