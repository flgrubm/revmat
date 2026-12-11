module

public import ReverseMath.Numbers.RealOrder
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Sequences of real numbers

Sequences of reals in a model of [`RCA₀`](##ReverseMath.RCA₀) and their limits ([Simpson2009],
Definition II.4.6). Reals are the Cauchy sequences of rational codes of
[`Numbers.Real`](##ReverseMath.Numbers.Real).

## Main definitions

* `ModelReal.LeAdd x y ε`, `ModelReal.DistLe x y ε`: `x ≤ y + ε` and `|x - y| ≤ ε` for reals and
  a rational `ε`, stated through the rationals `q_m`, `q'_m` of the two reals: `DistLe` says
  `|q_m - q'_m| ≤ ε + 2 · 2⁻ᵐ` for all `m`. These are `Π⁰₁` conditions on the sequences.
* `RealSeq 𝔐`: a sequence `n ↦ x_n` of reals, given by one function `f` of the model with
  `f ⟪n, k⟫` the `k`-th rational of the `n`-th real, `RealSeq.row x n`: the real `x_n`.
* `RealSeq.Converges x L`: `x_n → L`, that is `∀ k, ∃ N, ∀ n ≥ N, |x_n - L| ≤ 2⁻ᵏ`.
* `RealSeq.Cauchy`, `RealSeq.FastCauchy`, `RealSeq.Bounded`, `RealSeq.Increasing`.
* `RealSeq.fastLim x`: the limit of a fast Cauchy sequence, read off the diagonal.
* `RealSeq.comp x g`, `RealSeq.ofRat`: reindexing a sequence of reals by a function of the model,
  and the sequence of constant reals given by a function of rational codes.

## Main results

* `RealSeq.converges_fastLim`: in `RCA₀`, a sequence of reals with `|x_n - x_(n+i)| ≤ 2⁻ⁿ`
  converges, to the real whose `k`-th rational is the `(k+2)`-th rational of `x_(k+2)`
  ([Simpson2009], Exercise II.5.2, for `ℝ` and the bounds `2⁻ⁿ`).
* `ModelReal.distLe_iff_leAdd`, `ModelReal.rEq_iff_distLe`: `DistLe x y ε` is `LeAdd x y ε` and
  `LeAdd y x ε`; `DistLe x y 0` is `x =ℝ y`.
* `ModelReal.DistLe.trans`, `ModelReal.LeAdd.trans`: the triangle inequality and transitivity up
  to a rational.
* `RealSeq.converges_iff_code`, `Cauchy`, …: the code-level forms of the definitions, which show
  that they are arithmetical in the sequence.

## Implementation notes

* `DistLe` has the slack `2 · 2⁻ᵐ` because the `m`-th rational of a real is only within `2⁻ᵐ` of
  it. `ModelReal.DistLe.of_eventually` removes any slack `c · 2⁻ᵐ` that holds from some index on,
  by letting `m` grow in the Cauchy conditions; this gives the triangle inequality.
* A real sequence is a single function, so all conditions on the whole sequence are statements
  about the function `f` and are in the scope of `rm_definability`.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

section Reals

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

namespace ModelReal

variable {x y z : ModelReal 𝔐} {ε δ : QCode 𝔐.N}

/-! ### Distance and order up to a rational -/

/-- `x ≤ y + ε` for reals and a rational `ε`: `q_m ≤ q'_m + ε + 2 · 2⁻ᵐ` for all `m`. -/
def LeAdd (x y : ModelReal 𝔐) (ε : QCode 𝔐.N) : Prop :=
  ∀ m, x.val m ≤ y.val m + (ε + 2 * QCode.twoInvPow m)

/-- `|x - y| ≤ ε` for reals and a rational `ε`: `|q_m - q'_m| ≤ ε + 2 · 2⁻ᵐ` for all `m`. -/
def DistLe (x y : ModelReal 𝔐) (ε : QCode 𝔐.N) : Prop :=
  ∀ m, |x.val m - y.val m| ≤ ε + 2 * QCode.twoInvPow m

/-- `|x - y| ≤ ε` iff `x ≤ y + ε` and `y ≤ x + ε`. -/
lemma distLe_iff_leAdd : DistLe x y ε ↔ LeAdd x y ε ∧ LeAdd y x ε := by
  unfold DistLe LeAdd
  refine ⟨fun h ↦ ⟨fun m ↦ ?_, fun m ↦ ?_⟩, fun ⟨h₁, h₂⟩ m ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [(abs_le.1 (h m)).2]
  · linarith [(abs_le.1 (h m)).1]
  · linarith [h₂ m]
  · linarith [h₁ m]

/-- The rationals of a real approximate it: `|q_m - q_j| ≤ 2⁻ᵐ` for `m ≤ j`, in the form used to
move between indices. -/
lemma val_le_val_add {m j : 𝔐.N} (h : m ≤ j) (x : ModelReal 𝔐) :
    x.val m ≤ x.val j + QCode.twoInvPow m ∧ x.val j ≤ x.val m + QCode.twoInvPow m := by
  have := abs_le.1 (x.abs_sub_le h)
  constructor <;> linarith [this.1, this.2]

/-- A bound `x_j ≤ y_j + ε + c · 2⁻ʲ` for all large `j` gives `x ≤ y + ε`: `x_m ≤ x_j + 2⁻ᵐ` and
`y_j ≤ y_m + 2⁻ᵐ` for `j ≥ m`, and `j` is arbitrary large. -/
lemma LeAdd.of_eventually {c : QCode 𝔐.N} (hc : 0 ≤ c) (N : 𝔐.N)
    (h : ∀ j, N ≤ j → x.val j ≤ y.val j + (ε + c * QCode.twoInvPow j)) : LeAdd x y ε := by
  intro m
  refine QCode.le_of_forall_mul_twoInvPow (c := c) hc (max m N) fun j hj ↦ ?_
  have hmj : m ≤ j := (le_max_left _ _).trans hj
  have hNj : N ≤ j := (le_max_right _ _).trans hj
  have h1 := (val_le_val_add hmj x).1
  have h2 := (val_le_val_add hmj y).2
  have h3 := h j hNj
  linarith

/-- The same for `DistLe`. -/
lemma DistLe.of_eventually {c : QCode 𝔐.N} (hc : 0 ≤ c) (N : 𝔐.N)
    (h : ∀ j, N ≤ j → |x.val j - y.val j| ≤ ε + c * QCode.twoInvPow j) : DistLe x y ε := by
  refine distLe_iff_leAdd.2 ⟨LeAdd.of_eventually hc N fun j hj ↦ ?_,
    LeAdd.of_eventually hc N fun j hj ↦ ?_⟩
  · linarith [(abs_le.1 (h j hj)).2]
  · linarith [(abs_le.1 (h j hj)).1]

/-- `|x - x| ≤ ε` for `ε ≥ 0`. -/
lemma DistLe.refl (x : ModelReal 𝔐) (hε : 0 ≤ ε) : DistLe x x ε := fun m ↦ by
  rw [_root_.sub_self, abs_zero]
  have := QCode.twoInvPow_pos m
  positivity

/-- `|x - y| ≤ ε` is symmetric. -/
lemma DistLe.symm (h : DistLe x y ε) : DistLe y x ε := fun m ↦ by
  rw [abs_sub_comm]; exact h m

/-- A larger distance bound is weaker. -/
lemma DistLe.mono (h : DistLe x y ε) (hεδ : ε ≤ δ) : DistLe x y δ := fun m ↦
  (h m).trans (by linarith)

/-- The triangle inequality. -/
lemma DistLe.trans (h₁ : DistLe x y ε) (h₂ : DistLe y z δ) : DistLe x z (ε + δ) :=
  DistLe.of_eventually (c := 4) (by norm_num) 0 fun j _ ↦ by
    have a := h₁ j
    have b := h₂ j
    calc |x.val j - z.val j| = |(x.val j - y.val j) + (y.val j - z.val j)| := by ring_nf
      _ ≤ |x.val j - y.val j| + |y.val j - z.val j| := abs_add_le _ _
      _ ≤ ε + δ + 4 * QCode.twoInvPow j := by linarith

/-- `x ≤ y + ε` is transitive. -/
lemma LeAdd.trans (h₁ : LeAdd x y ε) (h₂ : LeAdd y z δ) : LeAdd x z (ε + δ) :=
  LeAdd.of_eventually (c := 4) (by norm_num) 0 fun j _ ↦ by
    have a := h₁ j
    have b := h₂ j
    linarith

/-- `x ≤ y + ε` for a larger `ε`. -/
lemma LeAdd.mono (h : LeAdd x y ε) (hεδ : ε ≤ δ) : LeAdd x y δ := fun m ↦
  (h m).trans (by linarith)

/-- `DistLe` implies `LeAdd`. -/
lemma DistLe.leAdd (h : DistLe x y ε) : LeAdd x y ε := (distLe_iff_leAdd.1 h).1

/-- `=ℝ` is `|x - y| ≤ 0`. -/
lemma rEq_iff_distLe : REq x y ↔ DistLe x y 0 := by
  unfold REq DistLe
  simp only [zero_add]

/-- `x ≤ℝ y` is `x ≤ y + 0`. -/
lemma le_iff_leAdd : x ≤ y ↔ LeAdd x y 0 := by
  unfold LeAdd
  rw [le_def, lt_def, not_exists]
  refine forall_congr' fun m ↦ ?_
  rw [not_lt, zero_add]

/-- Comparison of a real with a rational: `x ≤ℝ r` iff `q_m ≤ r + 2 · 2⁻ᵐ` for all `m`. -/
lemma le_ofQ_iff {r : QCode 𝔐.N} : x ≤ ofQ r ↔ ∀ m, x.val m ≤ r + 2 * QCode.twoInvPow m := by
  rw [le_iff_leAdd]
  unfold LeAdd
  simp only [val_ofQ, zero_add]

/-- Comparison of a rational with a real: `r ≤ℝ x` iff `r ≤ q_m + 2 · 2⁻ᵐ` for all `m`. -/
lemma ofQ_le_iff {r : QCode 𝔐.N} : ofQ r ≤ x ↔ ∀ m, r ≤ x.val m + 2 * QCode.twoInvPow m := by
  rw [le_def, lt_def, not_exists]
  refine forall_congr' fun m ↦ ?_
  rw [not_lt, val_ofQ]

/-- `|x - q| ≤ ε` for a rational `q` iff `q - ε ≤ x ≤ q + ε`. -/
lemma distLe_ofQ_iff {q : QCode 𝔐.N} :
    DistLe x (ofQ q) ε ↔ ofQ (q - ε) ≤ x ∧ x ≤ ofQ (q + ε) := by
  rw [ofQ_le_iff, le_ofQ_iff]
  unfold DistLe
  refine ⟨fun h ↦ ⟨fun m ↦ ?_, fun m ↦ ?_⟩, fun ⟨h₁, h₂⟩ m ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · have := (abs_le.1 (h m)).1
    simp only [val_ofQ] at this
    linarith
  · have := (abs_le.1 (h m)).2
    simp only [val_ofQ] at this
    linarith
  · have := h₁ m
    simp only [val_ofQ]
    linarith
  · have := h₂ m
    simp only [val_ofQ]
    linarith

/-- A real is within `2⁻ᵏ` of its `k`-th rational. -/
lemma distLe_ofQ_val (x : ModelReal 𝔐) (k : 𝔐.N) : DistLe x (ofQ (x.val k)) (QCode.twoInvPow k) :=
  fun m ↦ by
    rw [val_ofQ]
    have ht := QCode.twoInvPow_pos m
    have hk := QCode.twoInvPow_pos k
    rcases le_total k m with h | h
    · have := (val_le_val_add h x)
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
    · have := (val_le_val_add h x)
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]

/-! #### Code-level forms

`rm_definability` handles the code-level operations `qAdd`, `qAbs`, `qLe`, `qInvPow2`, …, so each
condition is restated through them. -/

/-- `|x - y| ≤ ε` for `ε` the class of a code `e`, at the level of codes. -/
lemma distLe_iff_code {e : 𝔐.N} (he : qValid e) :
    DistLe x y (QCode.mk e he) ↔ ∀ m, qLe (qAbs (qSub (x.seq m) (y.seq m)))
      (qAdd e (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
  refine forall_congr' fun m ↦ ?_
  have hd := qValid_qSub (x.valid m) (y.valid m)
  rw [← QCode.mk_le_mk (hx := qValid_qAbs hd)
    (hy := qValid_qAdd he (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 m))),
    QCode.mk_qAbs hd, QCode.mk_qSub (x.valid m) (y.valid m), QCode.mk_add_two_mul_twoInvPow he]
  rfl

/-- `x ≤ y + ε` for `ε` the class of a code `e`, at the level of codes. -/
lemma leAdd_iff_code {e : 𝔐.N} (he : qValid e) :
    LeAdd x y (QCode.mk e he) ↔ ∀ m, qLe (x.seq m)
      (qAdd (y.seq m) (qAdd e (qMul (qOfZ (zNat 2)) (qInvPow2 m)))) := by
  refine forall_congr' fun m ↦ ?_
  have h2 := qValid_qAdd he (qValid_qMul (qValid_qOfZ (zNat (2 : 𝔐.N))) (qValid_qInvPow2 m))
  rw [← QCode.mk_le_mk (hx := x.valid m) (hy := qValid_qAdd (y.valid m) h2),
    QCode.mk_qAdd (y.valid m) h2, QCode.mk_add_two_mul_twoInvPow he]
  rfl

/-- `x ≤ y + 0`, at the level of codes. -/
lemma leAdd_zero_iff_code :
    LeAdd x y 0 ↔ ∀ m, qLe (x.seq m)
      (qAdd (y.seq m) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
  refine forall_congr' fun m ↦ ?_
  have h2 := qValid_qMul (qValid_qOfZ (zNat (2 : 𝔐.N))) (qValid_qInvPow2 m)
  rw [← QCode.mk_le_mk (hx := x.valid m) (hy := qValid_qAdd (y.valid m) h2),
    QCode.mk_qAdd (y.valid m) h2, QCode.mk_two_mul_twoInvPow]
  simp only [zero_add]
  rfl

/-- The class of the code `⟪b, 1⟫` of a natural number `b` of the model is `b`. -/
lemma mk_qOfZ_zNat (b : 𝔐.N) :
    QCode.mk (qOfZ (zNat b)) (qValid_qOfZ _) = QCode.ofV b := by
  rw [← QCode.ofZ_mk, ZCode.mk_zNat, ← QCode.ofV_apply]

/-- `x ≤ b` for a natural number `b` of the model, at the level of codes. -/
lemma leAdd_ofV_iff_code (b : 𝔐.N) :
    LeAdd x (ofQ (QCode.ofV b)) 0 ↔ ∀ m, qLe (x.seq m)
      (qAdd (qOfZ (zNat b)) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
  refine forall_congr' fun m ↦ ?_
  have h2 := qValid_qAdd (qValid_qOfZ (zNat b)) (qValid_qMul (qValid_qOfZ (zNat (2 : 𝔐.N)))
    (qValid_qInvPow2 m))
  rw [← QCode.mk_le_mk (hx := x.valid m) (hy := h2),
    QCode.mk_qAdd (qValid_qOfZ _) (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 m)),
    mk_qOfZ_zNat, QCode.mk_two_mul_twoInvPow]
  simp only [val_ofQ, zero_add]
  rfl

/-- `ofQ` is an order embedding for `≤ℝ`. -/
lemma ofQ_le_ofQ {q r : QCode 𝔐.N} : ofQ q ≤ ofQ r ↔ q ≤ r := by
  rw [le_def, ofQ_lt_ofQ, _root_.not_lt]

/-- `x ≤ x + 0`. -/
lemma LeAdd.refl (x : ModelReal 𝔐) : LeAdd x x 0 := le_iff_leAdd.1 (ModelReal.le_refl x)

/-- `r ≤ℝ x` for a rational `r` the class of a code `c`, at the level of codes. -/
lemma ofQ_mk_le_iff_code {c : 𝔐.N} (hc : qValid c) :
    ofQ (QCode.mk c hc) ≤ x ↔ ∀ m, qLe c
      (qAdd (x.seq m) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
  rw [ofQ_le_iff]
  refine forall_congr' fun m ↦ ?_
  have h2 := qValid_qMul (qValid_qOfZ (zNat (2 : 𝔐.N))) (qValid_qInvPow2 m)
  rw [← QCode.mk_le_mk (hx := hc) (hy := qValid_qAdd (x.valid m) h2),
    QCode.mk_qAdd (x.valid m) h2, QCode.mk_two_mul_twoInvPow]
  rfl

end ModelReal

/-! ### Sequences of reals -/

/-- A sequence `n ↦ x_n` of real numbers of the model `𝔐`: one function `seq` of the model with
`seq ⟪n, k⟫` the `k`-th rational of the `n`-th real, each row satisfying the Cauchy condition
`|q_k - q_(k+i)| ≤ 2⁻ᵏ` ([Simpson2009], Definition II.4.6). -/
structure RealSeq (𝔐 : Model.{u}) [RCA₀ 𝔐] where
  /-- The codes: `seq ⟪n, k⟫` is the code of the `k`-th rational of the `n`-th real. -/
  seq : 𝔐.N → 𝔐.N
  /-- Each code is a valid rational code. -/
  valid : ∀ n k, qValid (seq ⟪n, k⟫)
  /-- The sequence is a function of the model. -/
  mem_funs : seq ∈ 𝔐.funs
  /-- Each row satisfies the Cauchy condition with modulus `2⁻ᵏ`. -/
  cauchy : ∀ n k i, |QCode.mk (seq ⟪n, k⟫) (valid n k) -
    QCode.mk (seq ⟪n, k + i⟫) (valid n (k + i))| ≤ QCode.twoInvPow k

namespace RealSeq

variable (x : RealSeq 𝔐)

/-- The `n`-th real of the sequence: it is a function of the model, by `Δ⁰₁` comprehension. -/
noncomputable def row (n : 𝔐.N) : ModelReal 𝔐 where
  seq k := x.seq ⟪n, k⟫
  valid k := x.valid n k
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy := x.cauchy n

/-- The `k`-th rational of the `n`-th real. -/
noncomputable def val (n k : 𝔐.N) : QCode 𝔐.N := (x.row n).val k

/-- The `k`-th rational of the `n`-th real is the class of the code `seq ⟪n, k⟫`. -/
lemma val_eq (n k : 𝔐.N) : x.val n k = QCode.mk (x.seq ⟪n, k⟫) (x.valid n k) := rfl

/-- The sequence of the `n`-th real is `k ↦ seq ⟪n, k⟫`. -/
@[simp] lemma row_seq (n k : 𝔐.N) : (x.row n).seq k = x.seq ⟪n, k⟫ := rfl

/-- The `k`-th rational of the `n`-th real, as a rational of the row. -/
lemma row_val (n k : 𝔐.N) : (x.row n).val k = x.val n k := rfl

/-- `|q_k - q_m| ≤ 2⁻ᵏ` for `k ≤ m` in each row. -/
lemma abs_sub_le (n : 𝔐.N) {k m : 𝔐.N} (h : k ≤ m) :
    |x.val n k - x.val n m| ≤ QCode.twoInvPow k := (x.row n).abs_sub_le h

variable {x}

/-! #### Reindexing and constant sequences -/

/-- The sequence `n ↦ x_(g n)` for a function `g` of the model. -/
noncomputable def comp (x : RealSeq 𝔐) (g : 𝔐.N → 𝔐.N) (hg : g ∈ 𝔐.funs) : RealSeq 𝔐 where
  seq p := x.seq ⟪g (π₁ p), π₂ p⟫
  valid n k := by simpa using x.valid (g n) k
  mem_funs := by
    have := x.mem_funs
    have := hg
    exact RCA₀.fun_mem
  cauchy n k i := by simpa using x.cauchy (g n) k i

/-- The rationals of `x.comp g hg` are those of `x` at `g n`. -/
lemma val_comp (g : 𝔐.N → 𝔐.N) (hg : g ∈ 𝔐.funs) (n k : 𝔐.N) :
    (x.comp g hg).val n k = x.val (g n) k := by
  simp only [val_eq, comp, pi₁_pair, pi₂_pair]

/-- The `n`-th real of `x.comp g hg` is the real of `x` at `g n`. -/
lemma row_comp (x : RealSeq 𝔐) {g : 𝔐.N → 𝔐.N} (hg : g ∈ 𝔐.funs) (n : 𝔐.N) :
    (x.comp g hg).row n = x.row (g n) := by
  simp [row, comp]

/-- The sequence of constant reals `n ↦ q_n`, for a function `q` of the model with valid
rational codes as values. -/
noncomputable def ofRat (q : 𝔐.N → 𝔐.N) (hq : q ∈ 𝔐.funs) (hv : ∀ n, qValid (q n)) :
    RealSeq 𝔐 where
  seq p := q (π₁ p)
  valid n k := by simpa using hv n
  mem_funs := by
    have := hq
    exact RCA₀.fun_mem
  cauchy n k i := by
    simp only [pi₁_pair, _root_.sub_self, abs_zero]
    exact (QCode.twoInvPow_pos k).le

/-- Every rational of the `n`-th real of `ofRat q` is `q n`. -/
@[simp] lemma val_ofRat (q : 𝔐.N → 𝔐.N) (hq : q ∈ 𝔐.funs) (hv : ∀ n, qValid (q n))
    (n k : 𝔐.N) : (ofRat q hq hv).val n k = QCode.mk (q n) (hv n) := by
  simp only [val_eq, ofRat, pi₁_pair]

/-! ### Convergence and related notions -/

/-- `x_n → L`: for every `k` there is `N` with `|x_n - L| ≤ 2⁻ᵏ` for all `n ≥ N`. The distance
is stated through the rationals of the reals (`ModelReal.DistLe`), so that the condition is
arithmetical in the functions of `x` and `L`. -/
def Converges (x : RealSeq 𝔐) (L : ModelReal 𝔐) : Prop :=
  ∀ k, ∃ N, ∀ n, N ≤ n → (x.row n).DistLe L (QCode.twoInvPow k)

/-- `x` is a Cauchy sequence: for every `k` there is `N` with `|x_n - x_n'| ≤ 2⁻ᵏ` for all
`n, n' ≥ N`. -/
def Cauchy (x : RealSeq 𝔐) : Prop :=
  ∀ k, ∃ N, ∀ n n', N ≤ n → N ≤ n' → (x.row n).DistLe (x.row n') (QCode.twoInvPow k)

/-- `x` is a fast Cauchy sequence: `|x_n - x_(n+i)| ≤ 2⁻ⁿ` for all `n`, `i`. -/
def FastCauchy (x : RealSeq 𝔐) : Prop :=
  ∀ n i, (x.row n).DistLe (x.row (n + i)) (QCode.twoInvPow n)

/-- `x` is bounded by a natural number `b` of the model: `x_n ≤ b` for all `n`. -/
def Bounded (x : RealSeq 𝔐) : Prop :=
  ∃ b : 𝔐.N, ∀ n, (x.row n).LeAdd (ModelReal.ofQ (QCode.ofV b)) 0

/-- `x` is increasing: `x_n ≤ x_(n+1)` for all `n`. -/
def Increasing (x : RealSeq 𝔐) : Prop :=
  ∀ n, (x.row n).LeAdd (x.row (n + 1)) 0

/-! ### Fast Cauchy sequences converge in `RCA₀` -/

/-- The limit of a fast Cauchy sequence, read off the diagonal: the `k`-th rational is the
`(k+2)`-th rational of `x_(k+2)`. With `a = k + 2`, the Cauchy condition is
`|x_a(a) - x_(a+i)(a+i)| ≤ |x_a(a) - x_a(a+i)| + |x_a(a+i) - x_(a+i)(a+i)| ≤ 2⁻ᵃ + 2⁻ᵃ ≤ 2⁻ᵏ`:
the first term is the Cauchy condition of the real `x_a`, the second is `FastCauchy`. -/
noncomputable def fastLim (x : RealSeq 𝔐) (hx : x.FastCauchy) : ModelReal 𝔐 where
  seq k := x.seq ⟪k + 1 + 1, k + 1 + 1⟫
  valid k := x.valid _ _
  mem_funs := by
    have := x.mem_funs
    exact RCA₀.fun_mem
  cauchy k i := by
    have e : k + i + 1 + 1 = (k + 1 + 1) + i := by ring
    change |x.val (k + 1 + 1) (k + 1 + 1) - x.val (k + i + 1 + 1) (k + i + 1 + 1)| ≤ _
    rw [e]
    set a := k + 1 + 1 with ha
    have h1 := x.abs_sub_le a (k := a) (m := a + i) (by simp)
    have h2 := hx a i (a + i)
    rw [row_val, row_val] at h2
    have h3 := QCode.twoInvPow_antitone (show a ≤ a + i by simp)
    have h4 : QCode.twoInvPow a = QCode.twoInvPow k / 4 := by
      rw [ha, QCode.twoInvPow_succ, QCode.twoInvPow_succ]; ring
    calc |x.val a a - x.val (a + i) (a + i)|
        = |(x.val a a - x.val a (a + i)) + (x.val a (a + i) - x.val (a + i) (a + i))| := by
          ring_nf
      _ ≤ |x.val a a - x.val a (a + i)| + |x.val a (a + i) - x.val (a + i) (a + i)| :=
          abs_add_le _ _
      _ ≤ QCode.twoInvPow k := by linarith

/-- The rationals of `fastLim`. -/
lemma fastLim_val (hx : x.FastCauchy) (k : 𝔐.N) :
    (fastLim x hx).val k = x.val (k + 1 + 1) (k + 1 + 1) := rfl

/-- In `RCA₀`, the `n`-th term of a fast Cauchy sequence is within `2⁻ⁿ` of its limit
`fastLim x`. For `j ≥ n` and `a = j + 2 = n + i`,
`|x_n(j) - x_a(a)| ≤ |x_n(j) - x_a(j)| + |x_a(j) - x_a(a)| ≤ 2⁻ⁿ + 3 · 2⁻ʲ`
by `FastCauchy` and the Cauchy condition of `x_a`; the slack `3 · 2⁻ʲ` vanishes by
`ModelReal.DistLe.of_eventually`. -/
theorem distLe_fastLim (hx : x.FastCauchy) (n : 𝔐.N) :
    (x.row n).DistLe (fastLim x hx) (QCode.twoInvPow n) := by
  refine ModelReal.DistLe.of_eventually (c := 3) (by norm_num) n fun j hj ↦ ?_
  obtain ⟨i, hi⟩ : ∃ i, j + 1 + 1 = n + i :=
    le_iff_exists_add.1 (hj.trans (by simp : j ≤ j + 1 + 1))
  have h1 := hx n i j
  rw [← hi] at h1
  rw [row_val, row_val] at h1
  have h2 := x.abs_sub_le (j + 1 + 1) (k := j) (m := j + 1 + 1) (by simp)
  rw [row_val, fastLim_val]
  set a := j + 1 + 1 with ha
  calc |x.val n j - x.val a a|
      = |(x.val n j - x.val a j) + (x.val a j - x.val a a)| := by ring_nf
    _ ≤ |x.val n j - x.val a j| + |x.val a j - x.val a a| := abs_add_le _ _
    _ ≤ QCode.twoInvPow n + 3 * QCode.twoInvPow j := by linarith

/-- **Fast Cauchy sequences converge** ([Simpson2009], Exercise II.5.2, for `ℝ` and the bounds
`2⁻ⁿ`): in `RCA₀`, if `|x_n - x_(n+i)| ≤ 2⁻ⁿ` then `x_n → fastLim x`. -/
theorem converges_fastLim (hx : x.FastCauchy) : x.Converges (fastLim x hx) := fun k ↦
  ⟨k, fun n hn ↦ (distLe_fastLim hx n).mono (QCode.twoInvPow_antitone hn)⟩

/-! ### Code-level forms and definability of the conditions -/

/-- `x_n → L` at the level of codes. -/
lemma converges_iff_code {L : ModelReal 𝔐} :
    x.Converges L ↔ ∀ k, ∃ N, ∀ n, N ≤ n → ∀ m,
      qLe (qAbs (qSub (x.seq ⟪n, m⟫) (L.seq m)))
        (qAdd (qInvPow2 k) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
  refine forall_congr' fun k ↦ exists_congr fun N ↦ forall_congr' fun n ↦
    imp_congr_right fun _ ↦ ?_
  exact ModelReal.distLe_iff_code (qValid_qInvPow2 k)

/-- `x` is Cauchy, at the level of codes. -/
lemma cauchy_iff_code :
    x.Cauchy ↔ ∀ k, ∃ N, ∀ n n', N ≤ n → N ≤ n' → ∀ m,
      qLe (qAbs (qSub (x.seq ⟪n, m⟫) (x.seq ⟪n', m⟫)))
        (qAdd (qInvPow2 k) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
  refine forall_congr' fun k ↦ exists_congr fun N ↦ forall_congr' fun n ↦
    forall_congr' fun n' ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ ?_
  exact ModelReal.distLe_iff_code (qValid_qInvPow2 k)

/-- `x` is fast Cauchy, at the level of codes. -/
lemma fastCauchy_iff_code :
    x.FastCauchy ↔ ∀ n i m,
      qLe (qAbs (qSub (x.seq ⟪n, m⟫) (x.seq ⟪n + i, m⟫)))
        (qAdd (qInvPow2 n) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
  refine forall_congr' fun n ↦ forall_congr' fun i ↦ ?_
  exact ModelReal.distLe_iff_code (qValid_qInvPow2 n)

/-- `x` is bounded, at the level of codes. -/
lemma bounded_iff_code :
    x.Bounded ↔ ∃ b : 𝔐.N, ∀ n m, qLe (x.seq ⟪n, m⟫)
      (qAdd (qOfZ (zNat b)) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
  refine exists_congr fun b ↦ forall_congr' fun n ↦ ?_
  exact ModelReal.leAdd_ofV_iff_code b

/-- `x` is increasing, at the level of codes. -/
lemma increasing_iff_code :
    x.Increasing ↔ ∀ n m, qLe (x.seq ⟪n, m⟫)
      (qAdd (x.seq ⟪n + 1, m⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
  exact forall_congr' fun n ↦ ModelReal.leAdd_zero_iff_code

/-- Convergence is arithmetical in the functions of the sequence and of the limit. -/
theorem converges_definable (x : RealSeq 𝔐) (L : ModelReal 𝔐) :
    𝔐.Definable .arith fun _ : Fin 0 → 𝔐.N ↦ x.Converges L := by
  have := x.mem_funs
  have := L.mem_funs
  have h : 𝔐.Definable .arith fun _ : Fin 0 → 𝔐.N ↦ ∀ k, ∃ N, ∀ n, N ≤ n → ∀ m,
      qLe (qAbs (qSub (x.seq ⟪n, m⟫) (L.seq m)))
        (qAdd (qInvPow2 k) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
    rm_definability
  exact h.of_iff fun _ ↦ converges_iff_code.symm

/-- Being Cauchy is arithmetical in the function of the sequence. -/
theorem cauchy_definable (x : RealSeq 𝔐) :
    𝔐.Definable .arith fun _ : Fin 0 → 𝔐.N ↦ x.Cauchy := by
  have := x.mem_funs
  have h : 𝔐.Definable .arith fun _ : Fin 0 → 𝔐.N ↦ ∀ k, ∃ N, ∀ n n', N ≤ n → N ≤ n' → ∀ m,
      qLe (qAbs (qSub (x.seq ⟪n, m⟫) (x.seq ⟪n', m⟫)))
        (qAdd (qInvPow2 k) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
    rm_definability
  exact h.of_iff fun _ ↦ cauchy_iff_code.symm

/-- Being fast Cauchy is `Π⁰₁` in the function of the sequence. -/
theorem fastCauchy_definable (x : RealSeq 𝔐) :
    𝔐.Definable (𝚷⁰ 1) fun _ : Fin 0 → 𝔐.N ↦ x.FastCauchy := by
  have := x.mem_funs
  have h : 𝔐.Definable (𝚷⁰ 1) fun _ : Fin 0 → 𝔐.N ↦ ∀ n i m,
      qLe (qAbs (qSub (x.seq ⟪n, m⟫) (x.seq ⟪n + i, m⟫)))
        (qAdd (qInvPow2 n) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
    rm_definability
  exact h.of_iff fun _ ↦ fastCauchy_iff_code.symm

/-- Being bounded is arithmetical in the function of the sequence. -/
theorem bounded_definable (x : RealSeq 𝔐) :
    𝔐.Definable .arith fun _ : Fin 0 → 𝔐.N ↦ x.Bounded := by
  have := x.mem_funs
  have h : 𝔐.Definable .arith fun _ : Fin 0 → 𝔐.N ↦ ∃ b : 𝔐.N, ∀ n m, qLe (x.seq ⟪n, m⟫)
      (qAdd (qOfZ (zNat b)) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
    rm_definability
  exact h.of_iff fun _ ↦ bounded_iff_code.symm

/-- Being increasing is `Π⁰₁` in the function of the sequence. -/
theorem increasing_definable (x : RealSeq 𝔐) :
    𝔐.Definable (𝚷⁰ 1) fun _ : Fin 0 → 𝔐.N ↦ x.Increasing := by
  have := x.mem_funs
  have h : 𝔐.Definable (𝚷⁰ 1) fun _ : Fin 0 → 𝔐.N ↦ ∀ n m, qLe (x.seq ⟪n, m⟫)
      (qAdd (x.seq ⟪n + 1, m⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
    rm_definability
  exact h.of_iff fun _ ↦ increasing_iff_code.symm

/-- An increasing sequence satisfies `x_n ≤ x_(n+i)` for all `n`, `i`. -/
lemma Increasing.mono (hx : x.Increasing) (n i : 𝔐.N) : (x.row n).LeAdd (x.row (n + i)) 0 := by
  have := x.mem_funs
  have hP : 𝔐.DefinablePred (𝚷⁰ 1) fun i ↦ (x.row n).LeAdd (x.row (n + i)) 0 := by
    have h : 𝔐.DefinablePred (𝚷⁰ 1) fun i ↦ ∀ m, qLe (x.seq ⟪n, m⟫)
        (qAdd (x.seq ⟪n + i, m⟫) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
      rm_definability
    refine h.of_iff fun v ↦ ?_
    exact (ModelReal.leAdd_zero_iff_code (x := x.row n) (y := x.row (n + v 0))).symm
  refine RCA₀.pi01_induction (P := fun i ↦ (x.row n).LeAdd (x.row (n + i)) 0) ?_ ?_ i hP
  · rw [_root_.add_zero]
    exact ModelReal.LeAdd.refl _
  · intro i hi
    have h2 := hi.trans (hx (n + i))
    rw [_root_.add_zero] at h2
    rwa [← _root_.add_assoc]

/-- The distance of the `n`-th real of `x.comp g hg` to a real is that of `x_(g n)`. -/
lemma distLe_row_comp (x : RealSeq 𝔐) (g : 𝔐.N → 𝔐.N) (hg : g ∈ 𝔐.funs) (n : 𝔐.N)
    (L : ModelReal 𝔐) (ε : QCode 𝔐.N) :
    ((x.comp g hg).row n).DistLe L ε ↔ (x.row (g n)).DistLe L ε := by
  unfold ModelReal.DistLe
  simp only [row_val, val_comp]

end RealSeq

end Reals

end ReverseMath
