module

public import ReverseMath.Numbers.Expansion
public import ReverseMath.Numbers.RealCode
public import ReverseMath.Principles.TreePaths
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# The Heine–Borel covering lemma and `WKL`

Over [`RCA₀`](##ReverseMath.RCA₀), the Heine–Borel covering lemma for the closed unit interval is
equivalent to weak König's lemma ([Simpson2009], Theorem IV.1.2; announced by [Friedman1976]). Here
the endpoints of the covering intervals are rational; Simpson allows real endpoints and reduces them
to rational ones.

## Main definitions

* `IntervalSeq`: a sequence of open intervals with rational endpoints, as a function of the model.
* `HeineBorel`: every such sequence covering `[0, 1]` has a finite subcover, one with indices
  below some `N`.

## Main results

* `RCA₀.heineBorel_of_wkl`: `WKL` proves `HeineBorel`.
* `RCA₀.wkl_of_heineBorel`: `HeineBorel` proves `WKL`.
* `RCA₀.heineBorel_iff_wkl`: the equivalence over `RCA₀`.
* `wkl₀_iff_heineBorel`: `WKL₀` is `RCA₀` plus `HeineBorel`.

## Implementation notes

* A sequence of intervals is a function `seq` with `seq n = ⟪a, b⟫`, a pair code of two rational
  codes. The `n`-th interval is `(a, b)`; an interval with `b ≤ a` is empty.
* `WKL ⇒ HeineBorel`. The tree of the cover consists of the binary sequences `σ` such that for
  every `j ≤ |σ|`, the dyadic interval `[v / 2ʲ, (v + 1) / 2ʲ]` of the initial segment of length `j`
  lies in no interval with index below `j`. A path would give a real in `[0, 1]` in no interval,
  so the tree has no path. By `WKL` it is finite, with no node of some length `N`. The first `N`
  intervals then cover `[0, 1]`: a point outside them gives nodes of every length up to `N`.
* `HeineBorel ⇒ WKL`. For an infinite binary tree `T` without path, the cover uses the Cantor set
  construction in base 3: the middle third of the interval `C_σ` of each binary `σ` is covered by
  the interval `⟪σ, 0⟫`, and a slightly enlarged `C_σ` for each `σ ∉ T` by `⟪σ, 1⟫`. Without a
  path, every point of `[0, 1]` is covered. A node of `T` of length more than `2 N` gives a point
  of `[0, 1]` outside the intervals with index below `N`. The bound `2 N` comes from
  `lh s ≤ 2 s` for pair codes.

## References

* [Friedman1976]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

section Definitions

variable (𝔐 : Model.{u}) [RCA₀ 𝔐]

/-- A sequence of open intervals with rational endpoints: a function `seq` of the model whose
value `seq n = ⟪a, b⟫` codes the `n`-th interval `(a, b)` by two rational codes. -/
structure IntervalSeq where
  /-- The codes `⟪a_n, b_n⟫` of the endpoints of the `n`-th interval. -/
  seq : 𝔐.N → 𝔐.N
  /-- Both endpoints are rational codes. -/
  valid : ∀ n, qValid (π₁ (seq n)) ∧ qValid (π₂ (seq n))
  /-- The sequence is a function of the model. -/
  mem_funs : seq ∈ 𝔐.funs

variable {𝔐}

namespace IntervalSeq

/-- The left endpoint `a_n` of the `n`-th interval. -/
noncomputable def left (c : IntervalSeq 𝔐) (n : 𝔐.N) : QCode 𝔐.N :=
  QCode.mk (π₁ (c.seq n)) (c.valid n).1

/-- The right endpoint `b_n` of the `n`-th interval. -/
noncomputable def right (c : IntervalSeq 𝔐) (n : 𝔐.N) : QCode 𝔐.N :=
  QCode.mk (π₂ (c.seq n)) (c.valid n).2

/-- The `n`-th interval `(a_n, b_n)` contains the real `x`. -/
def Covers (c : IntervalSeq 𝔐) (n : 𝔐.N) (x : ModelReal 𝔐) : Prop :=
  ModelReal.ofQ (c.left n) < x ∧ x < ModelReal.ofQ (c.right n)

end IntervalSeq

variable (𝔐)

/-- The Heine–Borel covering lemma for `[0, 1]`: if a sequence of open intervals with rational
endpoints covers every real `x` with `0 ≤ x ≤ 1`, then finitely many of them, those with index
below some `N`, already cover `[0, 1]`. -/
def HeineBorel : Prop :=
  ∀ c : IntervalSeq 𝔐, (∀ x : ModelReal 𝔐, 0 ≤ x → x ≤ 1 → ∃ n, c.Covers n x) →
    ∃ N, ∀ x : ModelReal 𝔐, 0 ≤ x → x ≤ 1 → ∃ n < N, c.Covers n x

end Definitions

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Weak König's lemma proves the Heine–Borel covering lemma -/

/-- The interval `[v / 2ʲ, (v + 1) / 2ʲ]` lies in the `n`-th interval, at the level of codes. -/
def DyCovered (c : IntervalSeq 𝔐) (n v j : 𝔐.N) : Prop :=
  qLt (π₁ (c.seq n)) (qFrac v (pw 1 j)) ∧ qLt (qFrac (v + 1) (pw 1 j)) (π₂ (c.seq n))

/-- The tree of binary sequences `σ` such that for every `j ≤ |σ|`, the dyadic interval of the
initial segment of length `j` lies in no interval with index `< j`. -/
def coverTree (c : IntervalSeq 𝔐) : Set 𝔐.N :=
  {σ | IsBinarySeq σ ∧ ∀ j ≤ lh σ, ∀ n < j, ¬DyCovered c n (digitVal 1 σ j) j}

/-- The tree of the cover is a set of the model. -/
lemma coverTree_mem (c : IntervalSeq 𝔐) : coverTree c ∈ 𝔐.sets := by
  have := Model.DefinableFn.of_mem_funs c.mem_funs
  unfold coverTree DyCovered IsBinarySeq
  exact RCA₀.setOf_mem

/-- The tree of the cover is a binary tree. -/
lemma isBinaryTree_coverTree (c : IntervalSeq 𝔐) : IsBinaryTree (coverTree c) := by
  refine ⟨⟨fun s hs ↦ hs.1.1, fun s hs t ht hts ↦ ?_⟩, fun s hs ↦ hs.1⟩
  have hts' := (ht.subset_iff hs.1.1).1 hts
  refine ⟨⟨ht, fun i hi ↦ ?_⟩, fun j hj n hn ↦ ?_⟩
  · rw [hts'.2 i hi]
    exact hs.1.2 i (hi.trans_le hts'.1)
  · rw [digitVal_congr (d := 1) (fun i hi ↦ hts'.2 i (hi.trans_le hj))]
    exact hs.2 j (hj.trans hts'.1) n hn

/-- `DyCovered` says that the dyadic interval lies in the `n`-th interval. -/
lemma dyCovered_iff (c : IntervalSeq 𝔐) (n σ j : 𝔐.N) :
    DyCovered c n (digitVal 1 σ j) j ↔
      c.left n < dyad 1 σ j ∧ dyad 1 σ j + pwInv 1 j < c.right n := by
  rw [dyad_add_pwInv_eq_mk, dyad_eq_mk, IntervalSeq.left, IntervalSeq.right, QCode.mk_lt_mk,
    QCode.mk_lt_mk]
  rfl

/-- **No path**: if the intervals cover `[0, 1]`, the tree has no function path. A path gives the
real `x = ∑ b_i 2⁻⁽ⁱ⁺¹⁾` of its binary expansion `b`, which lies in `[0, 1]`. It lies in the
`n`-th interval, so from some index `k > n` on, the dyadic interval of the initial segment of
length `k` of the path lies in the `n`-th interval, and this initial segment is not in the tree. -/
theorem not_exists_isFunPath_coverTree (c : IntervalSeq 𝔐)
    (hcov : ∀ x : ModelReal 𝔐, 0 ≤ x → x ≤ 1 → ∃ n, c.Covers n x) :
    ¬∃ f ∈ 𝔐.funs, IsFunPath (coverTree c) f := by
  rintro ⟨f, hf, hpath⟩
  have hT := isBinaryTree_coverTree c
  obtain ⟨p, hp, hpT, hpz⟩ := exists_chain_of_isFunPath hT.1 hf hpath
  have hb (k : 𝔐.N) : Digits01 (p k) k := fun i hi ↦
    (hT.isBinarySeq (hpT k).1).2 i (by rw [(hpT k).2]; exact hi)
  have hag (k m : 𝔐.N) (_ : k ≤ m) (i : 𝔐.N) (hi : i < k) : znth (p k) i = znth (p m) i :=
    (hpz k i hi).trans (hpz m i (hi.trans_le ‹k ≤ m›)).symm
  set x := ModelReal.ofChain p hp hb hag with hx
  obtain ⟨n, hn₁, hn₂⟩ := hcov x ModelReal.zero_le_ofChain ModelReal.ofChain_le_one
  obtain ⟨m₁, hm₁⟩ := ModelReal.exists_forall_lt_val_ofChain hn₁
  obtain ⟨m₂, hm₂⟩ := ModelReal.exists_forall_val_ofChain_lt hn₂
  set k := max (max m₁ m₂) (n + 1)
  have hk₁ := hm₁ k ((le_max_left _ _).trans (le_max_left _ _))
  have hk₂ := hm₂ k ((le_max_right _ _).trans (le_max_left _ _))
  rw [ModelReal.val_ofChain] at hk₁ hk₂
  rw [← pwInv_one] at hk₂
  have hnk : n < k := lt_of_lt_of_le (lt_add_one n) (le_max_right _ _)
  refine (hpT k).1.2 k ((hpT k).2.ge) n hnk ((dyCovered_iff c n (p k) k).2 ⟨hk₁, hk₂⟩)

/-- `x` lies in the interval `[v / (d + 1)ʲ, (v + 1) / (d + 1)ʲ]`, at the level of codes. -/
def InDy (d : 𝔐.N) (x : ModelReal 𝔐) (v j : 𝔐.N) : Prop :=
  (∀ m, qLe (qFrac v (pw d j)) (qAdd (x.seq m) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))) ∧
    ∀ m, qLe (x.seq m) (qAdd (qFrac (v + 1) (pw d j)) (qMul (qOfZ (zNat 2)) (qInvPow2 m)))

/-- `InDy` unfolded: `x` lies in the interval of the node `σ` at level `j`. -/
lemma inDy_iff (d : 𝔐.N) (x : ModelReal 𝔐) (σ j : 𝔐.N) :
    InDy d x (digitVal d σ j) j ↔
      ModelReal.ofQ (dyad d σ j) ≤ x ∧ x ≤ ModelReal.ofQ (dyad d σ j + pwInv d j) := by
  rw [dyad_add_pwInv_eq_mk, dyad_eq_mk, ModelReal.ofQ_mk_le_iff_code,
    ModelReal.le_ofQ_mk_iff_code]
  rfl

/-- Appending a digit to a node of the tree gives a node, if the dyadic interval of the longer
sequence lies in no interval of index `≤ |σ|`. -/
lemma seqCons_mem_coverTree {c : IntervalSeq 𝔐} {σ b : 𝔐.N} (hσ : σ ∈ coverTree c)
    (hb : b = 0 ∨ b = 1)
    (hnc : ∀ n < lh σ + 1, ¬DyCovered c n (digitVal 1 (σ ⁀' b) (lh σ + 1)) (lh σ + 1)) :
    σ ⁀' b ∈ coverTree c := by
  have hs := hσ.1.1
  have hl := hs.lh_seqCons b
  refine ⟨⟨hs.seqCons b, fun i hi ↦ ?_⟩, fun j hj n hn ↦ ?_⟩
  · rw [hl] at hi
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with h | rfl
    · rw [hs.znth_seqCons_of_lt h]
      exact hσ.1.2 i h
    · rwa [hs.znth_seqCons_lh]
  · rw [hl] at hj
    rcases hj.lt_or_eq with h | rfl
    · rw [digitVal_congr (t := σ) fun i hi ↦
        hs.znth_seqCons_of_lt (hi.trans_le (lt_succ_iff_le.1 h))]
      exact hσ.2 j (lt_succ_iff_le.1 h) n hn
    · exact hnc n hn

/-- A real in the dyadic interval of `σ` that is in no interval of index `n < N`: its interval is
in no such interval either. -/
lemma not_dyCovered_of_mem {c : IntervalSeq 𝔐} {n σ j : 𝔐.N} {x : ModelReal 𝔐}
    (hun : ¬c.Covers n x) (hl : ModelReal.ofQ (dyad 1 σ j) ≤ x)
    (hr : x ≤ ModelReal.ofQ (dyad 1 σ j + pwInv 1 j)) : ¬DyCovered c n (digitVal 1 σ j) j := by
  rw [dyCovered_iff]
  exact fun h ↦ hun ⟨ModelReal.lt_of_lt_of_le (ModelReal.ofQ_lt_ofQ.2 h.1) hl,
    ModelReal.lt_of_le_of_lt hr (ModelReal.ofQ_lt_ofQ.2 h.2)⟩

/-- **Extending a node towards an uncovered point**: if `x` lies in none of the first `N`
intervals and in the dyadic interval of a node `σ` with `lh σ < N`, then `σ ⁀ 0` or `σ ⁀ 1` is a
node with `x` in its interval: the half of the interval of `σ` that contains `x` lies in no
interval of index `≤ lh σ`, because `x` is in it. -/
lemma exists_node_succ (c : IntervalSeq 𝔐) {x : ModelReal 𝔐} {N : 𝔐.N}
    (hun : ∀ n < N, ¬c.Covers n x) {σ : 𝔐.N} (hσT : σ ∈ coverTree c) (hm : lh σ + 1 ≤ N)
    (hσx : InDy 1 x (digitVal 1 σ (lh σ)) (lh σ)) :
    ∃ σ' < Exp.exp ⟪lh σ + 1, 1⟫, σ' ∈ coverTree c ∧ lh σ' = lh σ + 1 ∧
      InDy 1 x (digitVal 1 σ' (lh σ + 1)) (lh σ + 1) := by
  have hs := hσT.1.1
  rw [inDy_iff] at hσx
  have hpi : pwInv 1 (lh σ + 1) = pwInv 1 (lh σ) / 2 := by
    rw [pwInv_succ]; norm_num
  have hnc (b : 𝔐.N) (hb : b = 0 ∨ b = 1)
      (hlo : ModelReal.ofQ (dyad 1 (σ ⁀' b) (lh σ + 1)) ≤ x)
      (hhi : x ≤ ModelReal.ofQ (dyad 1 (σ ⁀' b) (lh σ + 1) + pwInv 1 (lh σ + 1))) :
      ∃ σ' < Exp.exp ⟪lh σ + 1, 1⟫, σ' ∈ coverTree c ∧ lh σ' = lh σ + 1 ∧
        InDy 1 x (digitVal 1 σ' (lh σ + 1)) (lh σ + 1) := by
    have hmem : σ ⁀' b ∈ coverTree c :=
      seqCons_mem_coverTree hσT hb fun n hn ↦ not_dyCovered_of_mem (hun n (hn.trans_le hm))
        hlo hhi
    exact ⟨σ ⁀' b, hmem.1.lt_exp (hs.lh_seqCons b).le, hmem,
      hs.lh_seqCons b, (inDy_iff 1 _ _ _).2 ⟨hlo, hhi⟩⟩
  rcases ModelReal.le_total x (ModelReal.ofQ (dyad 1 σ (lh σ) + pwInv 1 (lh σ + 1))) with
    hle | hge
  · refine hnc 0 (.inl rfl) ?_ ?_ <;> rw [dyad_seqCons_of_zero hs rfl]
    exacts [hσx.1, hle]
  · refine hnc 1 (.inr rfl) ?_ ?_ <;> rw [dyad_seqCons_of_one hs rfl]
    · simpa using hge
    · have : dyad 1 σ (lh σ) + QCode.ofV 1 * pwInv 1 (lh σ + 1) + pwInv 1 (lh σ + 1) =
          dyad 1 σ (lh σ) + pwInv 1 (lh σ) := by
        rw [hpi, map_one]
        ring
      rw [this]
      exact hσx.2

/-- **Nodes from an uncovered point**: if the real `x ∈ [0, 1]` lies in none of the first `N`
intervals, the tree has a node of every length `m ≤ N`, with `x` in its dyadic interval. By
`Π⁰₁` induction on `m`: `x` is in the left or the right half of the interval of the node `σ` of
length `m`, and `σ` followed by `0` or `1` is a node, since the interval of `σ ⁀ b` is in no
interval of index `≤ m`, because `x` is in it. -/
lemma exists_node_of_uncovered (c : IntervalSeq 𝔐) {x : ModelReal 𝔐} (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    {N : 𝔐.N} (hun : ∀ n < N, ¬c.Covers n x) (m : 𝔐.N) :
    m ≤ N → ∃ σ < Exp.exp ⟪m, 1⟫, σ ∈ coverTree c ∧ lh σ = m ∧ InDy 1 x (digitVal 1 σ m) m := by
  have := Model.DefinableFn.of_mem_funs x.mem_funs
  have := coverTree_mem c
  refine RCA₀.pi01_induction (P := fun m ↦ m ≤ N → ∃ σ < Exp.exp ⟪m, 1⟫, σ ∈ coverTree c ∧
    lh σ = m ∧ InDy 1 x (digitVal 1 σ m) m) (fun _ ↦ ⟨∅, ?_, ?_, lh_empty, ?_⟩)
    (fun m ih hm ↦ ?_) m
  · exact exp_pos _
  · refine ⟨⟨seq_empty, fun i hi ↦ absurd hi (by simp)⟩, fun j hj n hn ↦ ?_⟩
    rw [lh_empty] at hj
    exact absurd (hn.trans_le hj) (not_neg n)
  · have h0 : pwInv 1 (0 : 𝔐.N) = 1 := by simp [pwInv]
    rw [inDy_iff, dyad_zero, h0, zero_add]
    exact ⟨hx₀, hx₁⟩
  · obtain ⟨σ, hσlt, hσT, hσl, hσx⟩ := ih (le_self_add.trans hm)
    subst hσl
    exact exists_node_succ c hun hσT hm hσx

/-- **`WKL` proves the Heine–Borel covering lemma for `[0, 1]`** ([Simpson2009], Lemma IV.1.1, for
rational endpoints). The tree of the cover has no path (`not_exists_isFunPath_coverTree`), so by
`WKL` it is finite, with no node of some length `N`; the first `N` intervals cover `[0, 1]`, since a
point `x` outside them gives nodes of every length `≤ N` (`exists_node_of_uncovered`). -/
theorem heineBorel_of_wkl (h : WKL 𝔐) : HeineBorel 𝔐 := by
  intro c hcov
  have hT := isBinaryTree_coverTree c
  have hnf : ¬IsInfinite (coverTree c) := fun hinf ↦
    not_exists_isFunPath_coverTree c hcov ((wkl_iff_wklFun.1 h) _ (coverTree_mem c) hT hinf)
  obtain ⟨N, hN⟩ : ∃ N, ∀ σ ∈ coverTree c, lh σ ≠ N := by
    by_contra hc
    push Not at hc
    exact hnf (hT.isInfinite_iff.2 hc)
  refine ⟨N, fun x hx₀ hx₁ ↦ ?_⟩
  by_contra hno
  push Not at hno
  obtain ⟨σ, -, hσT, hσl, -⟩ := exists_node_of_uncovered c hx₀ hx₁ hno N le_rfl
  exact hN σ hσT hσl

/-! ### The Heine–Borel covering lemma proves `WKL`

The Cantor set `C ⊆ [0, 1]` of the numbers `∑ 2 b_i 3⁻⁽ⁱ⁺¹⁾` with `b ∈ 2^ℕ`: the sequence
`σ` of length `m` gives the interval `C_σ = [c_σ, c_σ + 3⁻ᵐ]`, `c_σ = dyad 2 σ m`, with the
open middle third `(c_σ + 3⁻⁽ᵐ⁺¹⁾, c_σ + 2 · 3⁻⁽ᵐ⁺¹⁾)` removed. -/

section Cantor

/-- The code of the left end `c_σ + 3⁻⁽ᵐ⁺¹⁾` of the middle third of `C_σ`, `m = |σ|`. -/
noncomputable def midLo (σ : 𝔐.N) : 𝔐.N :=
  qFrac (3 * digitVal 2 σ (lh σ) + 1) (3 * pw 2 (lh σ))

/-- The code of the right end `c_σ + 2 · 3⁻⁽ᵐ⁺¹⁾` of the middle third of `C_σ`. -/
noncomputable def midHi (σ : 𝔐.N) : 𝔐.N :=
  qFrac (3 * digitVal 2 σ (lh σ) + 2) (3 * pw 2 (lh σ))

/-- The code of the left end `c_σ - 3⁻ᵐ / 2` of the interval around `C_σ`. -/
noncomputable def enlLo (σ : 𝔐.N) : 𝔐.N :=
  qSub (qFrac (digitVal 2 σ (lh σ)) (pw 2 (lh σ))) (qFrac 1 (2 * pw 2 (lh σ)))

/-- The code of the right end `c_σ + 3⁻ᵐ + 3⁻ᵐ / 2` of the interval around `C_σ`. -/
noncomputable def enlHi (σ : 𝔐.N) : 𝔐.N :=
  qAdd (qFrac (digitVal 2 σ (lh σ) + 1) (pw 2 (lh σ))) (qFrac 1 (2 * pw 2 (lh σ)))

/-- `midLo σ` is a rational code. -/
lemma qValid_midLo (σ : 𝔐.N) : qValid (midLo σ) := qValid_qFrac (mul_pos (by simp) (pw_pos _ _))

/-- `midHi σ` is a rational code. -/
lemma qValid_midHi (σ : 𝔐.N) : qValid (midHi σ) := qValid_qFrac (mul_pos (by simp) (pw_pos _ _))

/-- `enlLo σ` is a rational code. -/
lemma qValid_enlLo (σ : 𝔐.N) : qValid (enlLo σ) :=
  qValid_qSub (qValid_qFrac (pw_pos _ _)) (qValid_qFrac (mul_pos (by simp) (pw_pos _ _)))

/-- `enlHi σ` is a rational code. -/
lemma qValid_enlHi (σ : 𝔐.N) : qValid (enlHi σ) :=
  qValid_qAdd (qValid_qFrac (pw_pos _ _)) (qValid_qFrac (mul_pos (by simp) (pw_pos _ _)))

/-- The rational of `midLo σ`. -/
lemma mk_midLo (σ : 𝔐.N) :
    QCode.mk (midLo σ) (qValid_midLo σ) = dyad 2 σ (lh σ) + pwInv 2 (lh σ) / 3 := by
  have hp := pwQ_pos 2 (lh σ)
  unfold midLo
  rw [mk_qFrac (mul_pos (by simp) (pw_pos _ _)), dyad, pwInv]
  simp only [map_add, map_mul, map_one, map_ofNat]
  field_simp

/-- The rational of `midHi σ`. -/
lemma mk_midHi (σ : 𝔐.N) :
    QCode.mk (midHi σ) (qValid_midHi σ) = dyad 2 σ (lh σ) + 2 * pwInv 2 (lh σ) / 3 := by
  have hp := pwQ_pos 2 (lh σ)
  unfold midHi
  rw [mk_qFrac (mul_pos (by simp) (pw_pos _ _)), dyad, pwInv]
  simp only [map_add, map_mul, map_ofNat]
  field_simp

/-- The rational of `enlLo σ`. -/
lemma mk_enlLo (σ : 𝔐.N) :
    QCode.mk (enlLo σ) (qValid_enlLo σ) = dyad 2 σ (lh σ) - pwInv 2 (lh σ) / 2 := by
  have hp := pwQ_pos 2 (lh σ)
  unfold enlLo
  rw [QCode.mk_qSub (qValid_qFrac (pw_pos _ _)) (qValid_qFrac (mul_pos (by simp) (pw_pos _ _))),
    mk_qFrac (pw_pos _ _), mk_qFrac (mul_pos (by simp) (pw_pos _ _)), dyad, pwInv]
  simp only [map_mul, map_one, map_ofNat]
  field_simp

/-- The rational of `enlHi σ`. -/
lemma mk_enlHi (σ : 𝔐.N) :
    QCode.mk (enlHi σ) (qValid_enlHi σ) =
      dyad 2 σ (lh σ) + pwInv 2 (lh σ) + pwInv 2 (lh σ) / 2 := by
  have hp := pwQ_pos 2 (lh σ)
  unfold enlHi
  rw [QCode.mk_qAdd (qValid_qFrac (pw_pos _ _)) (qValid_qFrac (mul_pos (by simp) (pw_pos _ _))),
    mk_qFrac (pw_pos _ _), mk_qFrac (mul_pos (by simp) (pw_pos _ _)), dyad, pwInv]
  simp only [map_add, map_mul, map_one, map_ofNat]
  field_simp

open Classical in
/-- The `n`-th interval of the cover of `[0, 1]` built from a set `T` of sequences: for
`n = ⟪σ, 0⟫` with `σ` a binary sequence, the open middle third of `C_σ`; for `n = ⟪σ, 1⟫` with
`σ` a binary sequence outside `T`, an open interval around `C_σ`; the empty interval `(0, 0)`
otherwise. The second code is the right end, the first the left end. -/
noncomputable def cantorSeq (T : Set 𝔐.N) (n : 𝔐.N) : 𝔐.N :=
  ⟪if IsBinarySeq (π₁ n) ∧ π₂ n = 0 then midLo (π₁ n)
    else if IsBinarySeq (π₁ n) ∧ π₂ n = 1 ∧ π₁ n ∉ T then enlLo (π₁ n) else qFrac 0 1,
   if IsBinarySeq (π₁ n) ∧ π₂ n = 0 then midHi (π₁ n)
    else if IsBinarySeq (π₁ n) ∧ π₂ n = 1 ∧ π₁ n ∉ T then enlHi (π₁ n) else qFrac 0 1⟫

/-- `cantorSeq T` is a function of the model. -/
lemma cantorSeq_mem_funs {T : Set 𝔐.N} (hT : T ∈ 𝔐.sets) : cantorSeq T ∈ 𝔐.funs := by
  unfold cantorSeq midLo midHi enlLo enlHi IsBinarySeq
  exact RCA₀.fun_mem

/-- Both endpoints coded by `cantorSeq T n` are rational codes. -/
lemma qValid_cantorSeq (T : Set 𝔐.N) (n : 𝔐.N) :
    qValid (π₁ (cantorSeq T n)) ∧ qValid (π₂ (cantorSeq T n)) := by
  unfold cantorSeq
  rw [pi₁_pair, pi₂_pair]
  constructor
  · by_cases h₁ : IsBinarySeq (π₁ n) ∧ π₂ n = 0
    · simp only [h₁]
      exact qValid_midLo _
    · simp only [h₁, ↓reduceIte]
      by_cases h₂ : IsBinarySeq (π₁ n) ∧ π₂ n = 1 ∧ π₁ n ∉ T
      · simp only [h₂]
        exact qValid_enlLo _
      · simp only [h₂, ↓reduceIte]
        exact qValid_qFrac one_pos
  · by_cases h₁ : IsBinarySeq (π₁ n) ∧ π₂ n = 0
    · simp only [h₁]
      exact qValid_midHi _
    · simp only [h₁, ↓reduceIte]
      by_cases h₂ : IsBinarySeq (π₁ n) ∧ π₂ n = 1 ∧ π₁ n ∉ T
      · simp only [h₂]
        exact qValid_enlHi _
      · simp only [h₂, ↓reduceIte]
        exact qValid_qFrac one_pos

/-- The cover of `[0, 1]` built from a set `T` of the model. -/
noncomputable def cantorCover (T : Set 𝔐.N) (hT : T ∈ 𝔐.sets) : IntervalSeq 𝔐 where
  seq := cantorSeq T
  valid := qValid_cantorSeq T
  mem_funs := cantorSeq_mem_funs hT

variable {T : Set 𝔐.N} {hT : T ∈ 𝔐.sets} {σ : 𝔐.N}

private lemma mk_congr {x y : 𝔐.N} (h : x = y) (hx : qValid x) (hy : qValid y) :
    QCode.mk x hx = QCode.mk y hy := by
  subst h
  rfl

/-- For `σ` binary, the interval `⟪σ, 0⟫` of the cover has left end `midLo σ`. -/
lemma cantorCover_left_mid (hσ : IsBinarySeq σ) :
    (cantorCover T hT).left ⟪σ, 0⟫ = dyad 2 σ (lh σ) + pwInv 2 (lh σ) / 3 := by
  rw [← mk_midLo]
  refine mk_congr ?_ _ _
  simp [cantorCover, cantorSeq, hσ]

/-- For `σ` binary, the interval `⟪σ, 0⟫` of the cover has right end `midHi σ`. -/
lemma cantorCover_right_mid (hσ : IsBinarySeq σ) :
    (cantorCover T hT).right ⟪σ, 0⟫ = dyad 2 σ (lh σ) + 2 * pwInv 2 (lh σ) / 3 := by
  rw [← mk_midHi]
  refine mk_congr ?_ _ _
  simp [cantorCover, cantorSeq, hσ]

/-- For `σ` binary and not in `T`, the interval `⟪σ, 1⟫` has left end `enlLo σ`. -/
lemma cantorCover_left_enl (hσ : IsBinarySeq σ) (hnT : σ ∉ T) :
    (cantorCover T hT).left ⟪σ, 1⟫ = dyad 2 σ (lh σ) - pwInv 2 (lh σ) / 2 := by
  rw [← mk_enlLo]
  refine mk_congr ?_ _ _
  simp [cantorCover, cantorSeq, hσ, hnT]

/-- For `σ` binary and not in `T`, the interval `⟪σ, 1⟫` has right end `enlHi σ`. -/
lemma cantorCover_right_enl (hσ : IsBinarySeq σ) (hnT : σ ∉ T) :
    (cantorCover T hT).right ⟪σ, 1⟫ = dyad 2 σ (lh σ) + pwInv 2 (lh σ) + pwInv 2 (lh σ) / 2 := by
  rw [← mk_enlHi]
  refine mk_congr ?_ _ _
  simp [cantorCover, cantorSeq, hσ, hnT]

/-- All other intervals of the cover are the empty interval `(0, 0)`. -/
lemma cantorCover_empty {e : 𝔐.N} (h₁ : ¬(IsBinarySeq σ ∧ e = 0))
    (h₂ : ¬(IsBinarySeq σ ∧ e = 1 ∧ σ ∉ T)) :
    (cantorCover T hT).left ⟪σ, e⟫ = 0 ∧ (cantorCover T hT).right ⟪σ, e⟫ = 0 := by
  have h0 : QCode.mk (qFrac 0 1) (qValid_qFrac one_pos) = (0 : QCode 𝔐.N) := by
    rw [mk_qFrac one_pos]; simp
  constructor
  · rw [← h0]
    refine mk_congr ?_ _ _
    simp [cantorCover, cantorSeq, h₁, h₂]
  · rw [← h0]
    refine mk_congr ?_ _ _
    simp [cantorCover, cantorSeq, h₁, h₂]

/-- `3⁻⁽ʲ⁺¹⁾ = 3⁻ʲ / 3`. -/
lemma pwInv_two_succ (j : 𝔐.N) : pwInv 2 (j + 1) = pwInv 2 j / 3 := by
  rw [pwInv_succ, map_ofNat]
  norm_num

/-- **No finite subcover**: a node `σ` of the tree `T`, of length more than `2 n`, has its Cantor
point `c_σ = dyad 2 σ |σ|` outside the `n`-th interval of the cover built from `T`.

For the middle third of `ρ` (with `|ρ| < |σ|`): if `σ` extends `ρ`, then `c_σ` is in the lower or
the upper `C_(ρ b)`, outside the middle third. Otherwise `σ ↾ |ρ|` and `ρ` differ and
`C_(σ ↾ |ρ|)` is disjoint from the hull of `C_ρ`. For the interval around `C_ρ`, `ρ ∉ T`, so `ρ`
is not an initial segment of `σ ∈ T`, and the second case applies. -/
lemma not_covers_cantorCover (hbin : IsBinaryTree T) (hσ : σ ∈ T) {n : 𝔐.N}
    (hn : 2 * n < lh σ) : ¬(cantorCover T hT).Covers n (ModelReal.ofQ (dyad 2 σ (lh σ))) := by
  have hσb : Digits01 σ (lh σ) := (hbin.isBinarySeq hσ).2
  obtain ⟨ρ, e, rfl⟩ : ∃ ρ e, n = ⟪ρ, e⟫ := ⟨π₁ n, π₂ n, (pair_unpair n).symm⟩
  have hρL : lh ρ < lh σ := by
    have h2 : 2 * ρ ≤ 2 * ⟪ρ, e⟫ := by have := le_pair_left ρ e; gcongr
    exact lt_of_le_of_lt (lh_bound ρ) (lt_of_le_of_lt h2 hn)
  have ht := pwInv_pos 2 (lh ρ)
  have ht3 := pwInv_two_succ (lh ρ)
  have h2 : QCode.ofV (2 : 𝔐.N) = 2 := map_ofNat _ 2
  rintro ⟨h₁, h₂⟩
  rw [ModelReal.ofQ_lt_ofQ] at h₁ h₂
  by_cases hA : IsBinarySeq ρ ∧ e = 0
  · obtain ⟨hρb, rfl⟩ := hA
    rw [cantorCover_left_mid hρb] at h₁
    rw [cantorCover_right_mid hρb] at h₂
    by_cases hag : ∀ i < lh ρ, znth ρ i = znth σ i
    · rw [dyad_congr hag] at h₁ h₂
      rcases dyad_cases (d := 2) hσb hρL with h | h <;> rw [ht3] at h <;> (try rw [h2] at h) <;>
        linarith
    · push Not at hag
      obtain ⟨i, hi, hne⟩ := hag
      rcases dyad_apart (d := 2) le_rfl hσb hρb.2 hρL.le ⟨i, hi, hne.symm⟩ with h | h <;>
        (try rw [h2] at h) <;> linarith
  by_cases hB : IsBinarySeq ρ ∧ e = 1 ∧ ρ ∉ T
  · obtain ⟨hρb, rfl, hρT⟩ := hB
    rw [cantorCover_left_enl hρb hρT] at h₁
    rw [cantorCover_right_enl hρb hρT] at h₂
    have hag : ¬∀ i < lh ρ, znth ρ i = znth σ i := fun hag ↦ hρT
      (hbin.mem_of_subset hσ hρb.1 ((hρb.1.subset_iff (hbin.seq hσ)).2 ⟨hρL.le, hag⟩))
    push Not at hag
    obtain ⟨i, hi, hne⟩ := hag
    rcases dyad_apart (d := 2) le_rfl hσb hρb.2 hρL.le ⟨i, hi, hne.symm⟩ with h | h <;>
      (try rw [h2] at h) <;> linarith
  obtain ⟨h0, h0'⟩ := cantorCover_empty (T := T) (hT := hT) hA hB
  rw [h0] at h₁
  rw [h0'] at h₂
  exact lt_asymm h₁ h₂

/-! #### Points of `[0, 1]` outside the middle thirds

A real `x ∈ [0, 1]` outside every open middle third is in `C_σ` for a unique `σ` of each length,
and these `σ` are the initial segments of a function `p` of the model: whether `x` is in the lower
or the upper part of `C_σ` is `Σ⁰₁` both ways (`x < c_σ + 2 · 3⁻⁽ᵐ⁺¹⁾` or `x > c_σ + 3⁻⁽ᵐ⁺¹⁾`). -/

/-- `x` is above the left end of the middle third of `C_σ`, at the level of codes. -/
def AboveMid (x : ModelReal 𝔐) (σ : 𝔐.N) : Prop :=
  ∃ m, qLt (qAdd (midLo σ) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (x.seq m)

/-- `x` is below the right end of the middle third of `C_σ`, at the level of codes. -/
def BelowMid (x : ModelReal 𝔐) (σ : 𝔐.N) : Prop :=
  ∃ m, qLt (qAdd (x.seq m) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (midHi σ)

/-- `AboveMid` unfolded: `x` is above the left end of the middle third of `C_σ`. -/
lemma aboveMid_iff (x : ModelReal 𝔐) (σ : 𝔐.N) :
    AboveMid x σ ↔ ModelReal.ofQ (dyad 2 σ (lh σ) + pwInv 2 (lh σ) / 3) < x := by
  rw [← mk_midLo σ, ModelReal.ofQ_mk_lt_iff_code (qValid_midLo σ)]
  rfl

/-- `BelowMid` unfolded: `x` is below the right end of the middle third of `C_σ`. -/
lemma belowMid_iff (x : ModelReal 𝔐) (σ : 𝔐.N) :
    BelowMid x σ ↔ x < ModelReal.ofQ (dyad 2 σ (lh σ) + 2 * pwInv 2 (lh σ) / 3) := by
  rw [← mk_midHi σ, ModelReal.lt_ofQ_mk_iff_code (qValid_midHi σ)]
  rfl

open Classical in
/-- The next digit of the path through `x`: `1` if `x` is above the left end of the middle third of
the current interval `C_σ`, `0` otherwise. -/
noncomputable def pathBit (x : ModelReal 𝔐) (σ : 𝔐.N) : 𝔐.N :=
  if IsBinarySeq σ ∧ AboveMid x σ then 1 else 0

/-- The digit `pathBit x σ` is `0` or `1`. -/
lemma pathBit_le_one (x : ModelReal 𝔐) (σ : 𝔐.N) : pathBit x σ = 0 ∨ pathBit x σ = 1 := by
  unfold pathBit
  split_ifs <;> simp

/-- If `x` is in no middle third, then the next digit is a definable function of the current
sequence: `x` is either below the right end or above the left end of the middle third, so both
cases are `Σ⁰₁`. -/
lemma pathBit_definableFn (x : ModelReal 𝔐)
    (hx : ∀ σ, IsBinarySeq σ → ¬(AboveMid x σ ∧ BelowMid x σ)) :
    Model.DefinableFn (k := 1) fun v ↦ pathBit x (v 0) := by
  have := Model.DefinableFn.of_mem_funs x.mem_funs
  have h : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 2 → 𝔐.N ↦
      (IsBinarySeq (v 1) ∧ AboveMid x (v 1) ∧ v 0 = 1) ∨
        ((¬IsBinarySeq (v 1) ∨ BelowMid x (v 1)) ∧ v 0 = 0) := by
    unfold AboveMid BelowMid midLo midHi IsBinarySeq
    rm_definability
  refine h.of_iff fun v ↦ ?_
  have hlt : ∀ σ, IsBinarySeq σ → ¬AboveMid x σ → BelowMid x σ := fun σ _ h ↦ by
    rw [aboveMid_iff, ← ModelReal.le_def] at h
    rw [belowMid_iff]
    refine ModelReal.lt_of_le_of_lt h (ModelReal.ofQ_lt_ofQ.2 ?_)
    have := pwInv_pos 2 (lh σ)
    linarith
  change _ ↔ v 0 = pathBit x (v 1)
  unfold pathBit
  split_ifs with hc
  · constructor
    · rintro (⟨_, _, h⟩ | ⟨h, _⟩)
      · exact h
      · rcases h with h | h
        · exact absurd hc.1 h
        · exact absurd ⟨hc.2, h⟩ (hx _ hc.1)
    · exact fun h ↦ Or.inl ⟨hc.1, hc.2, h⟩
  · constructor
    · rintro (⟨hb, ha, _⟩ | ⟨_, h⟩)
      · exact absurd ⟨hb, ha⟩ hc
      · exact h
    · refine fun h ↦ Or.inr ⟨?_, h⟩
      by_cases hs : IsBinarySeq (v 1)
      · exact Or.inr (hlt _ hs fun ha ↦ hc ⟨hs, ha⟩)
      · exact Or.inl hs

/-- **One step of the path through `x`**: if `x` is in the Cantor interval `C_σ` of a binary
sequence `σ` but not in its middle third, then `x` is in `C_(σ ⁀ b)` for `b = pathBit x σ`: the
right third if `x` is above the left end of the middle third, the left third otherwise. -/
lemma inDy_seqCons_pathBit (x : ModelReal 𝔐) {σ : 𝔐.N} (hbn : IsBinarySeq σ)
    (hmid : ¬(AboveMid x σ ∧ BelowMid x σ)) (ih : InDy 2 x (digitVal 2 σ (lh σ)) (lh σ)) :
    InDy 2 x (digitVal 2 (σ ⁀' pathBit x σ) (lh σ + 1)) (lh σ + 1) := by
  have hs := hbn.1
  rw [inDy_iff] at ih
  rw [inDy_iff]
  have hpi := pwInv_two_succ (lh σ)
  have h2 : QCode.ofV (2 : 𝔐.N) = 2 := map_ofNat _ 2
  by_cases hc : IsBinarySeq σ ∧ AboveMid x σ
  · have hb : pathBit x σ = 1 := by simp [pathBit, hc]
    rw [hb, dyad_seqCons_of_one hs rfl, hpi, h2]
    have hbl : ¬BelowMid x σ := fun h ↦ hmid ⟨hc.2, h⟩
    rw [belowMid_iff, ← ModelReal.le_def] at hbl
    have e₁ : dyad 2 σ (lh σ) + 2 * (pwInv 2 (lh σ) / 3) =
        dyad 2 σ (lh σ) + 2 * pwInv 2 (lh σ) / 3 := by ring
    have e₂ : dyad 2 σ (lh σ) + 2 * pwInv 2 (lh σ) / 3 + pwInv 2 (lh σ) / 3 =
        dyad 2 σ (lh σ) + pwInv 2 (lh σ) := by ring
    rw [e₁, e₂]
    exact ⟨hbl, ih.2⟩
  · have hb : pathBit x σ = 0 := by simp [pathBit, hc]
    rw [hb, dyad_seqCons_of_zero hs rfl, hpi]
    have hnc : ¬AboveMid x σ := fun h ↦ hc ⟨hbn, h⟩
    rw [aboveMid_iff, ← ModelReal.le_def] at hnc
    exact ⟨ih.1, hnc⟩

/-- **The path through a point outside the middle thirds**: the initial segments `p n` of the
digits of `x` form a function of the model, built by primitive recursion from `pathBit x`, and `x`
is in `C_(p n)` for every `n`. By `Π⁰₁` induction: if `x` is above the left end of the middle
third of `C_σ`, `σ = p n`, then it is not below the right end, so it is in `C_(σ ⁀ 1)`; otherwise
it is in `C_(σ ⁀ 0)`. -/
lemma exists_path_of_not_mem_mid (x : ModelReal 𝔐) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1)
    (hx : ∀ σ, IsBinarySeq σ → ¬(AboveMid x σ ∧ BelowMid x σ)) :
    ∃ p ∈ 𝔐.funs, (∀ n, IsBinarySeq (p n) ∧ lh (p n) = n) ∧
      (∀ n i, i < n → znth (p n) i = pathBit x (p i)) ∧ ∀ n, InDy 2 x (digitVal 2 (p n) n) n := by
  obtain ⟨p, hp, hp0, hpS, hpl, hpz⟩ := RCA₀.exists_primrecPath (pathBit x)
    (pathBit_definableFn x hx)
  have hbin (n : 𝔐.N) : IsBinarySeq (p n) := ⟨(hpl n).1, fun i hi ↦ by
    rw [hpz n i ((hpl n).2 ▸ hi)]
    exact pathBit_le_one x _⟩
  refine ⟨p, hp, fun n ↦ ⟨hbin n, (hpl n).2⟩, hpz, fun n ↦ ?_⟩
  have := Model.DefinableFn.of_mem_funs x.mem_funs
  have := Model.DefinableFn.of_mem_funs hp
  refine RCA₀.pi01_induction (P := fun n ↦ InDy 2 x (digitVal 2 (p n) n) n) ?_ (fun n ih ↦ ?_) n
  · have h0 : pwInv 2 (0 : 𝔐.N) = 1 := by simp [pwInv]
    rw [hp0, inDy_iff, dyad_zero, h0, zero_add]
    exact ⟨hx₀, hx₁⟩
  · have hbn := hbin n
    have hl := (hpl n).2
    rw [hpS]
    generalize p n = σ at *
    subst hl
    exact inDy_seqCons_pathBit x hbn (hx σ hbn) ih

/-- **The cover covers `[0, 1]`** if `T` has no function path: a real `x ∈ [0, 1]` is in a middle
third or, outside them all, in `C_(p n)` for the initial segments `p n` of a function `p` of the
model, one of which is not in `T`, so `x` is in the interval around `C_(p n)`. -/
theorem cantorCover_covers (hT : T ∈ 𝔐.sets) (hnp : ¬∃ f ∈ 𝔐.funs, IsFunPath T f)
    (x : ModelReal 𝔐) (hx₀ : 0 ≤ x) (hx₁ : x ≤ 1) : ∃ n, (cantorCover T hT).Covers n x := by
  by_cases hm : ∃ σ, IsBinarySeq σ ∧ AboveMid x σ ∧ BelowMid x σ
  · obtain ⟨σ, hσ, ha, hb⟩ := hm
    refine ⟨⟪σ, 0⟫, ?_, ?_⟩
    · rw [cantorCover_left_mid hσ]
      exact (aboveMid_iff x σ).1 ha
    · rw [cantorCover_right_mid hσ]
      exact (belowMid_iff x σ).1 hb
  push Not at hm
  have hx : ∀ σ, IsBinarySeq σ → ¬(AboveMid x σ ∧ BelowMid x σ) := fun σ hσ h ↦
    absurd h.2 (hm σ hσ h.1)
  obtain ⟨p, hp, hbin, hpz, hin⟩ := exists_path_of_not_mem_mid x hx₀ hx₁ hx
  obtain ⟨n, hn⟩ : ∃ n, p n ∉ T := by
    by_contra hc
    push Not at hc
    refine hnp ⟨fun i ↦ pathBit x (p i), ?_, fun n ↦ ⟨p n, hc n, (hbin n).2,
      fun i hi ↦ hpz n i hi⟩⟩
    have := Model.DefinableFn.of_mem_funs hp
    have := pathBit_definableFn x hx
    exact RCA₀.fun_mem
  refine ⟨⟪p n, 1⟫, ?_⟩
  have hl := (hbin n).2
  have ht := pwInv_pos 2 n
  have hin' := (inDy_iff 2 x (p n) n).1 (hin n)
  rw [IntervalSeq.Covers, cantorCover_left_enl (hbin n).1 hn, cantorCover_right_enl (hbin n).1 hn,
    hl]
  exact ⟨ModelReal.lt_of_lt_of_le (ModelReal.ofQ_lt_ofQ.2 (by linarith)) hin'.1,
    ModelReal.lt_of_le_of_lt hin'.2 (ModelReal.ofQ_lt_ofQ.2 (by linarith))⟩

end Cantor

/-- **The Heine–Borel covering lemma proves `WKL`** ([Simpson2009], Theorem IV.1.2). For an infinite
binary tree `T` without path, the intervals of `cantorCover T` cover `[0, 1]`
(`cantorCover_covers`), so finitely many of them, with index `< N`, do. But a node `σ` of `T` of
length `2 N + 1` gives a point `c_σ` of `[0, 1]` in none of them (`not_covers_cantorCover`). -/
theorem wkl_of_heineBorel (h : HeineBorel 𝔐) : WKL 𝔐 := by
  rw [wkl_iff_wklFun]
  intro T hT hbin hinf
  by_contra hnp
  obtain ⟨N, hN⟩ := h (cantorCover T hT) (cantorCover_covers hT hnp)
  obtain ⟨σ, hσ, hl⟩ := hbin.isInfinite_iff.1 hinf (2 * N + 1)
  have hx₀ : (0 : ModelReal 𝔐) ≤ ModelReal.ofQ (dyad 2 σ (lh σ)) :=
    ModelReal.ofQ_le_ofQ.2 (dyad_nonneg 2 σ (lh σ))
  have hx₁ : ModelReal.ofQ (dyad 2 σ (lh σ)) ≤ 1 := by
    refine ModelReal.ofQ_le_ofQ.2 ?_
    have := dyad_add_pwInv_le_one (d := 2) (hbin.isBinarySeq hσ).2 (le_refl (lh σ))
    have := pwInv_pos 2 (lh σ)
    linarith
  obtain ⟨n, hn, hcov⟩ := hN _ hx₀ hx₁
  refine not_covers_cantorCover hbin hσ ?_ hcov
  rw [hl]
  calc 2 * n < 2 * N := by gcongr
    _ < 2 * N + 1 := lt_add_one _

/-- Over `RCA₀`, the Heine–Borel covering lemma for `[0, 1]` is equivalent to Weak König's lemma
([Simpson2009], Theorem IV.1.2, for rational endpoints). -/
theorem heineBorel_iff_wkl : HeineBorel 𝔐 ↔ WKL 𝔐 :=
  ⟨wkl_of_heineBorel, heineBorel_of_wkl⟩

end RCA₀

/-- `WKL₀` is `RCA₀` plus the Heine–Borel covering lemma for `[0, 1]` ([Simpson2009], Theorem
IV.1.2, for rational endpoints). -/
theorem wkl₀_iff_heineBorel (𝔐 : Model.{u}) : WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, HeineBorel 𝔐 := by
  rw [wkl₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.heineBorel_iff_wkl.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.heineBorel_iff_wkl.1 h⟩⟩

end ReverseMath
