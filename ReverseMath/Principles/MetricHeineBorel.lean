module

public import ReverseMath.Metric.Compact
public import ReverseMath.Metric.OpenSet
public import ReverseMath.Principles.FanTheorem
public import ReverseMath.Principles.HeineBorel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Heine–Borel theorem for compact metric spaces

Over [`RCA₀`](##ReverseMath.RCA₀), weak König's lemma ([`WKL`](##ReverseMath.WKL)) is equivalent to
the statement that every sequence of open sets covering a compact metric space has a finite subcover
([Simpson2009], Theorem IV.1.5; [Brown1987]). A space is *compact* if and only if it has a *net*: a
sequence of finite lists of elements of its dense set `A`, one list for every `i`, such that every
point is within `2⁻ⁱ` of an element of the `i`-th list
([`Metric.Compact`](##ReverseMath.Metric.Compact)). The reversal, that the statement proves `WKL`,
needs the statement only for the interval `[0, 1]`.

## Main definitions

* `CompactHeineBorel`: if open sets `U₀, U₁, …` cover a compact space, then so do `U₀, …, U_(N-1)`
  for some `N`.

## Main results

* `RCA₀.compactHeineBorel_iff_wkl`: the equivalence with `WKL` over `RCA₀`.
* `RCA₀.exists_uniform_subcover_of_wkl`: a sequence of covers has a sequence of finite subcovers
  ([Simpson2009], Theorem IV.1.6).
* `wkl₀_iff_compactHeineBorel`: `WKL₀` is `RCA₀` plus `CompactHeineBorel`.

## Implementation notes

* `WKL` proves the theorem by the fan theorem
  ([`Principles.FanTheorem`](##ReverseMath.Principles.FanTheorem)). A point is described by a
  function `f`: the `f i`-th element of the `i`-th list of the net is within `2⁻ⁱ` of the point. The
  lists are finite, so `f` is bounded by a function of the model. Call a finite sequence `σ`
  *marked* if it shows that the elements it chooses from the lists are too far apart to be near one
  point, or that every point near them is in an open set of the cover. Every bounded `f` has a
  marked initial segment. By the fan theorem the sequences of some fixed length `l` already have
  one, so finitely many of the open sets cover the space.
* The reversal turns a sequence of intervals with rational endpoints into open sets of the space
  `[0, 1]` and applies the reversal for such intervals,
  [`RCA₀.wkl_of_heineBorel`](##ReverseMath.RCA₀.wkl_of_heineBorel).

## References

* [Simpson2009], §IV.1
* [Brown1987]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open MetricCode

/-- The Heine–Borel theorem for compact metric spaces: if open sets `U₀, U₁, …` cover a compact
space, then finitely many of them, those with index below some `N`, cover it ([Simpson2009], Theorem
IV.1.5). -/
def CompactHeineBorel (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ X : MetricCode 𝔐, X.IsCompact → ∀ U : OpenSeq X, U.Covers →
    ∃ N, ∀ x : X.Point, ∃ j < N, x ∈ U.row j

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : MetricCode 𝔐}

/-! ### Marked sequences -/

/-- The `k`-th rational approximation of `d(a, b)` shows that `d(a, b) > 2⁻ⁱ + 2⁻ʲ`, at the level of
codes. -/
private def FarCode (X : MetricCode 𝔐) (a b i j k : 𝔐.N) : Prop :=
  qLt (qAdd (qAdd (qInvPow2 i) (qInvPow2 j)) (qInvPow2 k)) (X.distSeq.seq ⟪⟪a, b⟫, k⟫)

/-- The `k`-th rational approximation of `d(a, b)` shows that `d(a, b) + 2⁻ⁱ < r` for the rational
`r` with code `c`, at the level of codes. -/
private def InsideCode (X : MetricCode 𝔐) (a b i c k : 𝔐.N) : Prop :=
  qLt (qAdd (qAdd (X.distSeq.seq ⟪⟪a, b⟫, k⟫) (qInvPow2 i)) (qInvPow2 k)) c

private lemma exists_farCode_iff (a b : X.Dense) (i j : 𝔐.N) :
    (∃ k, FarCode X a b i j k) ↔ RealQuot.ofQ (QCode.twoInvPow i) +
      RealQuot.ofQ (QCode.twoInvPow j) < RealQuot.mk (X.d a b) := by
  have e (k : 𝔐.N) : FarCode X a b i j k ↔ RealQuot.ofQ (QCode.twoInvPow i) +
      RealQuot.ofQ (QCode.twoInvPow j) + RealQuot.ofQ (QCode.twoInvPow k) <
        RealQuot.ofQ ((X.d a b).val k) := by
    rw [← map_add, ← map_add, RealQuot.ofQ_lt_ofQ]
    exact (QCode.mk_lt_mk (hx := qValid_qAdd (qValid_qAdd (qValid_qInvPow2 i) (qValid_qInvPow2 j))
      (qValid_qInvPow2 k)) (hy := (X.d a b).valid k)).symm
  constructor
  · rintro ⟨k, hk⟩
    have h1 := (e k).1 hk
    have h2 := (abs_le.1 (RealQuot.abs_mk_sub_val_le (X.d a b) k)).1
    linarith
  · intro h
    obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (half_pos (sub_pos.2 h))
    have h2 := (abs_le.1 (RealQuot.abs_mk_sub_val_le (X.d a b) k)).2
    exact ⟨k, (e k).2 (by linarith)⟩

private lemma exists_insideCode_iff (a b : X.Dense) (i : 𝔐.N) {c : 𝔐.N} (hc : qValid c) :
    (∃ k, InsideCode X a b i c k) ↔ RealQuot.mk (X.d a b) + RealQuot.ofQ (QCode.twoInvPow i) <
      RealQuot.ofQ (QCode.mk c hc) := by
  have e (k : 𝔐.N) : InsideCode X a b i c k ↔ RealQuot.ofQ ((X.d a b).val k) +
      RealQuot.ofQ (QCode.twoInvPow i) + RealQuot.ofQ (QCode.twoInvPow k) <
        RealQuot.ofQ (QCode.mk c hc) := by
    rw [← map_add, ← map_add, RealQuot.ofQ_lt_ofQ]
    exact (QCode.mk_lt_mk (hx := qValid_qAdd (qValid_qAdd ((X.d a b).valid k) (qValid_qInvPow2 i))
      (qValid_qInvPow2 k)) (hy := hc)).symm
  constructor
  · rintro ⟨k, hk⟩
    have h1 := (e k).1 hk
    have h2 := (abs_le.1 (RealQuot.abs_mk_sub_val_le (X.d a b) k)).2
    linarith
  · intro h
    obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt (half_pos (sub_pos.2 h))
    have h2 := (abs_le.1 (RealQuot.abs_mk_sub_val_le (X.d a b) k)).1
    exact ⟨k, (e k).2 (by linarith)⟩

/-- The pairs `⟪n, σ⟫` such that `σ` is marked for the `n`-th cover, which consists of the balls of
the triples `p` with `⟪n, ⟪j, p⟫⟫ ∈ W` for some `j`. Let `aᵢ` be the element `N.pt (σ i) i` of the
net, for `i < |σ|`. Then `σ` is marked if it shows one of the following:

* `d(aᵢ, aⱼ) > 2⁻ⁱ + 2⁻ʲ` for some `i` and `j`: no point is within `2⁻ⁱ` of `aᵢ` and within `2⁻ʲ`
  of `aⱼ`;
* `d(aᵢ, a) + 2⁻ⁱ < r` for some `i` and some ball `B(a, r)` of the cover: every point within `2⁻ⁱ`
  of `aᵢ` is in this ball.

All witnesses must be below the length of `σ`. This makes the condition decidable, so that the pairs
form a set of the model. -/
private def marked (N : Net X) (W : Set 𝔐.N) : Set 𝔐.N :=
  {s | (∃ i < lh (π₂ s), ∃ j < lh (π₂ s), ∃ k < lh (π₂ s),
      FarCode X (N.seq ⟪znth (π₂ s) i, i⟫) (N.seq ⟪znth (π₂ s) j, j⟫) i j k) ∨
    ∃ e < lh (π₂ s), ∃ i < lh (π₂ s), ∃ k < lh (π₂ s), ⟪π₁ s, e⟫ ∈ W ∧
      π₁ (π₂ (π₂ e)) ∈ X.carrier ∧ qValid (π₂ (π₂ (π₂ e))) ∧
        InsideCode X (N.seq ⟪znth (π₂ s) i, i⟫) (π₁ (π₂ (π₂ e))) i (π₂ (π₂ (π₂ e))) k}

private lemma marked_mem (N : Net X) {W : Set 𝔐.N} (hW : W ∈ 𝔐.sets) : marked N W ∈ 𝔐.sets := by
  have := N.mem_funs
  have := X.distSeq.mem_funs
  have := X.carrier_mem
  unfold marked FarCode InsideCode
  exact setOf_mem

/-- **Every function has a marked initial segment**, if the balls of the `n`-th cover contain every
point. Proof: if two of the elements of the net given by `f` are too far apart, some initial segment
of `f` shows it. Otherwise they determine a point. This point is in a ball of the cover, and some
initial segment of `f` shows it. -/
private lemma exists_marked (N : Net X) {W : Set 𝔐.N} {n : 𝔐.N}
    (hcov : ∀ z : X.Point, ∃ j p, ⟪n, ⟪j, p⟫⟫ ∈ W ∧ InBall z p) {f : 𝔐.N → 𝔐.N}
    (hf : f ∈ 𝔐.funs) :
    ∃ σ : 𝔐.N, Seq σ ∧ (∀ i < lh σ, znth σ i = f i) ∧ ⟪n, σ⟫ ∈ marked N W := by
  have := Model.DefinableFn.of_mem_funs hf
  by_cases h : ∃ i j, RealQuot.ofQ (QCode.twoInvPow i) + RealQuot.ofQ (QCode.twoInvPow j) <
      RealQuot.mk (X.d (N.pt (f i) i) (N.pt (f j) j))
  · obtain ⟨i, j, hij⟩ := h
    obtain ⟨k, hk⟩ := (exists_farCode_iff _ _ i j).2 hij
    obtain ⟨σ, hσ, hl, hz⟩ := exists_seq (f := f) (max (max i j) k + 1)
    have hi : i < lh σ := hl ▸ lt_succ_iff_le.2 ((le_max_left i j).trans (le_max_left _ _))
    have hj : j < lh σ := hl ▸ lt_succ_iff_le.2 ((le_max_right i j).trans (le_max_left _ _))
    have hk' : k < lh σ := hl ▸ lt_succ_iff_le.2 (le_max_right _ _)
    refine ⟨σ, hσ, fun i hi ↦ hz i (hl ▸ hi), .inl ?_⟩
    rw [pi₂_pair]
    exact ⟨i, hi, j, hj, k, hk', by rw [hz i (hl ▸ hi), hz j (hl ▸ hj)]; exact hk⟩
  · push Not at h
    obtain ⟨z, hz⟩ := N.exists_point hf fun i j _ ↦ h i j
    obtain ⟨m, p, hp, ha, hc, hzp⟩ := hcov z
    have hzp' := RealQuot.mk_lt_mk.2 hzp
    obtain ⟨i, hi⟩ := RealQuot.exists_twoInvPow_lt (half_pos (sub_pos.2 hzp'))
    have h1 := mk_d_le_of_dist z (N.pt (f i) i) ⟨_, ha⟩
    have h2 := hz i
    obtain ⟨k, hk⟩ := (exists_insideCode_iff (N.pt (f i) i) ⟨_, ha⟩ i hc).2 (by
      change _ < RealQuot.mk (ModelReal.ofQ _)
      linarith)
    obtain ⟨σ, hσ, hl, hσz⟩ := exists_seq (f := f) (max (max i ⟪m, p⟫) k + 1)
    have hi' : i < lh σ := hl ▸ lt_succ_iff_le.2 ((le_max_left _ _).trans (le_max_left _ _))
    have he : ⟪m, p⟫ < lh σ := hl ▸ lt_succ_iff_le.2 ((le_max_right _ _).trans (le_max_left _ _))
    have hk' : k < lh σ := hl ▸ lt_succ_iff_le.2 (le_max_right _ _)
    refine ⟨σ, hσ, fun i hi ↦ hσz i (hl ▸ hi), .inr ?_⟩
    rw [pi₁_pair, pi₂_pair]
    refine ⟨_, he, i, hi', k, hk', hp, ?_⟩
    rw [pi₂_pair, hσz i (hl ▸ hi')]
    exact ⟨ha, hc, hk⟩

/-- **A marked sequence gives a ball of the cover.** If `σ` is marked and `z` is within `2⁻ⁱ` of the
`i`-th element of the net given by `σ`, for all `i < |σ|`, then `z` is in the ball of a triple `p`
with `⟪n, ⟪j, p⟫⟫ ∈ W` for some `j < |σ|`. -/
private lemma exists_inBall_of_marked (N : Net X) {W : Set 𝔐.N} {n σ : 𝔐.N} {z : X.Point}
    (hσ : ⟪n, σ⟫ ∈ marked N W) (hz : ∀ i < lh σ, RealQuot.mk (z.dist (N.pt (znth σ i) i)) ≤
      RealQuot.ofQ (QCode.twoInvPow i)) : ∃ j < lh σ, ∃ p, ⟪n, ⟪j, p⟫⟫ ∈ W ∧ InBall z p := by
  rcases hσ with ⟨i, hi, j, hj, k, -, hk⟩ | ⟨e, he, i, hi, k, -, heW, ha, hc, hk⟩
  · simp only [pi₂_pair] at hi hj hk
    have h1 := (exists_farCode_iff (N.pt (znth σ i) i) (N.pt (znth σ j) j) i j).1 ⟨k, hk⟩
    have h2 := mk_d_le_of_dist z (N.pt (znth σ i) i) (N.pt (znth σ j) j)
    linarith [hz i hi, hz j hj]
  · simp only [pi₁_pair, pi₂_pair] at he hi heW hk
    have h1 := (exists_insideCode_iff (N.pt (znth σ i) i) ⟨_, ha⟩ i hc).1 ⟨k, hk⟩
    have h2 := mk_dist_triangle z (N.pt (znth σ i) i) (ofDense ⟨_, ha⟩)
    rw [mk_dist_ofDense] at h2
    refine ⟨π₁ e, (pi₁_le_self e).trans_lt he, π₂ e, by rwa [pair_unpair], ha, hc,
      RealQuot.mk_lt_mk.1 ?_⟩
    change _ < RealQuot.ofQ _
    linarith [hz i hi]

/-! ### Weak König's lemma proves the theorem -/

/-- **A sequence of covers has a sequence of finite subcovers** ([Simpson2009], Theorem IV.1.6). Let
`W` be a set of the model that codes a sequence of covers of the compact space `X`: if
`⟪n, ⟪j, p⟫⟫ ∈ W`, the ball of the triple `p` is part of the `j`-th open set of the `n`-th cover. By
`WKL`, a function `l` of the model bounds the indices `j` that are needed: for every `n`, the open
sets with index `j < l n` of the `n`-th cover already cover the space.

Proof: let `l` be the function of the fan theorem for the marked sequences. A point `z` has a
sequence `τ` of length `l n` that chooses elements of the net near `z`. A marked initial segment of
`τ` gives a ball of the cover that contains `z`. -/
theorem exists_uniform_subcover_of_wkl (hW : WKL 𝔐) (hX : X.IsCompact) {W : Set 𝔐.N}
    (hWs : W ∈ 𝔐.sets) (hcov : ∀ n, ∀ z : X.Point, ∃ j p, ⟪n, ⟪j, p⟫⟫ ∈ W ∧ InBall z p) :
    ∃ l ∈ 𝔐.funs, ∀ n, ∀ z : X.Point, ∃ j < l n, ∃ p, ⟪n, ⟪j, p⟫⟫ ∈ W ∧ InBall z p := by
  obtain ⟨N⟩ := hX.exists_net
  obtain ⟨l, hl, h⟩ := exists_uniform_bar_of_wkl hW N.bound_mem_funs (marked_mem N hWs)
    fun n f hf _ ↦ exists_marked N (hcov n) hf
  refine ⟨l, hl, fun n z ↦ ?_⟩
  -- a sequence `τ` of elements of the net near `z`
  obtain ⟨f, hf, hfz⟩ := N.exists_codes (PointSeq.const z)
  have := Model.DefinableFn.of_mem_funs hf
  obtain ⟨τ, hτ, hlτ, hτz⟩ := exists_seq (f := fun i ↦ f ⟪0, i⟫) (l n)
  obtain ⟨σ, hσ, hsub, hσS⟩ := h n τ hτ hlτ fun i hi ↦ by
    rw [hτz i (hlτ ▸ hi)]
    exact (hfz 0 i).1
  obtain ⟨hlσ, hσz⟩ := (hσ.subset_iff hτ).1 hsub
  rw [hlτ] at hlσ
  obtain ⟨j, hj, p, hp⟩ := exists_inBall_of_marked N hσS (z := z) fun i hi ↦ by
    rw [hσz i hi, hτz i (hi.trans_le hlσ)]
    simpa using (hfz 0 i).2.le
  exact ⟨j, hj.trans_le hlσ, p, hp⟩

/-- **`WKL` proves the Heine–Borel theorem for compact metric spaces** ([Simpson2009], Theorem
IV.1.5). -/
theorem compactHeineBorel_of_wkl (hW : WKL 𝔐) : CompactHeineBorel 𝔐 := by
  intro X hX U hU
  have := U.code_mem
  have hWs : {s | π₂ s ∈ U.code} ∈ 𝔐.sets := setOf_mem
  obtain ⟨l, -, h⟩ := exists_uniform_subcover_of_wkl hW hX hWs fun n z ↦ by
    obtain ⟨j, hj⟩ := hU z
    obtain ⟨p, hp, hz⟩ := OpenSeq.mem_row_iff.1 hj
    exact ⟨j, p, by simpa using hp, hz⟩
  refine ⟨l 0, fun z ↦ ?_⟩
  obtain ⟨j, hj, p, hp, hz⟩ := h 0 z
  exact ⟨j, hj, OpenSeq.mem_row_iff.2 ⟨p, by simpa using hp, hz⟩⟩

/-! ### The theorem for `[0, 1]` proves weak König's lemma -/

/-- The open sets `(aⱼ, bⱼ) ∩ [0, 1]` of a sequence of intervals with rational endpoints: the set
with index `j` consists of the balls `B(e, r)` with `aⱼ ≤ e - r` and `e + r ≤ bⱼ`. -/
noncomputable def intervalOpenSeq (c : IntervalSeq 𝔐) : OpenSeq (unitInterval 𝔐) where
  code := {s | π₁ (π₂ (π₂ s)) ∈ (unitInterval 𝔐).carrier ∧ qValid (π₂ (π₂ (π₂ s))) ∧
    qLe (π₁ (c.seq (π₁ s))) (qSub (π₁ (π₂ (π₂ s))) (π₂ (π₂ (π₂ s)))) ∧
    qLe (qAdd (π₁ (π₂ (π₂ s))) (π₂ (π₂ (π₂ s)))) (π₂ (c.seq (π₁ s)))}
  code_mem := by
    have := c.mem_funs
    have := (unitInterval 𝔐).carrier_mem
    exact setOf_mem

/-- The `j`-th set of `intervalOpenSeq c` consists of the points in the `j`-th interval. -/
lemma mem_intervalOpenSeq_iff (c : IntervalSeq 𝔐) (x : (unitInterval 𝔐).Point) (j : 𝔐.N) :
    x ∈ (intervalOpenSeq c).row j ↔ c.Covers j (intervalReal x) := by
  have hcode (n : 𝔐.N) (a : (unitInterval 𝔐).Dense) (r : 𝔐.N) (hr : qValid r) :
      ⟪j, ⟪n, ⟪(a : 𝔐.N), r⟫⟫⟫ ∈ (intervalOpenSeq c).code ↔
        c.left j ≤ intervalRat a - QCode.mk r hr ∧
          intervalRat a + QCode.mk r hr ≤ c.right j := by
    have ha : qValid (a : 𝔐.N) := a.2.1
    rw [intervalRat, ← QCode.mk_qSub ha hr, ← QCode.mk_qAdd ha hr, IntervalSeq.left,
      IntervalSeq.right, QCode.mk_le_mk, QCode.mk_le_mk]
    simp only [intervalOpenSeq, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair]
    exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨a.2, hr, h⟩⟩
  rw [IntervalSeq.Covers, ← RealQuot.mk_lt_mk, ← RealQuot.mk_lt_mk]
  change _ ↔ RealQuot.ofQ _ < _ ∧ _ < RealQuot.ofQ _
  constructor
  · rintro ⟨a, r, ⟨-, n, e, he, hp, rfl⟩, hx⟩
    obtain ⟨h1, h2⟩ := (hcode n a e he).1 hp
    have h3 := RealQuot.mk_lt_mk.2 hx
    change _ < RealQuot.ofQ _ at h3
    rw [mk_dist_interval, mk_intervalReal_ofDense, abs_lt] at h3
    have h1' := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 h1
    have h2' := RealQuot.ofQ_le_ofQ (𝔐 := 𝔐) |>.2 h2
    rw [map_sub] at h1'
    rw [map_add] at h2'
    constructor <;> linarith [h3.1, h3.2]
  · rintro ⟨h1, h2⟩
    -- a ball of radius `2⁻ᵏ` around the `(k + 1)`-th term of `x`, for large `k`
    obtain ⟨k, hk⟩ := RealQuot.exists_twoInvPow_lt
      (half_pos (lt_min (sub_pos.2 h1) (sub_pos.2 h2)))
    have hk1 := hk.trans_le (div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two)
    have hk2 := hk.trans_le (div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two)
    have hs := RealQuot.ofQ_twoInvPow_succ (𝔐 := 𝔐) k
    have hpos := RealQuot.ofQ_twoInvPow_pos (𝔐 := 𝔐) k
    have hx := mk_dist_term_le x (k + 1)
    have hx' := hx
    rw [mk_dist_interval, mk_intervalReal_ofDense, abs_le] at hx'
    refine ⟨x.term (k + 1), QCode.twoInvPow k, ⟨QCode.twoInvPow_pos k, 0, qInvPow2 k,
      qValid_qInvPow2 k, ?_, rfl⟩, RealQuot.mk_lt_mk.1 ?_⟩
    · refine OpenSeq.mem_row_code.2 ((hcode 0 _ _ (qValid_qInvPow2 k)).2 ⟨?_, ?_⟩)
      · rw [← RealQuot.ofQ_le_ofQ (𝔐 := 𝔐), map_sub]
        change _ ≤ _ - RealQuot.ofQ (QCode.twoInvPow k)
        linarith [hx'.2]
      · rw [← RealQuot.ofQ_le_ofQ (𝔐 := 𝔐), map_add]
        change _ + RealQuot.ofQ (QCode.twoInvPow k) ≤ _
        linarith [hx'.1]
    · change _ < RealQuot.ofQ _
      linarith

/-- **The Heine–Borel theorem for compact metric spaces proves `WKL`** ([Simpson2009], Theorem
IV.1.5). Proof: the statement for the space `[0, 1]` gives the Heine–Borel covering lemma for
intervals with rational endpoints, which proves `WKL`
([`RCA₀.wkl_of_heineBorel`](##ReverseMath.RCA₀.wkl_of_heineBorel)). -/
theorem wkl_of_compactHeineBorel (h : CompactHeineBorel 𝔐) : WKL 𝔐 := by
  refine wkl_of_heineBorel fun c hc ↦ ?_
  obtain ⟨N, hN⟩ := h _ isCompact_unitInterval (intervalOpenSeq c) fun x ↦ by
    obtain ⟨h0, h1⟩ := intervalReal_mem x
    obtain ⟨j, hj⟩ := hc _ h0 h1
    exact ⟨j, (mem_intervalOpenSeq_iff c x j).2 hj⟩
  refine ⟨N, fun y h0 h1 ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_intervalReal (p := 0) (q := 1) zero_le_one y h0 h1
  obtain ⟨j, hj, hjx⟩ := hN x
  refine ⟨j, hj, ?_⟩
  have := (mem_intervalOpenSeq_iff c x j).1 hjx
  rw [IntervalSeq.Covers, ← RealQuot.mk_lt_mk, ← RealQuot.mk_lt_mk] at this ⊢
  rwa [← RealQuot.mk_eq_mk.2 hx]

/-- Over `RCA₀`, the Heine–Borel theorem for compact metric spaces is equivalent to weak König's
lemma ([Simpson2009], Theorem IV.1.5). -/
theorem compactHeineBorel_iff_wkl : CompactHeineBorel 𝔐 ↔ WKL 𝔐 :=
  ⟨wkl_of_compactHeineBorel, compactHeineBorel_of_wkl⟩

end RCA₀

/-- `WKL₀` is `RCA₀` plus the Heine–Borel theorem for compact metric spaces ([Simpson2009], Theorem
IV.1.5). -/
theorem wkl₀_iff_compactHeineBorel (𝔐 : Model.{u}) :
    WKL₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, CompactHeineBorel 𝔐 := by
  rw [wkl₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.compactHeineBorel_iff_wkl.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.compactHeineBorel_iff_wkl.1 h⟩⟩

end ReverseMath
