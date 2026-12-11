module

public import ReverseMath.Principles.SlowBolzanoWeierstrass
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The Heine–Borel theorem for reals without a rate

Over [`RCA₀`](##ReverseMath.RCA₀), the Heine–Borel theorem for reals **without a rate**
([`Numbers.SlowReal`](##ReverseMath.Numbers.SlowReal)), every covering of `[0, 1]` by a sequence of
open sets has a finite subcovering, is equivalent to the conjunction of the cohesive principle
[`COH`](##ReverseMath.COH) and the bounding scheme `BΣ⁰₂` ([FreundPischkeUftring2026], Theorem
5.15). For the reals **with a rate** it is equivalent to weak König's lemma
([`Principles.HeineBorel`](##ReverseMath.Principles.HeineBorel)).

So without a rate, the Heine–Borel theorem and the Bolzano–Weierstrass theorem are equivalent
([`Principles.SlowBolzanoWeierstrass`](##ReverseMath.Principles.SlowBolzanoWeierstrass), which also
says what `COH` and `BΣ⁰₂` are). With a rate they are not: there the Bolzano–Weierstrass theorem is
equivalent to arithmetical comprehension, which is stronger than weak König's lemma. The Heine–Borel
theorem does not become weaker without a rate, because weak König's lemma does not imply `COH`
([`not_wkl₀_entails_coh`](##ReverseMath.not_wkl₀_entails_coh)).

## Main definitions

* `SlowReal.MemOpen x U`: the real `x` is in the open set with the code `U`.
* `SlowHeineBorel 𝔐`: every covering of `[0, 1]` by open sets has a finite subcovering.

## Main results

* `RCA₀.slowHeineBorel_iff`: `SlowHeineBorel` is equivalent to `COH` and `BΣ⁰₂`.

## Implementation notes

Both directions go through the statement that bounded sequences of rationals have Cauchy
subsequences ([`RatCauchySubsequence`](##ReverseMath.RatCauchySubsequence)), which is equivalent to
`COH` and `BΣ⁰₂`.

* **Codes of open sets.** A code `U` is a set of triples `(n, a, r)` for rationals `a` and `r > 0`.
  The open set is the union of the balls `B_r(a)` such that `(n, a, r) ∈ U` for all large `n`
  ([FreundPischkeUftring2026], Definition 4.1). So a ball belongs to the open set by a `Σ⁰₂`
  condition. This matches the order of the reals without a rate, for which `x < y` is `Σ⁰₂`.
* **Heine–Borel to Cauchy subsequences.** Let `q_i` be rationals in `[0, 1]`. For a number `N` and a
  ball `B` let `U_(N,B)` be `B` if no `q_i` with `i ≥ N` is in `B`, and empty otherwise. `RCA₀`
  finds codes of these sets: put `(n, B)` into the code as long as no such `q_i` with `i ≤ n` is in
  `B`. No finitely many of the sets cover `[0, 1]`, since `q_i` is in no `U_(N,B)` with `N ≤ i`. So
  the sets together do not cover `[0, 1]` either, and some real `x` is in none of them. Then every
  ball around `x` contains `q_i` for infinitely many `i`, which gives a subsequence that converges
  to `x`.
* **Cauchy subsequences to Heine–Borel.** Suppose that no finitely many of the sets `U_0, U_1, …`
  cover `[0, 1]`. For each `n`, the aim is a rational `x_n` in `[0, 1]` outside the balls with code
  below `n` that belong to `U_0, …, U_(n-1)`. Whether a ball belongs to `U_i` cannot be decided, but
  one can check the triples of the code up to some number `M`. By bounding, a large `M` excludes all
  of the finitely many balls that only seem to belong. The remaining balls do not cover the reals of
  `[0, 1]`, and by `BΣ⁰₂` they do not cover its rationals either. So the model finds `M` and `x_n`
  by a search. A subsequence of the `x_n` converges to a real `x`. If `x` were in some `U_j`, it
  would be in a ball of `U_j`, and the `x_n` with large `n` are outside this ball.

## References

* [FreundPischkeUftring2026], §§4–5
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

section Principles

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- The real `x` is in the open set with the code `U`: there are a ball with rational center `a` and
rational radius `r > 0` that contains `x`, and a number `N` with `(n, a, r) ∈ U` for all `n ≥ N`
([FreundPischkeUftring2026], Definition 4.1). Here `a` and `r` are codes of rationals, and the
triple is coded as `⟪n, ⟪a, r⟫⟫`. -/
def SlowReal.MemOpen (x : SlowReal 𝔐) (U : Set 𝔐.N) : Prop :=
  ∃ a r, ∃ ha : qValid a, ∃ hr : qValid r,
    |SlowRealQuot.mk x - SlowRealQuot.ofQ (QCode.mk a ha)| < SlowRealQuot.ofQ (QCode.mk r hr) ∧
      ∃ N, ∀ n, N ≤ n → ⟪n, ⟪a, r⟫⟫ ∈ U

variable (𝔐) in
/-- The Heine–Borel theorem for reals **without a rate**: if the open sets `U_0, U_1, …` with the
codes `U_i = {p | ⟪i, p⟫ ∈ U}` cover `[0, 1]`, then finitely many of them cover `[0, 1]`. -/
def SlowHeineBorel : Prop := ∀ U ∈ 𝔐.sets,
  (∀ x : SlowReal 𝔐, 0 ≤ x → x ≤ 1 → ∃ i, x.MemOpen (Model.column U i)) →
  ∃ m, ∀ x : SlowReal 𝔐, 0 ≤ x → x ≤ 1 → ∃ i < m, x.MemOpen (Model.column U i)

end Principles

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- Membership in an open set respects equality of reals. -/
lemma SlowReal.MemOpen.congr {x y : SlowReal 𝔐} {U : Set 𝔐.N} (h : x.MemOpen U)
    (hxy : SlowReal.REq x y) : y.MemOpen U := by
  unfold SlowReal.MemOpen at h ⊢
  rwa [← SlowRealQuot.mk_eq_mk.2 hxy]

/-- The rational with code `q` is in the ball with center `a` and radius `r`, as a statement about
codes. -/
private def InBall (q a r : 𝔐.N) : Prop := qLt (qAbs (qSub q a)) r

private lemma inBall_iff {q a r : 𝔐.N} (hq : qValid q) (ha : qValid a) (hr : qValid r) :
    InBall q a r ↔ |QCode.mk q hq - QCode.mk a ha| < QCode.mk r hr := by
  rw [← QCode.mk_qSub hq ha, ← QCode.mk_qAbs (qValid_qSub hq ha), QCode.mk_lt_mk]
  rfl

/-- If a real `x` is in an open ball, then its rationals `x_n` are in the ball for all large `n`. -/
private lemma eventually_inBall {x : SlowReal 𝔐} {a r : 𝔐.N} (ha : qValid a) (hr : qValid r)
    (h : |SlowRealQuot.mk x - SlowRealQuot.ofQ (QCode.mk a ha)| <
      SlowRealQuot.ofQ (QCode.mk r hr)) : ∃ N, ∀ n, N ≤ n → InBall (x.seq n) a r := by
  obtain ⟨η, hη, hlt⟩ := SlowRealQuot.exists_ofQ_lt (_root_.sub_pos.2 h)
  obtain ⟨N, hN⟩ := x.exists_abs_mk_sub_ofQ_val_le hη
  refine ⟨N, fun n hn ↦ (inBall_iff (x.valid n) ha hr).2 ?_⟩
  have h₃ := abs_sub_le (SlowRealQuot.ofQ (x.val n)) (SlowRealQuot.mk x)
    (SlowRealQuot.ofQ (QCode.mk a ha))
  rw [abs_sub_comm (SlowRealQuot.ofQ _) (SlowRealQuot.mk x)] at h₃
  exact SlowRealQuot.abs_ofQ_sub_ofQ_lt.1 (h₃.trans_lt (by linarith [hN n hn]))

/-! ### Cauchy subsequences from the Heine–Borel theorem -/

/-- **The Heine–Borel theorem gives accumulation points** of sequences of rationals `q_i` in
`[0, 1]`. For `p = ⟪N, ⟪a, r⟫⟫` let `U_p` be the code of the triples `(n, a, r)` such that no `q_i`
with `N ≤ i ≤ n` is in the ball `B_r(a)`. So `U_p` is this ball if it contains no `q_i` with
`i ≥ N`, and empty otherwise. Then `q_m` is in no `U_p` with `p < m`, because `N ≤ p < m`. So no
finitely many of the `U_p` cover `[0, 1]`, and some real `x` in `[0, 1]` is in none of them. -/
private lemma SlowHeineBorel.exists_accumulation (h : SlowHeineBorel 𝔐) {q : 𝔐.N → 𝔐.N}
    (hq : q ∈ 𝔐.funs) (hv : ∀ n, qValid (q n))
    (hq0 : ∀ n, 0 ≤ QCode.mk (q n) (hv n) ∧ QCode.mk (q n) (hv n) ≤ 1) :
    ∃ x : SlowReal 𝔐, ∀ N, ∀ a r : QCode 𝔐.N,
      |SlowRealQuot.mk x - SlowRealQuot.ofQ a| < SlowRealQuot.ofQ r →
      ∃ i, N ≤ i ∧ |QCode.mk (q i) (hv i) - a| < r := by
  by_contra! hno
  obtain ⟨m, hm⟩ := h {p | π₂ (π₂ p) = π₂ (π₁ p) ∧ ∀ i ≤ π₁ (π₂ p), π₁ (π₁ p) ≤ i →
      ¬InBall (q i) (π₁ (π₂ (π₁ p))) (π₂ (π₂ (π₁ p)))}
    (RCA₀.setOf_mem (by unfold InBall; rm_definability) (by unfold InBall; rm_definability))
    fun x _ _ ↦ by
      obtain ⟨N, a, r, hball, hout⟩ := hno x
      refine ⟨⟪N, ⟪a.rep, r.rep⟫⟫, a.rep, r.rep, a.valid_rep, r.valid_rep,
        by simpa only [QCode.mk_rep] using hball, 0, fun n _ ↦ ?_⟩
      have (i : 𝔐.N) (hi : N ≤ i) : ¬InBall (q i) a.rep r.rep := by
        rw [inBall_iff (hv i) a.valid_rep r.valid_rep, QCode.mk_rep, QCode.mk_rep]
        exact (hout i hi).not_gt
      simpa [Model.column] using fun i _ hi ↦ this i hi
  obtain ⟨p, hp, a, r, ha, hr, hball, N, hN⟩ := hm (SlowReal.ofQ (QCode.mk (q m) (hv m)))
    (SlowReal.ofQ_le_ofQ.2 (hq0 m).1) (SlowReal.ofQ_le_ofQ.2 (hq0 m).2)
  have hN := hN (max N m) (le_max_left _ _)
  simp only [Model.column, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair] at hN
  obtain ⟨e, hout⟩ := hN
  rw [← e] at hout
  simp only [pi₁_pair, pi₂_pair] at hout
  refine hout m (le_max_right _ _) ((pi₁_le_self p).trans hp.le) ((inBall_iff (hv m) ha hr).2 ?_)
  rwa [SlowRealQuot.mk_ofQ, SlowRealQuot.abs_ofQ_sub_ofQ_lt] at hball

/-- **The Heine–Borel theorem gives Cauchy subsequences** of bounded sequences of rationals: it is
enough to consider rationals in `[0, 1]`, and these have an accumulation point, which is the limit
of a subsequence. -/
theorem SlowHeineBorel.ratCauchySubsequence (h : SlowHeineBorel 𝔐) : RatCauchySubsequence 𝔐 :=
  RatCauchySubsequence.of_unit fun _ hq hv hq0 ↦
    let ⟨x, hx⟩ := h.exists_accumulation hq hv hq0
    RCA₀.exists_cauchy_of_accumulation hq hv x hx

/-! ### The Heine–Borel theorem from Cauchy subsequences -/

/-- **Finitely many balls that cover the rationals of `[0, 1]` cover its reals**, up to their
boundaries: if every rational in `[0, 1]` is in a ball with a code below `n` that satisfies `A`,
then so is every real in `[0, 1]`. For each rational `x_m` of the real `x` choose such a ball. By
`BΣ⁰₂`, in the form of the pigeonhole principle, one ball is chosen for infinitely many `m`. Then
`x` is in this ball or on its boundary. In the second case `x` is equal to a rational, which is in
some ball by assumption. -/
private lemma exists_ball_of_rat (hB : BSigma0 2 𝔐) {n : 𝔐.N} {A : 𝔐.N → Prop}
    (hA : 𝔐.DefinablePred (𝚺⁰ 1) A)
    (hrat : ∀ t, ∀ ht : qValid t, 0 ≤ QCode.mk t ht → QCode.mk t ht ≤ 1 → ∃ c < n, A c ∧
      qValid (π₁ c) ∧ qValid (π₂ c) ∧ InBall t (π₁ c) (π₂ c))
    {x : SlowReal 𝔐} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ∃ c, A c ∧ ∃ ha : qValid (π₁ c),
      ∃ hr : qValid (π₂ c), |SlowRealQuot.mk x - SlowRealQuot.ofQ (QCode.mk _ ha)| <
        SlowRealQuot.ofQ (QCode.mk _ hr) := by
  obtain ⟨y, hxy, hy⟩ := SlowReal.exists_rEq_mem_unit h0 h1
  rw [SlowRealQuot.mk_eq_mk.2 hxy]
  have := y.mem_funs
  obtain ⟨f, hf, hfR⟩ := RCA₀.exists_fun_of_sigma01
    (R := fun m c ↦ c < n ∧ A c ∧ qValid (π₁ c) ∧ qValid (π₂ c) ∧ InBall (y.seq m) (π₁ c) (π₂ c))
    (fun m ↦ hrat _ (y.valid m) (hy m).1 (hy m).2) (by unfold InBall; rm_definability)
  obtain ⟨H, -, hinf, c, hc⟩ := hB.rt1 n f hf fun m ↦ (hfR m).1
  obtain ⟨m₀, hm₀, -⟩ := hinf 0
  obtain ⟨-, hAc, ha, hr, -⟩ := hc m₀ hm₀ ▸ hfR m₀
  -- `y` is in the closed ball
  have hle : |SlowRealQuot.mk y - SlowRealQuot.ofQ (QCode.mk _ ha)| ≤
      SlowRealQuot.ofQ (QCode.mk _ hr) := by
    refine SlowRealQuot.le_of_forall_le_add_ofQ fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := y.exists_abs_mk_sub_ofQ_val_le hε
    obtain ⟨m, hm, hNm⟩ := hinf N
    obtain ⟨-, -, -, -, hball⟩ := hc m hm ▸ hfR m
    have h₁ := abs_lt.1 ((inBall_iff (y.valid m) ha hr).1 hball)
    have h₂ : |(SlowRealQuot.ofQ (y.val m) : SlowRealQuot 𝔐) - SlowRealQuot.ofQ (QCode.mk _ ha)| ≤
        SlowRealQuot.ofQ (QCode.mk _ hr) := by
      rw [← map_sub, abs_le, ← map_neg, SlowRealQuot.ofQ_le_ofQ, SlowRealQuot.ofQ_le_ofQ]
      exact ⟨h₁.1.le, h₁.2.le⟩
    linarith [abs_sub_le (SlowRealQuot.mk y) (SlowRealQuot.ofQ (y.val m))
      (SlowRealQuot.ofQ (QCode.mk _ ha)), hN m hNm.le]
  rcases hle.lt_or_eq with hlt | heq
  · exact ⟨c, hAc, ha, hr, hlt⟩
  -- `y` is on the boundary, hence equal to a rational `z`
  obtain ⟨z, hz⟩ : ∃ z : QCode 𝔐.N, SlowRealQuot.mk y = SlowRealQuot.ofQ z := by
    rcases abs_choice (SlowRealQuot.mk y - SlowRealQuot.ofQ (QCode.mk _ ha)) with h | h
    · exact ⟨QCode.mk _ ha + QCode.mk _ hr, by rw [map_add, ← heq, h]; ring⟩
    · exact ⟨QCode.mk _ ha - QCode.mk _ hr, by rw [map_sub, ← heq, h]; ring⟩
  have hz0 : (0 : SlowRealQuot 𝔐) ≤ SlowRealQuot.ofQ z := hz ▸ SlowRealQuot.mk_eq_mk.2 hxy ▸ h0
  have hz1 : SlowRealQuot.ofQ z ≤ (1 : SlowRealQuot 𝔐) := hz ▸ SlowRealQuot.mk_eq_mk.2 hxy ▸ h1
  rw [← map_zero SlowRealQuot.ofQ, SlowRealQuot.ofQ_le_ofQ] at hz0
  rw [← map_one SlowRealQuot.ofQ, SlowRealQuot.ofQ_le_ofQ] at hz1
  obtain ⟨c', -, hAc', ha', hr', hball⟩ := hrat z.rep z.valid_rep (by rwa [QCode.mk_rep])
    (by rwa [QCode.mk_rep])
  refine ⟨c', hAc', ha', hr', ?_⟩
  rw [inBall_iff z.valid_rep ha' hr', QCode.mk_rep] at hball
  rwa [hz, SlowRealQuot.abs_ofQ_sub_ofQ_lt]

/-- The ball with code `c` is *active* up to `M`: it seems to belong to one of the open sets
`U_0, …, U_(n-1)`, as far as one can see from the triples with first entry between `n` and `M`. -/
private def Active (U : Set 𝔐.N) (n M c : 𝔐.N) : Prop :=
  ∃ i < n, ∀ m ≤ M, n ≤ m → ⟪i, ⟪m, c⟫⟫ ∈ U

/-- **A rational outside the active balls.** If `U_0, …, U_(n-1)` do not cover `[0, 1]`, there are
`M` and a rational in `[0, 1]` that is in no ball with code below `n` that is active up to `M`.

For each of the finitely many pairs of `i < n` and a ball `c < n`, either `(m, c) ∈ U_i` for all
`m ≥ n`, or this fails for some `m ≥ n`. By bounding, one `M` is beyond such an `m` for all pairs of
the second kind. Then the balls that are active up to `M` belong to one of `U_0, …, U_(n-1)`, so
they do not cover all reals of `[0, 1]`. By `exists_ball_of_rat` they do not cover all rationals. -/
private lemma exists_outside_active (hB : BSigma0 2 𝔐) {U : Set 𝔐.N} (hU : U ∈ 𝔐.sets) {n : 𝔐.N}
    (hcov : ¬∀ x : SlowReal 𝔐, 0 ≤ x → x ≤ 1 → ∃ i < n, x.MemOpen (Model.column U i)) :
    ∃ M t, ∃ ht : qValid t, 0 ≤ QCode.mk t ht ∧ QCode.mk t ht ≤ 1 ∧
      ∀ c < n, Active U n M c → qValid (π₁ c) → qValid (π₂ c) → ¬InBall t (π₁ c) (π₂ c) := by
  by_contra! hno
  obtain ⟨s, hs⟩ := RCA₀.exists_code_of_sigma01
    (φ := fun p ↦ ∃ m, n ≤ m ∧ ⟪π₁ p, ⟪m, π₂ p⟫⟫ ∉ U) ⟪n, n⟫
  obtain ⟨M, hM⟩ := RCA₀.bounding (a := ⟪n, n⟫)
    (R := fun p m ↦ p ∈ s → n ≤ m ∧ ⟪π₁ p, ⟪m, π₂ p⟫⟫ ∉ U) fun p _ ↦ by
      by_cases hp : p ∈ s
      · obtain ⟨m, hm⟩ := ((hs p).1 hp).2
        exact ⟨m, fun _ ↦ hm⟩
      · exact ⟨0, fun h ↦ absurd h hp⟩
  have hact {c : 𝔐.N} (hc : c < n) (h : Active U n M c) :
      ∃ i < n, ∀ m, n ≤ m → ⟪i, ⟪m, c⟫⟫ ∈ U := by
    obtain ⟨i, hi, hall⟩ := h
    refine ⟨i, hi, fun m hm ↦ ?_⟩
    by_contra hmU
    have hp : ⟪i, c⟫ < ⟪n, n⟫ := pair_lt_pair hi hc
    obtain ⟨m', hm', h'⟩ := hM _ hp
    obtain ⟨hn, hU'⟩ := h' ((hs _).2 ⟨hp, m, hm, by simpa using hmU⟩)
    exact hU' (by simpa using hall m' hm'.le hn)
  refine hcov fun x h0 h1 ↦ ?_
  obtain ⟨c, ⟨hc, hAc⟩, ha, hr, hlt⟩ := exists_ball_of_rat hB (n := n)
    (A := fun c ↦ c < n ∧ Active U n M c) (by unfold Active; rm_definability)
    (fun t ht ht0 ht1 ↦ by
      obtain ⟨c, hc, hAc, ha, hr, hball⟩ := hno M t ht ht0 ht1
      exact ⟨c, hc, ⟨hc, hAc⟩, ha, hr, hball⟩) h0 h1
  obtain ⟨i, hi, hall⟩ := hact hc hAc
  exact ⟨i, hi, _, _, ha, hr, hlt, n, fun m hm ↦ by simpa [Model.column] using hall m hm⟩

/-- **Cauchy subsequences give the Heine–Borel theorem.** Suppose that no finitely many of the `U_i`
cover `[0, 1]`. By `exists_outside_active` there are, for each `n`, a number `M` and a rational
`x_n` in `[0, 1]` outside the balls with code below `n` that are active up to `M`. Let `x` be the
limit of a Cauchy subsequence. If `x` is in `U_j`, then it is in a ball with some code `c` such that
`(m, c) ∈ U_j` for all `m ≥ N`. For every `n` greater than `j`, `c` and `N` this ball is active, so
`x_n` is not in it. But `x_n` is in it for all large `n` of the subsequence, a contradiction. -/
theorem RatCauchySubsequence.slowHeineBorel (h : RatCauchySubsequence 𝔐) : SlowHeineBorel 𝔐 := by
  have hB : BSigma0 2 𝔐 := RT1.bSigma0_two h.rt1
  intro U hU hcov
  by_contra hfin
  obtain ⟨f, hf, hfR⟩ := RCA₀.exists_fun_of_sigma01 (R := fun n v ↦ qValid (π₂ v) ∧
      qLe (qOfZ (zNat 0)) (π₂ v) ∧ qLe (π₂ v) (qOfZ (zNat 1)) ∧
      ∀ c < n, Active U n (π₁ v) c → qValid (π₁ c) → qValid (π₂ c) →
        ¬InBall (π₂ v) (π₁ c) (π₂ c)) (fun n ↦ by
    obtain ⟨M, t, ht, ht0, ht1, hout⟩ := exists_outside_active hB hU (n := n)
      fun h ↦ hfin ⟨n, h⟩
    exact ⟨⟪M, t⟫, by simpa using ⟨ht, QCode.mk_le_mk (hx := qValid_qOfZ _) |>.1 ht0,
      QCode.mk_le_mk (hy := qValid_qOfZ _) |>.1 ht1, hout⟩⟩)
    (by unfold Active InBall; rm_definability)
  have hv (n : 𝔐.N) := (hfR n).1
  have h0 (n : 𝔐.N) : 0 ≤ QCode.mk _ (hv n) := QCode.mk_le_mk (hx := qValid_qOfZ _) |>.2 (hfR n).2.1
  have h1 (n : 𝔐.N) : QCode.mk _ (hv n) ≤ 1 := QCode.mk_le_mk (hy := qValid_qOfZ _) |>.2
    (hfR n).2.2.1
  obtain ⟨g, hg, hmono, hC⟩ := h (fun n ↦ π₂ (f n)) RCA₀.fun_mem hv
    ⟨1, fun n ↦ abs_le.2 ⟨by linarith [h0 n], h1 n⟩⟩
  let x : SlowReal 𝔐 := ⟨fun n ↦ π₂ (f (g n)), fun n ↦ hv _, RCA₀.fun_mem, hC⟩
  obtain ⟨j, a, r, ha, hr, hball, N, hN⟩ := hcov x
    (SlowReal.le_of_eventually 0 fun n _ ↦ (SlowReal.val_zero n).trans_le (h0 _))
    (SlowReal.le_of_eventually 0 fun n _ ↦ (h1 _).trans_eq (SlowReal.val_one n).symm)
  obtain ⟨N', hN'⟩ := eventually_inBall ha hr hball
  -- an index of the subsequence beyond all these numbers
  set i := N' + N + (j + 1) + (⟪a, r⟫ + 1) with hi
  have hgi : i ≤ g i := RCA₀.le_apply_of_strictMono hg hmono i
  have hjn : j < g i := (succ_le_iff_lt.1 (le_add_self.trans le_self_add)).trans_le hgi
  have hcn : ⟪a, r⟫ < g i := (succ_le_iff_lt.1 le_add_self).trans_le hgi
  have hNn : N ≤ g i := ((le_add_self.trans le_self_add).trans le_self_add).trans hgi
  have hin : InBall (π₂ (f (g i))) a r := hN' i ((le_self_add.trans le_self_add).trans le_self_add)
  refine (hfR (g i)).2.2.2 ⟪a, r⟫ hcn ⟨j, hjn, fun m _ hm ↦ ?_⟩ ?_ ?_ ?_
  · simpa [Model.column] using hN m (hNn.trans hm)
  all_goals simpa

/-! ### The equivalence -/

/-- **The Heine–Borel theorem for reals without a rate is equivalent to `COH` and `BΣ⁰₂`**, over
`RCA₀` ([FreundPischkeUftring2026], Theorem 5.15). -/
theorem RCA₀.slowHeineBorel_iff : SlowHeineBorel 𝔐 ↔ COH 𝔐 ∧ BSigma0 2 𝔐 :=
  ⟨fun h ↦ ratCauchySubsequence_iff.1 h.ratCauchySubsequence,
    fun h ↦ (ratCauchySubsequence_iff.2 h).slowHeineBorel⟩

end ReverseMath
