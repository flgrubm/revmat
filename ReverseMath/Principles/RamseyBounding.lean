module

public import ReverseMath.Principles.Ramsey
public import ReverseMath.RCA0.Finite
public import ReverseMath.RCA0.NormalForm

/-!
# Hirst's theorem, and bounding from Ramsey's theorem for pairs

Over `RCA₀`, Ramsey's theorem for colorings of numbers with any number `k` of colors of the model,
`RT¹_{<∞}`, is equivalent to the bounding scheme `BΣ⁰₂` ([Hirst1987]; [Hirschfeldt2014], Theorem
6.81). Both directions are in this file.

Ramsey's theorem for pairs and two colors, `RT²₂`, also implies `BΣ⁰₂`. Its restriction to stable
colorings, `SRT²₂`, is enough: it implies `RT¹_{<∞}` ([CholakJockuschSlaman2001];
[Hirschfeldt2014], Theorem 6.82).

## Main results

* `BSigma0.rt1`: over `RCA₀`, `BΣ⁰₂` implies `RT¹_{<∞}`, the easy direction.
* `RT1.bPi0_one`: over `RCA₀`, `RT¹_{<∞}` implies `BΠ⁰₁`.
* `RT1.bSigma0_two`: over `RCA₀`, `RT¹_{<∞}` implies `BΣ⁰₂`, the hard direction.
* `RCA₀.rt1_all_iff_bSigma0_two`: **Hirst's theorem**, `RT¹_{<∞} ↔ BΣ⁰₂` over `RCA₀`.
* `SRT2.rt1`: over `RCA₀`, `SRT²₂` implies `RT¹_{<∞}`.
* `SRT2.bSigma0_two`, `RT2.bSigma0_two`: over `RCA₀`, `SRT²₂` and `RT²₂` imply `BΣ⁰₂`.
* `RCA₀.exists_lt_apply_eq`: the pigeonhole principle for an infinite set and boundedly many
  values.
* `bSigma0_two_entails_rt1`, `rt1_all_entails_bSigma0_two`, `srt2_entails_bSigma0_two`,
  `rt2_entails_bSigma0_two`: the implications as `⊨ₛ` statements, written with the model in the
  form `∃ _ : RCA₀ 𝔐, P 𝔐` as in [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey).

## Implementation notes

* **`BΣ⁰₂ → RT¹_{<∞}`.** If no color class were unbounded, each color `i < k` would have a bound
  after which it does not occur. This relation is `Π⁰₁`, so by `BΠ⁰₁` (equivalent to `BΣ⁰₂`) the
  bounds are bounded, which is absurd for the color of the bound itself.
* **`RT¹_{<∞} → BΠ⁰₁`.** Let `R` be a `Π⁰₁` relation, `R i m ↔ ∀ t, Θ i m t` with `Θ` bounded, that
  is total on `[0, a)`. If its witnesses were not bounded, the following coloring with `a` colors
  has no infinite homogeneous set. At stage `s` let `μ s i` be the least `m ≤ s` such that `m = s`
  or `Θ i m t` holds for all `t < s`. It is nondecreasing in `s` and bounded by every witness of
  `R i`. The color of `s` is the least `i < a` for which `μ s i` is maximal among the `μ s j`,
  `j < a`. If a color `i` occurred infinitely often, then for every `j < a` and every stage `s`,
  `μ s j ≤ μ s' j ≤ μ s' i ≤ m` for a later stage `s'` of color `i` and a witness `m` of `R i`; so
  all `R j` have witnesses below `m + 1` by `Σ⁰₁` bounding, contrary to the assumption. The coloring
  is a function of the model because `μ` is defined by bounded search, so its graph is `Δ⁰₁`. The
  proof uses `RT¹_a` for the given `a` once; that of [Hirschfeldt2014], Theorem 6.81, uses
  `RT¹_{<∞}` several times.
* **`BΠ⁰₁ → BΣ⁰₂`** is [`bSigma0_succ_iff_bPi0`](##ReverseMath.bSigma0_succ_iff_bPi0).

## See also

* [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): the principles `RT¹`, `RT²` and
  `RCA₀ ⊢ RT¹_k` for standard `k`.
* [`Theories.Collection`](##ReverseMath.Theories.Collection): the bounding schemes.

## References

* [CholakJockuschSlaman2001]
* [Hirst1987]
* [Hirschfeldt2014]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## `BΣ⁰₂` implies `RT¹_{<∞}` -/

variable {𝔐 : Model.{u}}

/-- **`BΣ⁰₂` implies `RT¹_{<∞}` over `RCA₀`**, the easy direction of Hirst's theorem ([Hirst1987];
[Hirschfeldt2014], Theorem 6.81). If no color class `{n | c n = i}`, `i < k`, were unbounded, it
would be homogeneous, so each `i < k` has a bound `m` with `c n ≠ i` for `n > m`. This relation is
`Π⁰₁`, so by `BΠ⁰₁`, equivalent to `BΣ⁰₂`
([`bSigma0_succ_iff_bPi0`](##ReverseMath.bSigma0_succ_iff_bPi0)), the bounds are bounded by some
`b`; but `c b < k` has a bound below `b`, which is absurd. -/
theorem BSigma0.rt1 [RCA₀ 𝔐] (hB : BSigma0 2 𝔐) (k : 𝔐.N) : RT1 𝔐 k := by
  intro c hc hck
  have hBPi : BPi0 1 𝔐 := bSigma0_succ_iff_bPi0.1 hB
  by_contra hno
  have hbd : ∀ i < k, ∃ m, ∀ n, m < n → c n ≠ i := by
    intro i _
    by_contra hne
    push Not at hne
    refine hno ⟨{n | c n = i}, RCA₀.setOf_mem, fun m ↦ ?_, i, fun n hn ↦ hn⟩
    obtain ⟨n, hmn, hn⟩ := hne m
    exact ⟨n, hn, hmn⟩
  obtain ⟨b, hb⟩ := hBPi (fun i m ↦ ∀ n, m < n → c n ≠ i) (by rm_definability) k hbd
  obtain ⟨m, hm, hmn⟩ := hb (c b) (hck b)
  exact hmn b hm rfl

/-! ## `RT¹_{<∞}` implies `BΣ⁰₂` -/

namespace RT1

variable [RCA₀ 𝔐]

/-- Properties of the least candidate `μ s i` of `P s i`, where `P s i v` says `v ≤ s` and `v = s`
or `Θ i v t` holds for all `t < s`. In stage `s` the candidate `s` always works; a later stage sees
fewer candidates, so `μ s i` is nondecreasing in `s`; and a witness `m` of `∀ t, Θ i m t` is a
candidate at every stage, so `μ s i ≤ m`. -/
private lemma approx_mono_wit {Θ : 𝔐.N → 𝔐.N → 𝔐.N → Prop} {P : 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hP : ∀ s i v, P s i v ↔ v ≤ s ∧ (v = s ∨ ∀ t < s, Θ i v t)) {μ : 𝔐.N → 𝔐.N → 𝔐.N}
    (hμ : ∀ s i, P s i (μ s i)) (hμmin : ∀ s i y, y < μ s i → ¬P s i y) :
    (∀ i s s', s ≤ s' → μ s i ≤ μ s' i) ∧ ∀ s i m, (∀ t, Θ i m t) → μ s i ≤ m := by
  refine ⟨fun i s s' hss ↦ ?_, fun s i m hm ↦ ?_⟩
  · -- `μ s i` is nondecreasing in the stage `s`
    by_cases hv : s ≤ μ s' i
    · exact (((hP _ _ _).1 (hμ s i)).1).trans hv
    · push Not at hv
      rcases ((hP _ _ _).1 (hμ s' i)).2 with h1 | h1
      · exact absurd (hss.trans h1.ge) (not_le.2 hv)
      · refine not_lt.1 fun hlt ↦ hμmin s i _ hlt ?_
        exact (hP _ _ _).2 ⟨hv.le, .inr fun t ht ↦ h1 t (ht.trans_le hss)⟩
  · -- a witness `m` is a candidate at every stage
    by_cases hs : m ≤ s
    · refine not_lt.1 fun hlt ↦ hμmin s i _ hlt ((hP _ _ _).2 ⟨hs, ?_⟩)
      rcases hs.lt_or_eq with hs | hs
      · exact .inr fun t _ ↦ hm t
      · exact .inl hs
    · exact (((hP _ _ _).1 (hμ s i)).1).trans (not_le.1 hs).le

/-- **Approximations to least witnesses.** For a bounded relation `Θ`, let `μ s i` be the least
`m ≤ s` such that `m = s` or `Θ i m t` holds for all `t < s`: the least witness of `∀ t, Θ i · t`
as far as stage `s` can see. Then `μ s i ≤ s`, `μ` is nondecreasing in `s`, and `μ s i ≤ m` for
every witness `m`. The graph of `μ` is `Σ⁰₀`, since `μ` is defined by bounded search. -/
private lemma exists_approx {Θ : 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hΘ : 𝔐.Definable (𝚺⁰ 0) (fun w : Fin 3 → 𝔐.N ↦ Θ (w 0) (w 1) (w 2))) :
    ∃ μ : 𝔐.N → 𝔐.N → 𝔐.N,
      (∃ G : 𝔐.N → 𝔐.N → 𝔐.N → Prop,
        𝔐.Definable (𝚺⁰ 0) (fun w : Fin 3 → 𝔐.N ↦ G (w 0) (w 1) (w 2)) ∧
          ∀ s i v, G s i v ↔ v = μ s i) ∧
      (∀ s i, μ s i ≤ s) ∧ (∀ s i, μ s i = s ∨ ∀ t < s, Θ i (μ s i) t) ∧
      (∀ i s s', s ≤ s' → μ s i ≤ μ s' i) ∧ ∀ s i m, (∀ t, Θ i m t) → μ s i ≤ m := by
  obtain ⟨P, hP, hPdef⟩ : ∃ P : 𝔐.N → 𝔐.N → 𝔐.N → Prop,
      𝔐.Definable (𝚺⁰ 0) (fun w : Fin 3 → 𝔐.N ↦ P (w 0) (w 1) (w 2)) ∧
        ∀ s i v, P s i v ↔ v ≤ s ∧ (v = s ∨ ∀ t < s, Θ i v t) :=
    ⟨fun s i v ↦ v ≤ s ∧ (v = s ∨ ∀ t < s, Θ i v t), by rm_definability, fun _ _ _ ↦ Iff.rfl⟩
  have hex : ∀ s i, ∃ v, P s i v ∧ ∀ y < v, ¬P s i y := fun s i ↦
    RCA₀.least_number (P := P s i) (a := s) ((hPdef _ _ _).2 ⟨le_rfl, .inl rfl⟩)
  choose μ hμ hμmin using hex
  have huniq {s i w : 𝔐.N} (hw : P s i w) (hmin : ∀ y < w, ¬P s i y) : w = μ s i := by
    rcases lt_trichotomy w (μ s i) with h | h | h
    · exact absurd hw (hμmin s i w h)
    · exact h
    · exact absurd (hμ s i) (hmin _ h)
  obtain ⟨hmono, hwit⟩ := approx_mono_wit hPdef hμ hμmin
  exact ⟨μ, ⟨fun s i v ↦ P s i v ∧ ∀ y < v, ¬P s i y, by rm_definability, fun s i v ↦
    ⟨fun ⟨h₁, h₂⟩ ↦ huniq h₁ h₂, fun h ↦ h ▸ ⟨hμ s i, hμmin s i⟩⟩⟩,
    fun s i ↦ ((hPdef _ _ _).1 (hμ s i)).1, fun s i ↦ ((hPdef _ _ _).1 (hμ s i)).2.imp_right
      fun h ↦ h, hmono, hwit⟩

/-- **A maximal index.** At each stage `s` some `i < a` has `μ s i` maximal among the `μ s j`,
`j < a`, where `μ` has a `Σ⁰₀` graph `G` and `μ s j ≤ s`. Take the least `w ≤ s` bounding all
`μ s j`, `j < a`, which exists by least number for a `Σ⁰₀` formula; if `w = 0` every `μ s j` is `0`,
otherwise `w - 1` does not bound them, so some `μ s j` equals `w`. -/
private lemma exists_max_index {μ : 𝔐.N → 𝔐.N → 𝔐.N} {G : 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hG : 𝔐.Definable (𝚺⁰ 0) (fun w : Fin 3 → 𝔐.N ↦ G (w 0) (w 1) (w 2)))
    (hGμ : ∀ s i v, G s i v ↔ v = μ s i) (hμle : ∀ s i, μ s i ≤ s) {a : 𝔐.N} (hapos : 0 < a)
    (s : 𝔐.N) : ∃ i, i < a ∧ ∀ j < a, μ s j ≤ μ s i := by
  obtain ⟨W, hW, hWdef⟩ : ∃ W : 𝔐.N → 𝔐.N → Prop,
      𝔐.Definable (𝚺⁰ 0) (fun w : Fin 2 → 𝔐.N ↦ W (w 0) (w 1)) ∧
        ∀ s w, W s w ↔ ∀ j < a, ∃ v ≤ w, G s j v :=
    ⟨fun s w ↦ ∀ j < a, ∃ v ≤ w, G s j v, by rm_definability, fun _ _ ↦ Iff.rfl⟩
  have hWiff (w : 𝔐.N) : W s w ↔ ∀ j < a, μ s j ≤ w := by
    rw [hWdef]
    refine forall₂_congr fun j hj ↦ ⟨fun ⟨v, hv, hv'⟩ ↦ ?_, fun h ↦ ?_⟩
    · rw [← (hGμ _ _ _).1 hv']
      exact hv
    · exact ⟨μ s j, h, (hGμ _ _ _).2 rfl⟩
  obtain ⟨w0, hw0, hw0min⟩ := RCA₀.least_number (P := W s) (a := s)
    ((hWiff s).2 fun j _ ↦ hμle s j)
  rcases eq_or_ne w0 0 with h0 | h0
  · refine ⟨0, hapos, fun j hj ↦ ?_⟩
    have := (hWiff w0).1 hw0 j hj
    rw [h0] at this
    exact this.trans zero_le
  · obtain ⟨w, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr h0)
    have hnW := hw0min w (lt_add_one w)
    rw [hWiff] at hnW
    push Not at hnW
    obtain ⟨j, hj, hwj⟩ := hnW
    have hj1 : μ s j = w + 1 := le_antisymm ((hWiff _).1 hw0 j hj) (lt_iff_succ_le.mp hwj)
    exact ⟨j, hj, fun j' hj' ↦ hj1 ▸ (hWiff _).1 hw0 j' hj'⟩

/-- **The leader coloring.** Given approximations `μ` with a `Σ⁰₀` graph, the color of stage `s`
is the least `i < a` for which `μ s i` is maximal among the `μ s j`, `j < a`. It is a function of
the model, since "`i` is the least leader" is `Σ⁰₀` in the graph of `μ`. -/
private lemma exists_leader {μ : 𝔐.N → 𝔐.N → 𝔐.N} {G : 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hG : 𝔐.Definable (𝚺⁰ 0) (fun w : Fin 3 → 𝔐.N ↦ G (w 0) (w 1) (w 2)))
    (hGμ : ∀ s i v, G s i v ↔ v = μ s i) (hμle : ∀ s i, μ s i ≤ s) {a : 𝔐.N} (hapos : 0 < a) :
    ∃ c ∈ 𝔐.funs, (∀ s, c s < a) ∧ ∀ s, ∀ j < a, μ s j ≤ μ s (c s) := by
  -- `Q s i`: `i < a` and `μ s i` is the largest of the `μ s j`, `j < a`
  obtain ⟨Q, hQ, hQdef⟩ : ∃ Q : 𝔐.N → 𝔐.N → Prop,
      𝔐.Definable (𝚺⁰ 0) (fun w : Fin 2 → 𝔐.N ↦ Q (w 0) (w 1)) ∧
        ∀ s i, Q s i ↔ i < a ∧ ∃ w ≤ s, G s i w ∧ ∀ j < a, ∃ v ≤ w, G s j v :=
    ⟨fun s i ↦ i < a ∧ ∃ w ≤ s, G s i w ∧ ∀ j < a, ∃ v ≤ w, G s j v, by rm_definability,
      fun _ _ ↦ Iff.rfl⟩
  have hQiff (s i : 𝔐.N) : Q s i ↔ i < a ∧ ∀ j < a, μ s j ≤ μ s i := by
    rw [hQdef]
    refine and_congr_right fun hi ↦ ⟨?_, fun hmax ↦ ?_⟩
    · rintro ⟨w, -, hw, hj⟩ j hj'
      obtain ⟨v, hv, hv'⟩ := hj j hj'
      rw [← (hGμ _ _ _).1 hv', ← (hGμ _ _ _).1 hw]
      exact hv
    · exact ⟨μ s i, hμle s i, (hGμ _ _ _).2 rfl,
        fun j hj ↦ ⟨μ s j, hmax j hj, (hGμ _ _ _).2 rfl⟩⟩
  have hlead (s : 𝔐.N) : ∃ i, Q s i ∧ ∀ y < i, ¬Q s y := by
    obtain ⟨i, hi⟩ := exists_max_index hG hGμ hμle hapos s
    exact RCA₀.least_number (P := Q s) (a := i) ((hQiff s i).2 hi)
  choose c hc hcmin using hlead
  have hcfun : Model.DefinableFn (k := 1) fun v ↦ c (v 0) := RCA₀.definableFn_of_least hc hcmin
  exact ⟨c, RCA₀.fun_mem, fun s ↦ ((hQiff _ _).1 (hc s)).1, fun s ↦ ((hQiff _ _).1 (hc s)).2⟩

/-- **Normal form.** A `Π⁰₁` relation `R` is `R i m ↔ ∀ t, Θ i m t` for a `Σ⁰₀` relation `Θ`. -/
private lemma exists_pi01_normalForm {R : 𝔐.N → 𝔐.N → Prop}
    (hR : 𝔐.Definable (𝚷⁰ 1) (fun v : Fin 2 → 𝔐.N ↦ R (v 0) (v 1))) :
    ∃ Θ : 𝔐.N → 𝔐.N → 𝔐.N → Prop,
      𝔐.Definable (𝚺⁰ 0) (fun w : Fin 3 → 𝔐.N ↦ Θ (w 0) (w 1) (w 2)) ∧
        ∀ i m, R i m ↔ ∀ t, Θ i m t := by
  obtain ⟨θ, hθ, hRθ⟩ := RCA₀.pi01_normalForm (P := fun v : Fin 2 → 𝔐.N ↦ R (v 0) (v 1)) hR
  refine ⟨fun i m t ↦ θ ![t, i, m], ?_, fun i m ↦ hRθ ![i, m]⟩
  refine ((hθ.arithHier_zero (Γ' := 𝚺) (s := 0)).comp_var (![2, 0, 1] : Fin 3 → Fin 3)).of_iff
    fun w ↦ iff_of_eq (congrArg θ ?_)
  ext i
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl

/-- **Late approximations are large.** If `R j` has no witness below `m₀ + 1`, where
`R j m ↔ ∀ t, Θ j m t`, then `μ s j > m₀` at a late stage `s`. By `Σ⁰₁` bounding, each `m ≤ m₀`
is refuted (`¬Θ j m t`) at some stage `t` below a common bound `T`; at stage `T + m₀ + 1` the
candidate `μ s j` is then either the stage itself or survives all `t < s`, so it exceeds `m₀`. -/
private lemma exists_late_large {Θ : 𝔐.N → 𝔐.N → 𝔐.N → Prop} {R : 𝔐.N → 𝔐.N → Prop}
    {μ : 𝔐.N → 𝔐.N → 𝔐.N} {a m₀ : 𝔐.N}
    (hΘ : 𝔐.Definable (𝚺⁰ 0) (fun w : Fin 3 → 𝔐.N ↦ Θ (w 0) (w 1) (w 2)))
    (hRΘ : ∀ i m, R i m ↔ ∀ t, Θ i m t)
    (hμspec : ∀ s i, μ s i = s ∨ ∀ t < s, Θ i (μ s i) t)
    (hne : ∃ j < a, ∀ m < m₀ + 1, ¬R j m) :
    ∃ j < a, ∃ s, m₀ < μ s j := by
  obtain ⟨j, hj, hjR⟩ := hne
  have hnR (m : 𝔐.N) (hm : m < m₀ + 1) : ∃ t, ¬Θ j m t := by
    by_contra hcon
    push Not at hcon
    exact hjR m hm ((hRΘ _ _).2 hcon)
  obtain ⟨T, hT⟩ := RCA₀.bounding (R := fun m t ↦ ¬Θ j m t) hnR
  refine ⟨j, hj, T + (m₀ + 1), not_le.1 fun hle ↦ ?_⟩
  rcases hμspec (T + (m₀ + 1)) j with h2 | h2
  · exact absurd (h2 ▸ hle) (not_le.2 (lt_of_lt_of_le (lt_add_one m₀) le_add_self))
  · obtain ⟨t, ht, hΘt⟩ := hT _ (lt_succ_iff_le.2 hle)
    exact hΘt (h2 t (ht.trans_le le_self_add))

/-- **`RT¹_{<∞}` implies `BΠ⁰₁` over `RCA₀`.** Let `R i m ↔ ∀ t, Θ i m t` be a `Π⁰₁` relation that
is total on `[0, a)`, and suppose its witnesses are unbounded. Color the stage `s` by the leader
among the approximations `μ s i` to the least witnesses of `R i`, `i < a`
(`exists_approx`, `exists_leader`). An infinite set `H` of a single color `i₀` yields a bound `m₀`
on all `μ s j`, `j < a`: `μ s j` is nondecreasing, at most `μ s' i₀` at a later stage `s'` in `H`,
and at most a witness `m₀` of `R i₀`. But `R j` has no witness below `m₀ + 1` for some `j < a`, so
by `Σ⁰₁` bounding `μ s j > m₀` at a late stage. See the module documentation. -/
theorem bPi0_one (h : ∀ k, RT1 𝔐 k) : BPi0 1 𝔐 := by
  intro R hR a htot
  by_contra hne
  push Not at hne
  obtain ⟨Θ, hΘ, hRΘ⟩ := exists_pi01_normalForm hR
  obtain ⟨μ, ⟨G, hG, hGμ⟩, hμle, hμspec, hmono, hwit⟩ := exists_approx hΘ
  have hapos : 0 < a := by
    obtain ⟨i, hi, -⟩ := hne 0
    exact lt_of_le_of_lt (zero_le : (0 : 𝔐.N) ≤ i) hi
  obtain ⟨c, hcmem, hclt, hlead⟩ := exists_leader hG hGμ hμle hapos
  obtain ⟨H, hH, hinf, i0, hi0⟩ := h a c hcmem hclt
  have hi0a : i0 < a := by
    obtain ⟨n, hn, -⟩ := hinf 0
    exact hi0 n hn ▸ hclt n
  obtain ⟨m0, hm0⟩ := htot i0 hi0a
  -- `μ s i0` is bounded by the witness `m0`, hence so are all `μ s j`, `j < a`
  have hbd (s j : 𝔐.N) (hj : j < a) : μ s j ≤ m0 := by
    obtain ⟨s', hs', hss'⟩ := hinf s
    have := hlead s' j hj
    rw [hi0 s' hs'] at this
    exact (hmono j s s' hss'.le).trans (this.trans (hwit s' i0 m0 ((hRΘ _ _).1 hm0)))
  obtain ⟨j, hj, s, hlow⟩ := exists_late_large hΘ hRΘ hμspec (hne (m0 + 1))
  exact absurd (hbd s j hj) (not_le.2 hlow)

end RT1

/-- **Hirst's theorem** ([Hirst1987]): over `RCA₀`, `RT¹_{<∞}` implies `BΣ⁰₂`, by `BΠ⁰₁` and
[`bSigma0_succ_iff_bPi0`](##ReverseMath.bSigma0_succ_iff_bPi0). -/
theorem RT1.bSigma0_two [RCA₀ 𝔐] (h : ∀ k, RT1 𝔐 k) : BSigma0 2 𝔐 :=
  bSigma0_succ_iff_bPi0.2 (bPi0_one h)

namespace RCA₀

/-- **Hirst's theorem, both directions** ([Hirst1987]; [Hirschfeldt2014], Theorem 6.81): over
`RCA₀`, `RT¹_{<∞}` (`RT¹_k` for every `k` of the model) holds iff `BΣ⁰₂` does. -/
theorem rt1_all_iff_bSigma0_two [RCA₀ 𝔐] : (∀ k, RT1 𝔐 k) ↔ BSigma0 2 𝔐 :=
  ⟨RT1.bSigma0_two, BSigma0.rt1⟩

end RCA₀

/-! ## `SRT²₂` implies `BΣ⁰₂` -/

/-- **Pigeonhole principle** for infinite sets: a function of the model with values below `k`
on an infinite set `H` takes some value twice on `H`. The set `V` of the values that occur exists by
bounded `Σ⁰₁` comprehension, and by `Σ⁰₁` bounding every `v ∈ V` is already taken at some element of
`H` below a common bound `b`. An element of `H` beyond `b` repeats one of these values. -/
theorem RCA₀.exists_lt_apply_eq [RCA₀ 𝔐] {H : Set 𝔐.N} (hH : H ∈ 𝔐.sets) (hinf : IsInfinite H)
    {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) {k : 𝔐.N} (hck : ∀ n ∈ H, c n < k) :
    ∃ x ∈ H, ∃ y ∈ H, x < y ∧ c x = c y := by
  have hV := RCA₀.bounded_sigma01_comprehension (φ := fun v ↦ ∃ x, x ∈ H ∧ c x = v) k
  set V : Set 𝔐.N := {v | v < k ∧ ∃ x, x ∈ H ∧ c x = v}
  obtain ⟨b, hb⟩ := RCA₀.bounding (R := fun v x ↦ v ∉ V ∨ x ∈ H ∧ c x = v) (a := k)
    fun v _ ↦ by
      by_cases hv : v ∈ V
      · obtain ⟨-, x, hx⟩ := hv
        exact ⟨x, .inr hx⟩
      · exact ⟨0, .inl hv⟩
  obtain ⟨y, hy, hby⟩ := hinf b
  obtain ⟨x, hxb, hx | ⟨hx, hxy⟩⟩ := hb (c y) (hck y hy)
  · exact absurd ⟨hck y hy, y, hy, rfl⟩ hx
  · exact ⟨x, hx, y, hy, hxb.trans hby, hxy⟩

open Classical in
/-- **`SRT²₂` implies `RT¹_{<∞}` over `RCA₀`** ([CholakJockuschSlaman2001]; [Hirschfeldt2014],
Theorem 6.82). Given `c : ℕ → k`, color the pair `⟪x, y⟫` by `1` if `c x = c y` and by `0`
otherwise. If some color class is infinite, it is the homogeneous set. Otherwise the coloring of
pairs is stable with limit color `0`, and a homogeneous set for it has color `1` by the pigeonhole
principle (`RCA₀.exists_lt_apply_eq`), so `c` is constant on it. -/
theorem SRT2.rt1 [RCA₀ 𝔐] (h : SRT2 𝔐 2) (k : 𝔐.N) : RT1 𝔐 k := by
  intro c hc hck
  by_cases hx : ∃ x, IsInfinite {y | c y = c x}
  · obtain ⟨x, hx⟩ := hx
    exact ⟨_, RCA₀.setOf_mem, hx, c x, fun n hn ↦ hn⟩
  -- every color class is bounded, so the coloring `d` of pairs is stable
  simp only [IsInfinite, not_exists, not_forall, Set.mem_ofPred_eq, not_and, not_lt] at hx
  set d : 𝔐.N → 𝔐.N := fun p ↦ if c (π₁ p) = c (π₂ p) then 1 else 0 with hd
  have hd1 (x y : 𝔐.N) : d ⟪x, y⟫ = 1 ↔ c x = c y := by simp [hd]
  have hstable : Model.IsStable d := fun x ↦ by
    obtain ⟨m, hm⟩ := hx x
    have hne {y : 𝔐.N} (hy : x + m + 1 ≤ y) : d ⟪x, y⟫ = 0 := by
      have : c x ≠ c y := fun he ↦ absurd (hm y he.symm)
        (not_le.2 (le_add_self.trans_lt (lt_iff_succ_le.2 hy)))
      simp [hd, this]
    exact ⟨x + m + 1, le_self_add.trans_lt (lt_add_one _), fun j hj ↦
      (hne hj.le).trans (hne le_rfl).symm⟩
  obtain ⟨H, hH, hinf, a, ha⟩ := h d RCA₀.fun_mem (fun i j _ ↦ by
    simp only [hd]
    split_ifs
    · exact one_lt_two
    · exact Arithmetic.two_pos) hstable
  obtain ⟨x, hxH, y, hyH, hxy, hcxy⟩ := RCA₀.exists_lt_apply_eq hH hinf hc fun n _ ↦ hck n
  have ha1 : a = 1 := (ha x hxH y hyH hxy).symm.trans ((hd1 x y).2 hcxy)
  refine ⟨H, hH, hinf, c x, fun n hn ↦ ?_⟩
  rcases lt_trichotomy n x with hnx | rfl | hnx
  · exact (hd1 n x).1 ((ha n hn x hxH hnx).trans ha1)
  · rfl
  · exact ((hd1 x n).1 ((ha x hxH n hn hnx).trans ha1)).symm

/-- **`SRT²₂` implies `BΣ⁰₂` over `RCA₀`** ([CholakJockuschSlaman2001]; [Hirschfeldt2014], §6.8),
through `RT¹_{<∞}` (`SRT2.rt1`) and Hirst's theorem. -/
theorem SRT2.bSigma0_two [RCA₀ 𝔐] (h : SRT2 𝔐 2) : BSigma0 2 𝔐 := RT1.bSigma0_two h.rt1

/-- **`RT²₂` implies `BΣ⁰₂` over `RCA₀`** ([Hirst1987]; [Hirschfeldt2014], §6.8), as `RT²₂`
implies `SRT²₂`. -/
theorem RT2.bSigma0_two [RCA₀ 𝔐] (h : RT2 𝔐 2) : BSigma0 2 𝔐 := h.srt2.bSigma0_two

/-- `RCA₀ + BΣ⁰₂` proves `RT¹_k` for every `k` of the model, that is `RT¹_{<∞}`. -/
theorem bSigma0_two_entails_rt1 :
    (fun 𝔐 ↦ RCA₀ 𝔐 ∧ BSigma0 2 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT1 𝔐 k :=
  fun _ ⟨h, hB⟩ ↦ ⟨h, BSigma0.rt1 hB⟩

/-- `RCA₀ + RT¹_{<∞}` proves `BΣ⁰₂`, the converse of
[`bSigma0_two_entails_rt1`](##ReverseMath.bSigma0_two_entails_rt1). -/
theorem rt1_all_entails_bSigma0_two :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT1 𝔐 k) ⊨ₛ fun 𝔐 ↦ RCA₀ 𝔐 ∧ BSigma0 2 𝔐 :=
  fun _ ⟨h, hk⟩ ↦ ⟨h, RT1.bSigma0_two hk⟩

/-- `RCA₀ + SRT²₂` proves `BΣ⁰₂`. -/
theorem srt2_entails_bSigma0_two :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SRT2 𝔐 2) ⊨ₛ fun 𝔐 ↦ RCA₀ 𝔐 ∧ BSigma0 2 𝔐 :=
  fun _ ⟨h, hs⟩ ↦ ⟨h, hs.bSigma0_two⟩

/-- `RCA₀ + RT²₂` proves `BΣ⁰₂`. -/
theorem rt2_entails_bSigma0_two :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 2) ⊨ₛ fun 𝔐 ↦ RCA₀ 𝔐 ∧ BSigma0 2 𝔐 :=
  fun _ ⟨h, hr⟩ ↦ ⟨h, hr.bSigma0_two⟩

end ReverseMath
