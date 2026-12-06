module

public import ReverseMath.Principles.Ramsey
public import ReverseMath.RCA0.NormalForm

/-!
# Hirst's theorem

Over `RCA₀`, Ramsey's theorem for colorings of numbers with any number `k` of colors of the model,
`RT¹_{<∞}`, is equivalent to the bounding scheme `BΣ⁰₂` ([Hirst1987]; [Hirschfeldt2014]).
Both directions are in this file.

## Main results

* `BSigma0.rt1`: over `RCA₀`, `BΣ⁰₂` implies `RT¹_{<∞}`, the easy direction.
* `RT1.bPi0_one`: over `RCA₀`, `RT¹_{<∞}` implies `BΠ⁰₁`.
* `RT1.bSigma0_two`: over `RCA₀`, `RT¹_{<∞}` implies `BΣ⁰₂`, the hard direction.
* `RCA₀.rt1_all_iff_bSigma0_two`: **Hirst's theorem**, `RT¹_{<∞} ↔ BΣ⁰₂` over `RCA₀`.
* `bSigma0_two_entails_rt1`, `rt1_all_entails_bSigma0_two`: the two directions as `⊨ₛ`
  statements, written with the model in the form `∃ _ : RCA₀ 𝔐, P 𝔐` as in
  [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey).

## Implementation notes

* **`BΣ⁰₂ → RT¹_{<∞}`.** If no color class were unbounded, each color `i < k` would have a bound
  after which it does not occur. This relation is `Π⁰₁`, so by `BΠ⁰₁` (equivalent to `BΣ⁰₂`) the
  bounds are bounded, which is absurd for the color of the bound itself.
* **`RT¹_{<∞} → BΠ⁰₁`.** Let `R` be a `Π⁰₁` relation, `R i m ↔ ∀ t, Θ i m t` with `Θ` bounded,
  that is total on `[0, a)`. If its witnesses were not bounded, the following coloring with `a`
  colors has no infinite homogeneous set. At stage `s` let `μ s i` be the least `m ≤ s` such that
  `m = s` or `Θ i m t` holds for all `t < s`. It is nondecreasing in `s` and bounded by every
  witness of `R i`. The color of `s` is the least `i < a` for which `μ s i` is maximal among the
  `μ s j`, `j < a`. If a color `i` occurred infinitely often, then for every `j < a` and every
  stage `s`, `μ s j ≤ μ s' j ≤ μ s' i ≤ m` for a later stage `s'` of color `i` and a witness `m` of
  `R i`; so all `R j` have witnesses below `m + 1` by `Σ⁰₁` bounding, contrary to the assumption.
  The coloring is a function of the model because `μ` is defined by bounded search, so its graph
  is `Δ⁰₁`. Only `RT¹_a` for the given `a` is used.
* **`BΠ⁰₁ → BΣ⁰₂`** is [`bSigma0_succ_iff_bPi0`](##ReverseMath.bSigma0_succ_iff_bPi0).

## See also

* [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): the principles `RT¹`, `RT²` and
  `RCA₀ ⊢ RT¹_k` for standard `k`.
* [`Theories.Collection`](##ReverseMath.Theories.Collection): the bounding schemes.

## References

* [Hirst1987]
* [Hirschfeldt2014]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## `BΣ⁰₂` implies `RT¹_{<∞}` -/

variable {𝔐 : Model.{u}}

/-- **`BΣ⁰₂` implies `RT¹_{<∞}` over `RCA₀`**, the easy direction of Hirst's theorem. If no color
class `{n | c n = i}`, `i < k`, were unbounded, it would be homogeneous, so each `i < k` has a
bound `m` with `c n ≠ i` for `n > m`. This relation is `Π⁰₁`, so by `BΠ⁰₁`, equivalent to `BΣ⁰₂`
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

/-- **`RT¹_{<∞}` implies `BΠ⁰₁` over `RCA₀`.** The proof uses a coloring of the stages `s` with `a`
colors, where `a` bounds the totality of the relation: the color of `s` is the least `i < a`
whose approximation `μ s i` to the least witness is largest among the `μ s j`, `j < a`. See the
module documentation. -/
theorem RT1.bPi0_one [RCA₀ 𝔐] (h : ∀ k, RT1 𝔐 k) : BPi0 1 𝔐 := by
  intro R hR a htot
  by_contra hne
  push Not at hne
  -- normal form
  obtain ⟨Θ, hΘ, hRΘ⟩ : ∃ Θ : 𝔐.N → 𝔐.N → 𝔐.N → Prop,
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
  obtain ⟨P, hP, hPdef⟩ : ∃ P : 𝔐.N → 𝔐.N → 𝔐.N → Prop,
      𝔐.Definable (𝚺⁰ 0) (fun w : Fin 3 → 𝔐.N ↦ P (w 0) (w 1) (w 2)) ∧
        ∀ s i v, P s i v ↔ v ≤ s ∧ (v = s ∨ ∀ t < s, Θ i v t) :=
    ⟨fun s i v ↦ v ≤ s ∧ (v = s ∨ ∀ t < s, Θ i v t), by rm_definability, fun _ _ _ ↦ Iff.rfl⟩
  have hex : ∀ s i, ∃ v, P s i v ∧ ∀ y < v, ¬P s i y := fun s i ↦
    RCA₀.least_number (P := P s i) (a := s) ((hPdef _ _ _).2 ⟨le_rfl, .inl rfl⟩)
  choose μ hμ hμmin using hex
  have hμle (s i : 𝔐.N) : μ s i ≤ s := ((hPdef _ _ _).1 (hμ s i)).1
  have huniq {s i w : 𝔐.N} (hw : P s i w) (hmin : ∀ y < w, ¬P s i y) : w = μ s i := by
    rcases lt_trichotomy w (μ s i) with h | h | h
    · exact absurd hw (hμmin s i w h)
    · exact h
    · exact absurd (hμ s i) (hmin _ h)
  -- the leader at stage `s`: the least `i < a` with `μ s j ≤ μ s i` for all `j < a`
  obtain ⟨Q, hQ, hQdef⟩ : ∃ Q : 𝔐.N → 𝔐.N → Prop,
      𝔐.Definable (𝚺⁰ 0) (fun w : Fin 2 → 𝔐.N ↦ Q (w 0) (w 1)) ∧
        ∀ s i, Q s i ↔ i < a ∧ ∃ w ≤ s, (P s i w ∧ ∀ y < w, ¬P s i y) ∧
          ∀ j < a, ∃ v ≤ w, P s j v ∧ ∀ y < v, ¬P s j y :=
    ⟨fun s i ↦ i < a ∧ ∃ w ≤ s, (P s i w ∧ ∀ y < w, ¬P s i y) ∧
          ∀ j < a, ∃ v ≤ w, P s j v ∧ ∀ y < v, ¬P s j y, by rm_definability, fun _ _ ↦ Iff.rfl⟩
  have hQiff (s i : 𝔐.N) : Q s i ↔ i < a ∧ ∀ j < a, μ s j ≤ μ s i := by
    rw [hQdef]
    refine and_congr_right fun hi ↦ ⟨?_, fun hmax ↦ ?_⟩
    · rintro ⟨w, -, ⟨hw, hwmin⟩, hj⟩ j hj'
      obtain ⟨v, hv, hv', hvmin⟩ := hj j hj'
      rw [← huniq hv' hvmin, ← huniq hw hwmin]
      exact hv
    · exact ⟨μ s i, hμle s i, ⟨hμ s i, hμmin s i⟩,
        fun j hj ↦ ⟨μ s j, hmax j hj, hμ s j, hμmin s j⟩⟩
  have hapos : 0 < a := by
    obtain ⟨i, hi, -⟩ := hne 0
    exact lt_of_le_of_lt (zero_le : (0 : 𝔐.N) ≤ i) hi
  have hlead (s : 𝔐.N) : ∃ i, Q s i ∧ ∀ y < i, ¬Q s y := by
    -- the least bound `w` for all `μ s j`, `j < a`
    obtain ⟨W, hW, hWdef⟩ : ∃ W : 𝔐.N → 𝔐.N → Prop,
        𝔐.Definable (𝚺⁰ 0) (fun w : Fin 2 → 𝔐.N ↦ W (w 0) (w 1)) ∧
          ∀ s w, W s w ↔ ∀ j < a, ∃ v ≤ w, P s j v ∧ ∀ y < v, ¬P s j y :=
      ⟨fun s w ↦ ∀ j < a, ∃ v ≤ w, P s j v ∧ ∀ y < v, ¬P s j y, by rm_definability,
        fun _ _ ↦ Iff.rfl⟩
    have hWiff (w : 𝔐.N) : W s w ↔ ∀ j < a, μ s j ≤ w := by
      rw [hWdef]
      refine forall₂_congr fun j hj ↦ ⟨fun ⟨v, hv, hv', hvmin⟩ ↦ ?_, fun h ↦ ?_⟩
      · rw [← huniq hv' hvmin]
        exact hv
      · exact ⟨μ s j, h, hμ s j, hμmin s j⟩
    obtain ⟨w0, hw0, hw0min⟩ := RCA₀.least_number (P := W s) (a := s)
      ((hWiff s).2 fun j _ ↦ hμle s j)
    have hex : ∃ i, i < a ∧ ∀ j < a, μ s j ≤ μ s i := by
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
        have hj1 : μ s j = w + 1 :=
          le_antisymm ((hWiff _).1 hw0 j hj) (lt_iff_succ_le.mp hwj)
        exact ⟨j, hj, fun j' hj' ↦ hj1 ▸ (hWiff _).1 hw0 j' hj'⟩
    obtain ⟨i, hi⟩ := hex
    exact RCA₀.least_number (P := Q s) (a := i) ((hQiff s i).2 hi)
  choose c hc hcmin using hlead
  have hcfun : Model.DefinableFn (k := 1) fun v ↦ c (v 0) := RCA₀.definableFn_of_least hc hcmin
  have hcmem : c ∈ 𝔐.funs := RCA₀.fun_mem
  have hclt (s : 𝔐.N) : c s < a := ((hQiff _ _).1 (hc s)).1
  obtain ⟨H, hH, hinf, i0, hi0⟩ := h a c hcmem hclt
  have hi0a : i0 < a := by
    obtain ⟨n, hn, -⟩ := hinf 0
    exact hi0 n hn ▸ hclt n
  obtain ⟨m0, hm0⟩ := htot i0 hi0a
  -- `μ s i` is nondecreasing in the stage `s`
  have hmono (i : 𝔐.N) {s s' : 𝔐.N} (hss : s ≤ s') : μ s i ≤ μ s' i := by
    by_cases hv : s ≤ μ s' i
    · exact (hμle s i).trans hv
    · push Not at hv
      have hv' := (hPdef _ _ _).1 (hμ s' i)
      rcases hv'.2 with h1 | h1
      · exact absurd (hss.trans h1.ge) (not_le.2 hv)
      · refine not_lt.1 fun hlt ↦ hμmin s i _ hlt ?_
        exact (hPdef _ _ _).2 ⟨hv.le, .inr fun t ht ↦ h1 t (ht.trans_le hss)⟩
  -- `μ s i0` is bounded by the witness `m0`
  have hup (s : 𝔐.N) : μ s i0 ≤ m0 := by
    by_cases hs : m0 ≤ s
    · refine not_lt.1 fun hlt ↦ hμmin s i0 _ hlt ((hPdef _ _ _).2 ⟨hs, ?_⟩)
      rcases hs.lt_or_eq with hs | hs
      · exact .inr fun t _ ↦ (hRΘ _ _).1 hm0 t
      · exact .inl hs
    · exact (hμle s i0).trans (not_le.1 hs).le
  -- hence all `μ s j`, `j < a`, are bounded by `m0`
  have hbd (s j : 𝔐.N) (hj : j < a) : μ s j ≤ m0 := by
    obtain ⟨s', hs', hss'⟩ := hinf s
    have hQ' := (hQiff _ _).1 (hi0 s' hs' ▸ hc s')
    exact (hmono j hss'.le).trans ((hQ'.2 j hj).trans (hup s'))
  obtain ⟨j, hj, hjR⟩ := hne (m0 + 1)
  have hnR (m : 𝔐.N) (hm : m < m0 + 1) : ∃ t, ¬Θ j m t := by
    by_contra hcon
    push Not at hcon
    exact hjR m hm ((hRΘ _ _).2 hcon)
  obtain ⟨T, hT⟩ := RCA₀.bounding (R := fun m t ↦ ¬Θ j m t) hnR
  have hlow : m0 < μ (T + (m0 + 1)) j := by
    refine not_le.1 fun hle ↦ ?_
    have h1 := (hPdef _ _ _).1 (hμ (T + (m0 + 1)) j)
    rcases h1.2 with h2 | h2
    · exact absurd (h2 ▸ hle) (not_le.2 (lt_of_lt_of_le (lt_add_one m0) le_add_self))
    · obtain ⟨t, ht, hΘt⟩ := hT _ (lt_succ_iff_le.2 hle)
      exact hΘt (h2 t (ht.trans_le le_self_add))
  exact absurd (hbd _ j hj) (not_le.2 hlow)

/-- **Hirst's theorem** ([Hirst1987]): over `RCA₀`, `RT¹_{<∞}` implies `BΣ⁰₂`, by `BΠ⁰₁` and
[`bSigma0_succ_iff_bPi0`](##ReverseMath.bSigma0_succ_iff_bPi0). -/
theorem RT1.bSigma0_two [RCA₀ 𝔐] (h : ∀ k, RT1 𝔐 k) : BSigma0 2 𝔐 :=
  bSigma0_succ_iff_bPi0.2 (RT1.bPi0_one h)

namespace RCA₀

/-- **Hirst's theorem, both directions** ([Hirst1987]; [Hirschfeldt2014]): over `RCA₀`,
`RT¹_{<∞}` (`RT¹_k` for every `k` of the model) holds iff `BΣ⁰₂` does. -/
theorem rt1_all_iff_bSigma0_two [RCA₀ 𝔐] : (∀ k, RT1 𝔐 k) ↔ BSigma0 2 𝔐 :=
  ⟨RT1.bSigma0_two, BSigma0.rt1⟩

end RCA₀

/-- `RCA₀ + BΣ⁰₂` proves `RT¹_k` for every `k` of the model, that is `RT¹_{<∞}`. -/
theorem bSigma0_two_entails_rt1 :
    (fun 𝔐 ↦ RCA₀ 𝔐 ∧ BSigma0 2 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT1 𝔐 k :=
  fun _ ⟨h, hB⟩ ↦ ⟨h, BSigma0.rt1 hB⟩

/-- `RCA₀ + RT¹_{<∞}` proves `BΣ⁰₂`, the converse of
[`bSigma0_two_entails_rt1`](##ReverseMath.bSigma0_two_entails_rt1). -/
theorem rt1_all_entails_bSigma0_two :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT1 𝔐 k) ⊨ₛ fun 𝔐 ↦ RCA₀ 𝔐 ∧ BSigma0 2 𝔐 :=
  fun _ ⟨h, hk⟩ ↦ ⟨h, RT1.bSigma0_two hk⟩

end ReverseMath
