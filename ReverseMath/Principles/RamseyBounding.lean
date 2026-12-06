module

public import ReverseMath.Principles.Ramsey

/-!
# Hirst's theorem and `ADS` with sequences as functions

Two completions of [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): the reversal
`RT¹_{<∞} → BΣ⁰₂` (Hirst's theorem) and the equivalence of the set and the function formulations
of `ADS`.

## Main definitions

* `ADSFun 𝔐`: `ADS` with sequences as functions. Every infinite linear ordering `X ∈ 𝔐.sets` has
  a function `f ∈ 𝔐.funs` that is ascending (`f n <_X f (n + 1)` for all `n`) or descending
  (`f (n + 1) <_X f n`).
* `Model.revOrd X`: the reversed ordering `⟪i, j⟫ ∈ revOrd X ↔ ⟪j, i⟫ ∈ X`.

## Main results

* `RT1.bPi0_one`: over `RCA₀`, `RT¹_{<∞}` implies `BΠ⁰₁`.
* `RT1.bSigma0_two`, `rt1_all_iff_bSigma0_two`: **Hirst's theorem** ([Hirst1987]; also
  [Hirschfeldt2014]). Over `RCA₀`, `RT¹_{<∞}` is equivalent to `BΣ⁰₂`; the other direction is
  [`BSigma0.rt1`](##ReverseMath.BSigma0.rt1).
* `rt1_all_entails_bSigma0_two`: the same as a `⊨ₛ` statement, in the style of
  [`bSigma0_two_entails_rt1`](##ReverseMath.bSigma0_two_entails_rt1).
* `ADS.adsFun`, `ADSFun.ads`, `ads_iff_adsFun`: over `RCA₀`, `ADS` and `ADSFun` are equivalent.
* `ads_entails_adsFun`, `adsFun_entails_ads`: the same as `⊨ₛ` statements.

## Implementation notes

* **Hirst's theorem.** Let `R` be a `Π⁰₁` relation, `R i m ↔ ∀ t, Θ i m t` with `Θ` bounded,
  that is total on `[0, a)`. If its witnesses were not bounded, the following coloring with `a`
  colors has no infinite homogeneous set. At stage `s` let `μ s i` be the least `m ≤ s` such that
  `m = s` or `Θ i m t` holds for all `t < s`. It is nondecreasing in `s` and bounded by every
  witness of `R i`. The color of `s` is the least `i < a` for which `μ s i` is maximal among the
  `μ s j`, `j < a`. If a color `i` occurred infinitely often, then for every `j < a` and every
  stage `s`, `μ s j ≤ μ s' j ≤ μ s' i ≤ m` for a later stage `s'` of color `i` and a witness `m` of
  `R i`; so all `R j` have witnesses below `m + 1` by `Σ⁰₁` bounding, contrary to the assumption.
  The coloring is a function of the model because `μ` is defined by bounded search, so its graph
  is `Δ⁰₁`. Only `RT¹_a` for the given `a` is used. The step `BΠ⁰₁ → BΣ⁰₂` is
  [`bSigma0_succ_iff_bPi0`](##ReverseMath.bSigma0_succ_iff_bPi0).
* **`ADS` with functions.** From an infinite ascending or descending set, primitive recursion
  gives the increasing enumeration `f`, whose consecutive values are `X`-ordered. Conversely, if
  `f` is `X`-ascending, either its range is bounded, which is impossible because a bounded range is
  a finite linear ordering with a greatest element (`RCA₀.exists_max_of_bounded`), or the record
  values of `f` (the `f n` above all earlier values) form an infinite `Δ⁰₁` set that is
  `X`-ascending by transitivity (`RCA₀.exists_ascending_set`). The descending case is the ascending
  case for `Model.revOrd X`. This is the argument of
  [`RCA₀.wf_of_exists_minimal`](##ReverseMath.RCA₀.wf_of_exists_minimal).

## See also

* [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): the principles and the implication
  `BΣ⁰₂ → RT¹_{<∞}`.
* [`Theories.Collection`](##ReverseMath.Theories.Collection): the bounding schemes.
* [`Principles.Ordering`](##ReverseMath.Principles.Ordering): `LO`, `field` and `OrdLT`.

## References

* [Simpson2009]
* [Hirschfeldt2014]
* [Hirst1987]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Hirst's theorem -/

variable {𝔐 : Model.{u}}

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

/-- **Hirst's theorem, both directions** ([Hirst1987]; [Hirschfeldt2014]): over `RCA₀`,
`RT¹_{<∞}` (`RT¹_k` for every `k` of the model) holds iff `BΣ⁰₂` does. -/
theorem rt1_all_iff_bSigma0_two [RCA₀ 𝔐] : (∀ k, RT1 𝔐 k) ↔ BSigma0 2 𝔐 :=
  ⟨RT1.bSigma0_two, BSigma0.rt1⟩

/-- `RCA₀ + RT¹_{<∞}` proves `BΣ⁰₂`, the converse of
[`bSigma0_two_entails_rt1`](##ReverseMath.bSigma0_two_entails_rt1). -/
theorem rt1_all_entails_bSigma0_two :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT1 𝔐 k) ⊨ₛ fun 𝔐 ↦ RCA₀ 𝔐 ∧ BSigma0 2 𝔐 :=
  fun _ ⟨h, hk⟩ ↦ ⟨h, RT1.bSigma0_two hk⟩

/-! ## `ADS` with sequences as functions -/

variable (𝔐) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `ADSFun` holds in `𝔐`: every infinite linear ordering `X ∈ 𝔐.sets` has a function `f ∈ 𝔐.funs`
that is ascending (`f n <_X f (n + 1)`) or descending (`f (n + 1) <_X f n`). This is `ADS` with
sequences as functions rather than sets ([`ADS`](##ReverseMath.ADS)). -/
def ADSFun : Prop :=
  ∀ X ∈ 𝔐.sets, Model.LO X → IsInfinite (Model.field X) →
    ∃ f ∈ 𝔐.funs, (∀ n, Model.OrdLT X (f n) (f (n + 1))) ∨ (∀ n, Model.OrdLT X (f (n + 1)) (f n))

variable {𝔐}

namespace RCA₀

open Model

variable [RCA₀ 𝔐] {X R : Set 𝔐.N}

/-- **A bounded nonempty set of the field of a linear ordering has a greatest element.** By
induction on the bound `b`, over the bounded statement "if `R` has an element below `c`, it has an
`X`-greatest one among its elements below `c`". -/
theorem exists_max_of_bounded (hX : X ∈ 𝔐.sets) (hR : R ∈ 𝔐.sets) (hlo : LO X)
    (hRX : R ⊆ field X) (b : 𝔐.N) (hb : ∃ x < b, x ∈ R) :
    ∃ y < b, y ∈ R ∧ ∀ z < b, z ∈ R → ⟪z, y⟫ ∈ X := by
  refine (induction (P := fun c ↦ (∃ x < c, x ∈ R) → ∃ y < c, y ∈ R ∧ ∀ z < c, z ∈ R → ⟪z, y⟫ ∈ X)
    (fun ⟨x, hx, _⟩ ↦ absurd hx (by simp)) (fun c ih hex ↦ ?_) b) hb
  have hcl : ∀ z < c + 1, z ≠ c → z < c := fun z hz hne ↦
    ((lt_succ_iff_le.1 hz).lt_or_eq).resolve_right hne
  by_cases hc : c ∈ R
  · by_cases hex' : ∃ x < c, x ∈ R
    · obtain ⟨y, hy, hyR, hy'⟩ := ih hex'
      rcases hlo.total (hRX hyR) (hRX hc) with h | h
      · refine ⟨c, lt_add_one c, hc, fun z hz hzR ↦ ?_⟩
        by_cases hzc : z = c
        · rw [hzc]; exact (show ⟪c, c⟫ ∈ X from hRX hc)
        · exact hlo.trans (hy' z (hcl z hz hzc) hzR) h
      · exact ⟨y, hy.trans (lt_add_one c), hyR, fun z hz hzR ↦ by
          by_cases hzc : z = c
          · exact hzc ▸ h
          · exact hy' z (hcl z hz hzc) hzR⟩
    · refine ⟨c, lt_add_one c, hc, fun z hz hzR ↦ ?_⟩
      by_cases hzc : z = c
      · rw [hzc]; exact (show ⟪c, c⟫ ∈ X from hRX hc)
      · exact absurd ⟨z, hcl z hz hzc, hzR⟩ hex'
  · obtain ⟨x, hx, hxR⟩ := hex
    have hxc : x < c := hcl x hx (fun h ↦ hc (h ▸ hxR))
    obtain ⟨y, hy, hyR, hy'⟩ := ih ⟨x, hxc, hxR⟩
    exact ⟨y, hy.trans (lt_add_one c), hyR, fun z hz hzR ↦
      hy' z (hcl z hz (fun h ↦ hc (h ▸ hzR))) hzR⟩


/-- **An `X`-ascending function gives an `X`-ascending set** in `RCA₀`: if `f n <_X f (n + 1)` for
all `n`, there is an infinite set `H ∈ 𝔐.sets` in the field of `X` with `i <_X j` for all `i < j`
in `H`. A bounded range of `f` would be a finite set with a greatest element
(`exists_max_of_bounded`), which is impossible. Otherwise `H` is the `Δ⁰₁` set of record values
`f n`, larger than all `f m` with `m < n`. -/
theorem exists_ascending_set (hX : X ∈ 𝔐.sets) (hlo : LO X) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hasc : ∀ n, OrdLT X (f n) (f (n + 1))) :
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ field X ∧ ∀ i ∈ H, ∀ j ∈ H, i < j → OrdLT X i j := by
  have hfield (n : 𝔐.N) : f n ∈ field X := hlo.ordLT_left_mem_field (hasc n)
  have hlt (n k : 𝔐.N) (hnk : n < k) : OrdLT X (f n) (f k) := by
    refine (induction (P := fun k ↦ n < k → OrdLT X (f n) (f k)) (fun h ↦ absurd h (by simp))
      (fun k ih h ↦ ?_) k) hnk
    rcases lt_or_eq_of_le (le_iff_lt_succ.2 h) with h | rfl
    · exact hlo.ordLT_trans (ih h) (hasc k)
    · exact hasc n
  by_cases hb : ∃ b, ∀ n, f n < b
  · exfalso
    obtain ⟨b, hb⟩ := hb
    have hRs := bounded_sigma01_comprehension (φ := fun i ↦ ∃ n, f n = i) b
    obtain ⟨y, -, ⟨-, n, rfl⟩, hmax⟩ := exists_max_of_bounded hX hRs hlo
      (fun _ ⟨_, n, hn⟩ ↦ hn ▸ hfield n) b ⟨f 0, hb 0, hb 0, 0, rfl⟩
    have h1 := hmax (f (n + 1)) (hb _) ⟨hb _, n + 1, rfl⟩
    exact (hasc n).2 (hlo.antisymm (hasc n).1 h1)
  · push Not at hb
    have hfirst (i : 𝔐.N) : ∃ n, i ≤ f n ∧ ∀ m < n, f m < i := by
      obtain ⟨n, hn⟩ := hb i
      obtain ⟨n, hn, hmin⟩ := least_number (P := fun n ↦ i ≤ f n) hn
      exact ⟨n, hn, fun m hm ↦ not_le.1 (hmin m hm)⟩
    let R (i : 𝔐.N) : Prop := ∃ n, f n = i ∧ ∀ m < n, f m < i
    have hRiff (i : 𝔐.N) : R i ↔ ∀ n, i ≤ f n → (∀ m < n, f m < i) → f n = i := by
      constructor
      · rintro ⟨n₀, rfl, hn₀⟩ n hn hmin
        rcases lt_trichotomy n n₀ with h | rfl | h
        · exact absurd hn (not_le.2 (hn₀ n h))
        · rfl
        · exact absurd (hmin n₀ h) (_root_.lt_irrefl _)
      · intro H
        obtain ⟨n, hn, hmin⟩ := hfirst i
        exact ⟨n, H n hn hmin, hmin⟩
    have hRπ : 𝔐.DefinablePred (𝚷⁰ 1) R :=
      (show 𝔐.DefinablePred (𝚷⁰ 1) fun i ↦ ∀ n, i ≤ f n → (∀ m < n, f m < i) → f n = i by
        rm_definability).of_iff fun v ↦ (hRiff (v 0)).symm
    have hRs : {i | R i} ∈ 𝔐.sets := setOf_mem (P := R) (by rm_definability) hRπ
    refine ⟨{i | R i}, hRs, fun b ↦ ?_, fun _ ⟨n, hn, _⟩ ↦ hn ▸ hfield n, ?_⟩
    · obtain ⟨n, hn, hmin⟩ := hfirst (b + 1)
      exact ⟨f n, ⟨n, rfl, fun m hm ↦ lt_of_lt_of_le (hmin m hm) hn⟩,
        lt_of_lt_of_le (lt_add_one b) hn⟩
    · rintro i ⟨n, rfl, hn⟩ j ⟨k, rfl, hk⟩ hij
      refine hlt n k ?_
      rcases lt_trichotomy n k with h | rfl | h
      · exact h
      · exact absurd hij (_root_.lt_irrefl _)
      · exact absurd (hn k h) (not_lt.2 hij.le)

end RCA₀

namespace Model

variable {X : Set 𝔐.N} {i j : 𝔐.N}

/-- The reversed ordering: `⟪i, j⟫ ∈ revOrd X` iff `⟪j, i⟫ ∈ X`. -/
def revOrd (X : Set 𝔐.N) : Set 𝔐.N := {p | ⟪π₂ p, π₁ p⟫ ∈ X}

/-- Membership in the reversed ordering. -/
lemma pair_mem_revOrd : ⟪i, j⟫ ∈ revOrd X ↔ ⟪j, i⟫ ∈ X := by simp [revOrd]

/-- Reversing an ordering keeps its field. -/
lemma field_revOrd : field (revOrd X) = field X := by
  ext i
  simp [field, pair_mem_revOrd]

/-- `i <` in the reversed ordering is `>` in the original one. -/
lemma ordLT_revOrd : OrdLT (revOrd X) i j ↔ OrdLT X j i := by
  simp [OrdLT, pair_mem_revOrd, eq_comm]

/-- The reverse of a linear ordering is a linear ordering. -/
lemma LO.revOrd (hX : LO X) : LO (revOrd X) where
  left_mem_field h := by rw [field_revOrd]; exact hX.right_mem_field (pair_mem_revOrd.1 h)
  right_mem_field h := by rw [field_revOrd]; exact hX.left_mem_field (pair_mem_revOrd.1 h)
  antisymm h h' := (hX.antisymm (pair_mem_revOrd.1 h) (pair_mem_revOrd.1 h')).symm
  trans h h' := pair_mem_revOrd.2 (hX.trans (pair_mem_revOrd.1 h') (pair_mem_revOrd.1 h))
  total hi hj := by
    rw [field_revOrd] at hi hj
    simpa only [pair_mem_revOrd, or_comm] using hX.total hi hj

end Model

/-- In `RCA₀`, the reverse of an ordering in the model is in the model. -/
lemma RCA₀.revOrd_mem [RCA₀ 𝔐] {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) : Model.revOrd X ∈ 𝔐.sets := by
  unfold Model.revOrd
  exact RCA₀.setOf_mem

/-- **`ADSFun` implies `ADS` over `RCA₀`**: an ascending function gives an ascending set
(`RCA₀.exists_ascending_set`); a descending function is ascending for the reversed ordering. -/
theorem ADSFun.ads [RCA₀ 𝔐] (h : ADSFun 𝔐) : ADS 𝔐 := by
  intro X hX hlo hinf
  obtain ⟨f, hf, hasc | hdesc⟩ := h X hX hlo hinf
  · obtain ⟨H, hH, hHinf, hHf, hH'⟩ := RCA₀.exists_ascending_set hX hlo hf hasc
    exact ⟨H, hH, hHinf, hHf, .inl hH'⟩
  · have hX' := RCA₀.revOrd_mem hX
    obtain ⟨H, hH, hHinf, hHf, hH'⟩ := RCA₀.exists_ascending_set hX' hlo.revOrd hf
      (fun n ↦ Model.ordLT_revOrd.2 (hdesc n))
    refine ⟨H, hH, hHinf, Model.field_revOrd (X := X) ▸ hHf, .inr fun i hi j hj hij ↦ ?_⟩
    exact Model.ordLT_revOrd.1 (hH' i hi j hj hij)

/-- **`ADS` implies `ADSFun` over `RCA₀`**: the increasing enumeration of an ascending or
descending set `H`, by primitive recursion with `f (n + 1)` the least element of `H` above `f n`,
is an ascending or descending function. -/
theorem ADS.adsFun [RCA₀ 𝔐] (h : ADS 𝔐) : ADSFun 𝔐 := by
  intro X hX hlo hinf
  obtain ⟨H, hH, hHinf, hHf, hcase⟩ := h X hX hlo hinf
  obtain ⟨a, ha, -⟩ := hHinf 0
  obtain ⟨G, hG, hGmin⟩ : ∃ G : 𝔐.N → 𝔐.N, (∀ x, G x ∈ H ∧ x < G x) ∧
      ∀ x, ∀ y < G x, ¬(y ∈ H ∧ x < y) := by
    have hex (x : 𝔐.N) : ∃ y, (y ∈ H ∧ x < y) ∧ ∀ z < y, ¬(z ∈ H ∧ x < z) := by
      obtain ⟨y, hy, hxy⟩ := hHinf x
      exact RCA₀.least_number (P := fun y ↦ y ∈ H ∧ x < y) (a := y) ⟨hy, hxy⟩
    choose G hG hGmin using hex
    exact ⟨G, hG, hGmin⟩
  have hGfn : Model.DefinableFn (k := 1) fun v ↦ G (v 0) :=
    RCA₀.definableFn_of_least (P := fun x y ↦ y ∈ H ∧ x < y) hG hGmin
  obtain ⟨f, hf, hf0, hfS⟩ := RCA₀.primrec a (g := fun _ x ↦ G x)
  have hfH (n : 𝔐.N) : f n ∈ H :=
    RCA₀.induction (P := fun n ↦ f n ∈ H) (hf0 ▸ ha) (fun n hn ↦ by rw [hfS]; exact (hG _).1) n
  have hlt (n : 𝔐.N) : f n < f (n + 1) := by rw [hfS]; exact (hG _).2
  refine ⟨f, hf, ?_⟩
  rcases hcase with hasc | hdesc
  · exact .inl fun n ↦ hasc _ (hfH n) _ (hfH _) (hlt n)
  · exact .inr fun n ↦ hdesc _ (hfH n) _ (hfH _) (hlt n)

/-- **`ADS` and `ADSFun` are equivalent over `RCA₀`.** -/
theorem ads_iff_adsFun [RCA₀ 𝔐] : ADS 𝔐 ↔ ADSFun 𝔐 := ⟨ADS.adsFun, ADSFun.ads⟩

/-- Over `RCA₀`, `ADS` implies `ADSFun`. -/
theorem ads_entails_adsFun :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADSFun 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.adsFun⟩

/-- Over `RCA₀`, `ADSFun` implies `ADS`. -/
theorem adsFun_entails_ads :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADSFun 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.ads⟩

end ReverseMath
