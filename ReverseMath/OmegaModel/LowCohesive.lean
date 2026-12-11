module

public import ReverseMath.OmegaModel.LowModel
public import ReverseMath.OmegaModel.Separation
public import ReverseMath.Principles.Cohesiveness

/-!
# `WKL₀` does not prove cohesiveness or Ramsey's theorem for pairs

[`WKL₀`](##ReverseMath.WKL₀) proves neither `COH` nor the principles `ADS`, `CAC` and `RT²₂`, which
imply `COH` over `RCA₀`.

The countermodel is an ω-model of `WKL₀` all of whose sets are *low*: every set `Σ⁰₁` in one of them
is `Δ⁰₂` without parameters. `COH` says that every sequence of sets `R₀, R₁, …` has an infinite
*cohesive* set `C`: for each `e`, `C ⊆* Rₑ` or `C ⊆* Rₑᶜ`, where `⊆*` means inclusion up to finitely
many elements. There is a computable sequence without a low cohesive set ([JockuschStephan1993];
[CholakJockuschSlaman2001]; [Hirschfeldt2014], Theorem 6.34). The model contains this sequence, so
`COH` fails in it.

## Main results

* `Model.exists_sequence_avoiding_delta02`: a computable sequence `R` that diagonalizes against all
  `Δ⁰₂` sets.
* `Model.not_coh_of_low`: an ω-model of `RCA₀` all of whose sets are low does not satisfy `COH`.
* `not_wkl₀_entails_coh`, `not_wkl₀_entails_ads`, `not_wkl₀_entails_cac`, `not_wkl₀_entails_rt2`:
  `WKL₀` does not prove `COH`, `ADS`, `CAC` or `RT²₂`.

## Implementation notes

* **A cohesive set gives a `Δ⁰₂` set.** If `C` is infinite and cohesive for a computable sequence
  `R`, the set `{e | C ⊆* Rₑ}` is `Δ⁰₂` in `C`: it is `Σ⁰₂` in `C`, and so is its complement
  `{e | C ⊆* Rₑᶜ}`. If `C` is low, it is `Δ⁰₂` without parameters. It is therefore enough to find a
  computable `R` for which no `Δ⁰₂` set `A` has this form.
* **The diagonal sequence.** A `Σ⁰₂` set with index `a` is `{n | ∃ m, ¬Halts ⟪a, ⟪m, n⟫⟫}`. Such
  an `m` is a witness for `n`; a wrong candidate `m` is refuted at the stage where the computation
  is seen to halt. A `Δ⁰₂` set `A` has an index `e = ⟪a, b⟫`, with `a` an index of `A` and `b` an
  index of its complement as `Σ⁰₂` sets. At stage `s`, compare the least candidates for `e ∈ A` and
  for `e ∉ A` that are not refuted before stage `s`, and put `s` into `Rₑ` if the one for `e ∉ A` is
  smaller. For late stages the comparison gives the truth. So `Rₑ` is finite if `e ∈ A` and cofinite
  if `e ∉ A`, and `A ≠ {e | C ⊆* Rₑ}` for every infinite `C`.
* [Hirschfeldt2014] diagonalizes against the functions partial computable in `∅′` with their
  approximations `Φₑ^{∅′[s]}(e)[s]`. The sequence here is the same idea for `Σ⁰₂` definitions of
  sets, which need no oracle computations.
* `WKL₀ ⊬ RT²₂` is a theorem of [Hirst1987]. [Hirschfeldt2014], Corollary 6.12, derives it from a
  computable coloring of pairs with no infinite `Σ⁰₂` homogeneous set ([Jockusch1972]). Here it
  follows from `WKL₀ ⊬ COH` and `RT²₂ → COH`.

## See also

* [`OmegaModel.LowModel`](##ReverseMath.OmegaModel.LowModel): the ω-model of `WKL₀` of low sets.
* [`Principles.Cohesiveness`](##ReverseMath.Principles.Cohesiveness): `ADS` and `RT²₂` imply `COH`.

## References

* [CholakJockuschSlaman2001]
* [Hirschfeldt2014]
* [HirschfeldtShore2007]
* [Hirst1987]
* [Jockusch1972]
* [JockuschStephan1993]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-! ## A sequence that diagonalizes against the `Δ⁰₂` sets -/

/-- If every `m` has some `t` with `Θ t m`, then there is one bound `s` such that every `m ≤ n` has
such a `t < s`. -/
private lemma exists_stage {Θ : ℕ → ℕ → Prop} (h : ∀ m, ∃ t, Θ t m) (n : ℕ) :
    ∃ s, ∀ m ≤ n, ∃ t < s, Θ t m := by
  choose t ht using h
  refine ⟨(Finset.range (n + 1)).sup t + 1, fun m hm ↦ ⟨t m, ?_, ht m⟩⟩
  exact Nat.lt_succ_of_le (Finset.le_sup (f := t) (Finset.mem_range.2 (Nat.lt_succ_of_le hm)))

/-- **A computable sequence `R` that avoids all `Δ⁰₂` sets**: for every `Δ⁰₂` set `A` there is an
`e` such that the column `Rₑ` is finite if `e ∈ A`, and cofinite if `e ∉ A`.

With `e = ⟪a, b⟫` for indices `a` of `A` and `b` of its complement as `Σ⁰₂` sets
(`exists_not_halts_of_sigma02`), a stage `s` is in `Rₑ` if some `m < s` is not refuted before `s`
as a witness for `e ∉ A`, while all `m' ≤ m` are refuted before `s` as witnesses for `e ∈ A`. -/
theorem exists_sequence_avoiding_delta02 : ∃ R ∈ recSets, ∀ A : Set ℕ,
    (omega ∅).DeltaDefinablePred 2 (· ∈ A) → ∃ e, (e ∈ A → ∃ s₀, ∀ s > s₀, ⟪e, s⟫ ∉ R) ∧
      (e ∉ A → ∃ s₀, ∀ s > s₀, ⟪e, s⟫ ∈ R) := by
  -- `H p t`: the computation `p` halts, as seen at stage `t`
  obtain ⟨H, hH, hHalts⟩ := RCA₀.sigma01_normalForm₁ (𝔐 := REC) (definable_halts recSets)
  let R : Set ℕ := {x | ∃ m < π₂ x, (∀ t < π₂ x, ¬H ⟪π₂ (π₁ x), ⟪m, π₁ x⟫⟫ t) ∧
    ∀ m' < m + 1, ∃ t < π₂ x, H ⟪π₁ (π₁ x), ⟪m', π₁ x⟫⟫ t}
  have hR : R ∈ REC.sets := RCA₀.setOf_mem (𝔐 := REC)
  refine ⟨R, hR, fun A hA ↦ ?_⟩
  obtain ⟨a, ha⟩ := exists_not_halts_of_sigma02 hA.1
  obtain ⟨b, hb⟩ := exists_not_halts_of_sigma02 (X := Aᶜ) (Definable.not_sigma hA.2)
  set e := ⟪a, b⟫ with he
  have hmem (s : ℕ) : ⟪e, s⟫ ∈ R ↔ ∃ m < s, (∀ t < s, ¬H ⟪b, ⟪m, e⟫⟫ t) ∧
      ∀ m' < m + 1, ∃ t < s, H ⟪a, ⟪m', e⟫⟫ t := by
    simp [R, he]
  refine ⟨e, fun heA ↦ ?_, fun heA ↦ ?_⟩
  · -- the witness `m₀` for `e ∈ A` is never refuted; all witnesses for `e ∉ A` up to it are
    obtain ⟨m₀, hm₀⟩ := (ha e).1 heA
    have hall : ∀ m, ∃ t, H ⟪b, ⟪m, e⟫⟫ t := fun m ↦ (hHalts _).1 <| by
      by_contra hm
      exact (hb e).2 ⟨m, hm⟩ heA
    obtain ⟨s₀, hs₀⟩ := exists_stage hall m₀
    refine ⟨s₀, fun s hs hsR ↦ ?_⟩
    obtain ⟨m, -, hm, hm'⟩ := (hmem s).1 hsR
    rcases le_or_gt m m₀ with h | h
    · obtain ⟨t, ht, htH⟩ := hs₀ m h
      exact hm t (ht.trans hs) htH
    · obtain ⟨t, -, htH⟩ := hm' m₀ (h.trans (Nat.lt_succ_self m))
      exact hm₀ ((hHalts _).2 ⟨t, htH⟩)
  · -- the witness `m₀` for `e ∉ A` is never refuted; all witnesses for `e ∈ A` up to it are
    obtain ⟨m₀, hm₀⟩ := (hb e).1 heA
    have hall : ∀ m, ∃ t, H ⟪a, ⟪m, e⟫⟫ t := fun m ↦ (hHalts _).1 <| by
      by_contra hm
      exact heA ((ha e).2 ⟨m, hm⟩)
    obtain ⟨s₀, hs₀⟩ := exists_stage hall m₀
    refine ⟨s₀ + m₀, fun s hs ↦ (hmem s).2 ⟨m₀, by omega, fun t _ htH ↦
      hm₀ ((hHalts _).2 ⟨t, htH⟩), fun m' hm' ↦ ?_⟩⟩
    obtain ⟨t, ht, htH⟩ := hs₀ m' (Nat.le_of_lt_succ hm')
    exact ⟨t, by omega, htH⟩

/-! ## No low set is cohesive for the sequence -/

/-- An infinite set has an element beyond two given numbers. -/
private lemma exists_gt_and_gt {C : Set ℕ} (hinf : IsInfinite (V := ℕ) C) (a b : ℕ) :
    ∃ n ∈ C, a < n ∧ b < n := by
  obtain ⟨n, hn, hlt⟩ := hinf (max a b)
  exact ⟨n, hn, max_lt_iff.1 hlt⟩

/-- If `C` is infinite and cohesive for `R`, the set `{e | C ⊆* Rₑ}` is `Δ⁰₂` in `C` and `R`:
its complement is `{e | C ⊆* Rₑᶜ}`. -/
private lemma deltaDefinable_almostSubset {R C : Set ℕ} (hinf : IsInfinite (V := ℕ) C)
    (hC : IsCohesive (𝔐 := omega {C, R}) R C) :
    (omega {C, R}).DeltaDefinablePred 2 fun e ↦ AlmostSubset (𝔐 := omega {C, R}) C
      (column (𝔐 := omega {C, R}) R e) := by
  have hCs : C ∈ (omega {C, R}).sets := Set.mem_insert _ _
  have hRs : R ∈ (omega {C, R}).sets := Set.mem_insert_of_mem _ rfl
  have h₁ : (omega {C, R}).DefinablePred (𝚺⁰ 2) fun e ↦ ∃ m, ∀ n, n ∈ C → m < n → ⟪e, n⟫ ∈ R := by
    rm_definability
  have h₂ : (omega {C, R}).DefinablePred (𝚺⁰ 2) fun e ↦ ∃ m, ∀ n, n ∈ C → m < n → ⟪e, n⟫ ∉ R := by
    rm_definability
  refine ⟨h₁, (Definable.not_pi h₂).of_iff fun v ↦ ⟨fun h ↦ (hC _).resolve_right h, ?_⟩⟩
  rintro ⟨m, hm⟩ ⟨m', hm'⟩
  obtain ⟨n, hn, hmn, hmn'⟩ := exists_gt_and_gt hinf m m'
  exact hm' n hn hmn' (hm n hn hmn)

/-- **An ω-model of `RCA₀` all of whose sets are low does not satisfy `COH`**
([JockuschStephan1993]; [CholakJockuschSlaman2001]; [Hirschfeldt2014], Theorem 6.34): the sequence
of `exists_sequence_avoiding_delta02` is in the model but has no low cohesive set `C`, since
`{e | C ⊆* Rₑ}` would be one of the `Δ⁰₂` sets that it avoids. -/
theorem not_coh_of_low {𝓢 : Set (Set ℕ)} [RCA₀ (omega 𝓢)] (h : ∀ X ∈ 𝓢, Low ∅ X) :
    ¬COH (omega 𝓢) := by
  intro hcoh
  obtain ⟨R, hR, hdiag⟩ := exists_sequence_avoiding_delta02
  obtain ⟨C, hC, hinf, hCR⟩ := hcoh R (recSets_subset_of_rca₀ hR)
  have hlow : Sigma01ToDelta02 {C, R} ∅ := (low_iff.1 (h C hC)).mono_left <| by
    refine Set.insert_subset (subset_deltaClosure (Set.mem_insert _ _))
      (Set.singleton_subset_iff.2 ?_)
    exact deltaClosure_mono (Set.empty_subset _) (deltaClosure_empty ▸ hR)
  obtain ⟨e, he, he'⟩ := hdiag {e | AlmostSubset (𝔐 := omega 𝓢) C (column (𝔐 := omega 𝓢) R e)}
    (hlow.delta02 (deltaDefinable_almostSubset hinf hCR))
  by_cases heA : AlmostSubset (𝔐 := omega 𝓢) C (column (𝔐 := omega 𝓢) R e)
  · obtain ⟨s₀, hs₀⟩ := he heA
    obtain ⟨m, hm⟩ := heA
    obtain ⟨n, hn, hmn, hsn⟩ := exists_gt_and_gt hinf m s₀
    exact hs₀ n hsn (hm n hn hmn)
  · obtain ⟨s₀, hs₀⟩ := he' heA
    exact heA ⟨s₀, fun n _ hn ↦ hs₀ n hn⟩

end Model

/-! ## Separations -/

/-- **`WKL₀` does not prove `COH`** ([CholakJockuschSlaman2001]; [Hirschfeldt2014], Theorem 6.34):
`COH` fails in the ω-model of `WKL₀` of low sets. -/
theorem not_wkl₀_entails_coh : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, COH 𝔐) := fun h ↦ by
  obtain ⟨𝓢, hW, hlow⟩ := Model.exists_wkl₀_low
  obtain ⟨hR, hcoh⟩ := h _ hW
  exact Model.not_coh_of_low hlow hcoh

/-- **`WKL₀` does not prove `ADS`** ([HirschfeldtShore2007]; [Hirschfeldt2014], §9.1), as `ADS`
implies `COH`. -/
theorem not_wkl₀_entails_ads : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_coh (fun _ h ↦ h) ads_entails_coh

/-- **`WKL₀` does not prove `CAC`** ([HirschfeldtShore2007]), as `CAC` implies `ADS`. -/
theorem not_wkl₀_entails_cac : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CAC 𝔐) :=
  not_entails_of_entails not_wkl₀_entails_ads (fun _ h ↦ h) cac_entails_ads

/-- **`WKL₀` does not prove `RT²₂`** ([Hirst1987]; [Hirschfeldt2014], Corollary 6.12), as `RT²₂`
implies `COH`. -/
theorem not_wkl₀_entails_rt2 : ¬(WKL₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 2) :=
  not_entails_of_entails not_wkl₀_entails_coh (fun _ h ↦ h) rt2_entails_coh

end ReverseMath
