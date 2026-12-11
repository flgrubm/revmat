module

public import ReverseMath.Principles.BolzanoWeierstrass
public import ReverseMath.Principles.CauchyComplete
public import ReverseMath.Principles.RangeSeries
public import ReverseMath.Principles.Supremum

/-!
# Convergence theorems of real analysis

Over [`RCA₀`](##ReverseMath.RCA₀) each of the following is equivalent to arithmetical comprehension
([Simpson2009], Theorem III.2.2; stated by [Friedman1976]):

* the monotone convergence theorem [`MCT`](##ReverseMath.MCT): bounded increasing sequences of
  reals converge,
* sequential completeness [`CauchyComplete`](##ReverseMath.CauchyComplete): Cauchy sequences of
  reals converge,
* [`SeqSup`](##ReverseMath.SeqSup): bounded sequences of reals have a least upper bound,
* the Bolzano–Weierstrass theorem [`BolzanoWeierstrass`](##ReverseMath.BolzanoWeierstrass):
  bounded sequences of reals have a convergent subsequence.

Sequences of reals are the objects of [`Numbers.RealSeq`](##ReverseMath.Numbers.RealSeq).

## Main results

* `RCA₀.mct_iff_aca`, `RCA₀.cauchyComplete_iff_aca`, `RCA₀.seqSup_iff_aca`,
  `RCA₀.bolzanoWeierstrass_iff_aca`: over `RCA₀`, each principle is equivalent to
  [`ACA`](##ReverseMath.ACA).
* `aca₀_iff_mct`, `aca₀_iff_cauchyComplete`, `aca₀_iff_seqSup`,
  `aca₀_iff_bolzanoWeierstrass`: `ACA₀` is `RCA₀` plus any one of the principles.
* `RCA₀.rangeInj_of_mct`, `RCA₀.rangeInj_of_cauchyComplete`: each of `MCT` and `CauchyComplete`
  proves [`RangeInj`](##ReverseMath.RangeInj).

## Implementation notes

* Directions from `ACA` are in [`Principles.Supremum`](##ReverseMath.Principles.Supremum)
  (`SeqSup`, `MCT`), [`Principles.CauchyComplete`](##ReverseMath.Principles.CauchyComplete) and
  [`Principles.BolzanoWeierstrass`](##ReverseMath.Principles.BolzanoWeierstrass).
* The reversals follow the proof of [Simpson2009], Theorem III.2.2. `MCT` and `CauchyComplete` prove
  `RangeInj` through the partial sums `∑_{i < n} 2^(-f i)` of an injection `f`
  ([`Principles.RangeSeries`](##ReverseMath.Principles.RangeSeries)). `SeqSup` and
  `BolzanoWeierstrass` prove `MCT`: the supremum of an increasing sequence is its limit, and an
  increasing sequence converges if a subsequence does.

## References

* [Friedman1976]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- `MCT` implies `RangeInj`: the partial sums `∑_{i < n} 2^(-f i)` of an injection `f` are bounded
and increasing, and the range of `f` is computed from their limit ([Simpson2009], Theorem III.2.2,
(5) → (1)). -/
theorem rangeInj_of_mct (h : MCT 𝔐) : RangeInj 𝔐 :=
  fun _ hf hinj ↦ range_of_partialSums hf hinj fun x hb hi _ ↦ h x hb hi

/-- `CauchyComplete` implies `RangeInj`: the partial sums `∑_{i < n} 2^(-f i)` of an injection `f`
form a Cauchy sequence, and the range of `f` is computed from their limit (the proof of
[Simpson2009], Theorem III.2.2, (5) → (1)). -/
theorem rangeInj_of_cauchyComplete (h : CauchyComplete 𝔐) : RangeInj 𝔐 :=
  fun _ hf hinj ↦ range_of_partialSums hf hinj fun x _ _ hc ↦ h x hc

/-- Over `RCA₀`, the monotone convergence theorem is equivalent to arithmetical comprehension
([Simpson2009], Theorem III.2.2, (1) ↔ (5)). -/
theorem mct_iff_aca : MCT 𝔐 ↔ ACA 𝔐 :=
  ⟨fun h ↦ aca_iff_rangeInj.2 (rangeInj_of_mct h), mct_of_aca⟩

/-- Over `RCA₀`, sequential completeness of the reals is equivalent to arithmetical comprehension
([Simpson2009], Theorem III.2.2, (1) ↔ (3)). -/
theorem cauchyComplete_iff_aca : CauchyComplete 𝔐 ↔ ACA 𝔐 :=
  ⟨fun h ↦ aca_iff_rangeInj.2 (rangeInj_of_cauchyComplete h), cauchyComplete_of_aca⟩

/-- Over `RCA₀`, the existence of least upper bounds of bounded sequences of reals is equivalent to
arithmetical comprehension ([Simpson2009], Theorem III.2.2, (1) ↔ (4)). -/
theorem seqSup_iff_aca : SeqSup 𝔐 ↔ ACA 𝔐 :=
  ⟨fun h ↦ mct_iff_aca.1 (mct_of_seqSup h), seqSup_of_aca⟩

/-- Over `RCA₀`, the Bolzano–Weierstrass theorem is equivalent to arithmetical comprehension
([Simpson2009], Theorem III.2.2, (1) ↔ (2)). -/
theorem bolzanoWeierstrass_iff_aca : BolzanoWeierstrass 𝔐 ↔ ACA 𝔐 :=
  ⟨fun h ↦ mct_iff_aca.1 (mct_of_bolzanoWeierstrass h), bolzanoWeierstrass_of_aca⟩

end RCA₀

/-- `ACA₀` is `RCA₀` plus the monotone convergence theorem ([Simpson2009], Theorem III.2.2). -/
theorem aca₀_iff_mct (𝔐 : Model.{u}) : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, MCT 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.mct_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.mct_iff_aca.1 h⟩⟩

/-- `ACA₀` is `RCA₀` plus sequential completeness of the reals ([Simpson2009], Theorem III.2.2). -/
theorem aca₀_iff_cauchyComplete (𝔐 : Model.{u}) : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, CauchyComplete 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.cauchyComplete_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.cauchyComplete_iff_aca.1 h⟩⟩

/-- `ACA₀` is `RCA₀` plus the existence of least upper bounds of bounded sequences of reals
([Simpson2009], Theorem III.2.2). -/
theorem aca₀_iff_seqSup (𝔐 : Model.{u}) : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, SeqSup 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.seqSup_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.seqSup_iff_aca.1 h⟩⟩

/-- `ACA₀` is `RCA₀` plus the Bolzano–Weierstrass theorem ([Simpson2009], Theorem III.2.2). -/
theorem aca₀_iff_bolzanoWeierstrass (𝔐 : Model.{u}) :
    ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, BolzanoWeierstrass 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.bolzanoWeierstrass_iff_aca.2 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.bolzanoWeierstrass_iff_aca.1 h⟩⟩

end ReverseMath
