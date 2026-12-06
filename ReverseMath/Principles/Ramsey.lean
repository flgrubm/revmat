module

public import ReverseMath.Principles.Ordering
public import ReverseMath.Model.Column
public import ReverseMath.Principles.WKL
public import ReverseMath.Theories.Collection

/-!
# Ramsey-type principles

Ramsey's theorem for colorings of numbers (`RT¹`) and of pairs (`RT²`), and the combinatorial
principles around `RT²` studied in reverse mathematics: stable `RT²` (`SRT²`), cohesiveness
(`COH`), and the chain–antichain and ascending–descending sequence principles (`CAC`, `ADS`).
Each is a property of a model `𝔐` of second-order arithmetic, like
[`WKL`](##ReverseMath.WKL). [Hirschfeldt2014] is the reference for the principles; for `RT` see
also [Simpson2009], §III.7.

## Main definitions

Colorings are functions of the model (`c ∈ 𝔐.funs`); a coloring of pairs is evaluated at the
code `⟪i, j⟫` of the pair `i < j`. A set is infinite if it is unbounded
([`IsInfinite`](##ReverseMath.IsInfinite)).

* `RT1 𝔐 k`: every coloring `c : ℕ → k` has an infinite homogeneous set. Here `k` is a number of
  `𝔐`, so `∀ k, RT1 𝔐 k` is `RT¹_{<∞}`; a standard `k : ℕ` is written through the cast.
* `RT2 𝔐 k`: every coloring of pairs with `k` colors has an infinite homogeneous set `H`, on
  whose pairs `i < j` the coloring is constant.
* `SRT2 𝔐 k`: `RT2` for stable colorings, those with `c ⟪i, j⟫` constant for large `j`, for each
  `i` (`Model.IsStable`).
* `COH 𝔐`: every sequence of sets `R` (the columns `Rᵢ`, see
  [`Model.column`](##ReverseMath.Model.column)) has an infinite cohesive set `C`: for each `i`,
  `C ⊆* Rᵢ` or `C ⊆* Rᵢᶜ` (`Model.AlmostSubset`).
* `ADS 𝔐`: every infinite linear ordering ([`Model.LO`](##ReverseMath.Model.LO)) has an infinite
  ascending or descending sequence.
* `CAC 𝔐`: every infinite partial ordering (`Model.PO`) has an infinite chain or antichain.

## Main results

* `RCA₀.rt1_nat`: `RCA₀` proves `RT¹_k` for every standard `k`, by induction on `k`.
* `BSigma0.rt1`: `BΣ⁰₂` implies `RT¹_{<∞}` over `RCA₀`, the easy direction of Hirst's theorem
  ([Hirst1987]; [Simpson2009], §II.3 for the bounding schemes). The converse is
  [`RT1.bSigma0_two`](##ReverseMath.RT1.bSigma0_two).
* `RT2.mono`, `RT2.rt1`, `RT2.srt2`: over `RCA₀`, `RT²_k` implies `RT²_j` for `j ≤ k`, `RT¹_k` and
  `SRT²_k`.
* `CAC.ads`: over `RCA₀`, `CAC` implies `ADS`.
* `rca₀_entails_rt1`, `bSigma0_two_entails_rt1`, `rt2_entails_rt1`, `rt2_entails_srt2`,
  `rt2_entails_rt2`, `cac_entails_ads`: the same results as `⊨ₛ` statements.

## Implementation notes

* The statements use the pairing `⟪i, j⟫` and the notion of infinite set of the library, so they
  need the `𝗜𝚺₁` structure of the first-order part, an instance argument as for `WKL`. A statement
  `T ⊨ₛ P` about such a principle is therefore written with the model in the form
  `∃ _ : RCA₀ 𝔐, P 𝔐`, as in [`aca₀_iff_rangeInj`](##ReverseMath.aca₀_iff_rangeInj).
* Homogeneity is "constant on the pairs below `H`": there is a color `a` with `c ⟪i, j⟫ = a` for
  all `i < j` in `H`. A coloring of pairs need only be below `k` on pairs `i < j`.
* A stable coloring has, for each `i`, a bound `s > i` beyond which `c ⟪i, j⟫ = c ⟪i, s⟫`.
* Sequences are sets: an ascending sequence is an infinite set `H` of the field such that
  `i < j` in `H` implies `i <_X j`, and descending likewise. Over `RCA₀` this is the same as a
  sequence `f 0 <_X f 1 <_X ⋯` ([Simpson2009], §II.3 on increasing enumerations;
  [`ads_iff_adsFun`](##ReverseMath.ads_iff_adsFun)).
* `RT¹_k` for standard `k` and the shift argument: if the set of `n` with color `k` is bounded,
  then beyond the bound the coloring has `k` colors, and the induction hypothesis applies to the
  shifted coloring.

## See also

* [`Principles.WKL`](##ReverseMath.Principles.WKL): weak König's lemma, the other principle with
  `IsInfinite`.
* [`Principles.Ordering`](##ReverseMath.Principles.Ordering): `LO`, used for `ADS`.
* [`Theories.Collection`](##ReverseMath.Theories.Collection): the bounding schemes.
* [`Principles.RamseyBounding`](##ReverseMath.Principles.RamseyBounding): Hirst's theorem
  `RT¹_{<∞} ↔ BΣ⁰₂` and `ADS` with functions.
* [`Principles.RamseyACA`](##ReverseMath.Principles.RamseyACA): `ACA₀` proves `RT²`.

## References

* [Simpson2009]
* [Hirschfeldt2014]
* [Hirst1987]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Definitions -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The coloring `c` is constant on `H`: `c n = a` for a color `a` and all `n ∈ H`. -/
def ConstOn (c : 𝔐.N → 𝔐.N) (H : Set 𝔐.N) : Prop := ∃ a, ∀ n ∈ H, c n = a

/-- `H` is homogeneous for the coloring `c` of pairs: `c ⟪i, j⟫ = a` for a color `a` and all
`i < j` in `H`. -/
def HomogeneousFor (c : 𝔐.N → 𝔐.N) (H : Set 𝔐.N) : Prop :=
  ∃ a, ∀ i ∈ H, ∀ j ∈ H, i < j → c ⟪i, j⟫ = a

/-- The coloring `c` of pairs is stable: for each `i` the color of `⟪i, j⟫` is constant for all
`j` beyond some `s > i`. -/
def IsStable (c : 𝔐.N → 𝔐.N) : Prop :=
  ∀ i, ∃ s, i < s ∧ ∀ j, s < j → c ⟪i, j⟫ = c ⟪i, s⟫

/-- `C ⊆* A`: all elements of `C` beyond some number are in `A`. -/
def AlmostSubset (C A : Set 𝔐.N) : Prop := ∃ m, ∀ n ∈ C, m < n → n ∈ A

/-- `C` is cohesive for the sequence of sets `R` (with columns `Rᵢ`): for each `i`, `C ⊆* Rᵢ` or
`C ⊆* Rᵢᶜ`. -/
def IsCohesive (R C : Set 𝔐.N) : Prop :=
  ∀ i, AlmostSubset C (column R i) ∨ AlmostSubset C (column R i)ᶜ

/-- `PO X`: `X` is a reflexive partial ordering of its field, in the style of
[`LO`](##ReverseMath.Model.LO): `⟪i, j⟫ ∈ X` means `i ≤_X j`. -/
structure PO (X : Set 𝔐.N) : Prop where
  /-- If `i ≤_X j` then `i` is in the field of `X`. -/
  left_mem_field {i j : 𝔐.N} : ⟪i, j⟫ ∈ X → i ∈ field X
  /-- If `i ≤_X j` then `j` is in the field of `X`. -/
  right_mem_field {i j : 𝔐.N} : ⟪i, j⟫ ∈ X → j ∈ field X
  /-- Antisymmetry: `i ≤_X j` and `j ≤_X i` imply `i = j`. -/
  antisymm {i j : 𝔐.N} : ⟪i, j⟫ ∈ X → ⟪j, i⟫ ∈ X → i = j
  /-- Transitivity of `≤_X`. -/
  trans {i j k : 𝔐.N} : ⟪i, j⟫ ∈ X → ⟪j, k⟫ ∈ X → ⟪i, k⟫ ∈ X

/-- A linear ordering is a partial ordering. -/
lemma LO.po {X : Set 𝔐.N} (hX : LO X) : PO X :=
  ⟨hX.left_mem_field, hX.right_mem_field, hX.antisymm, hX.trans⟩

end Model

variable (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `RT¹_k` holds in `𝔐`: every coloring `c ∈ 𝔐.funs` with values below `k` is constant on an
infinite set of `𝔐`. -/
def RT1 (k : 𝔐.N) : Prop :=
  ∀ c ∈ 𝔐.funs, (∀ n, c n < k) → ∃ H ∈ 𝔐.sets, IsInfinite H ∧ Model.ConstOn c H

/-- `RT²_k` holds in `𝔐`: every coloring `c ∈ 𝔐.funs` of pairs `⟪i, j⟫` (`i < j`) with values below
`k` has an infinite homogeneous set in `𝔐`. -/
def RT2 (k : 𝔐.N) : Prop :=
  ∀ c ∈ 𝔐.funs, (∀ i j, i < j → c ⟪i, j⟫ < k) →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ Model.HomogeneousFor c H

/-- `SRT²_k` holds in `𝔐`: `RT²_k` for stable colorings. -/
def SRT2 (k : 𝔐.N) : Prop :=
  ∀ c ∈ 𝔐.funs, (∀ i j, i < j → c ⟪i, j⟫ < k) → Model.IsStable c →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ Model.HomogeneousFor c H

/-- `COH` holds in `𝔐`: every sequence of sets `R ∈ 𝔐.sets` has an infinite cohesive set in
`𝔐`. -/
def COH : Prop :=
  ∀ R ∈ 𝔐.sets, ∃ C ∈ 𝔐.sets, IsInfinite C ∧ Model.IsCohesive R C

/-- `ADS` holds in `𝔐`: every infinite linear ordering `X ∈ 𝔐.sets` has an infinite set `H ∈ 𝔐.sets`
in its field that is ascending (`i < j` in `H` implies `i <_X j`) or descending
(`i < j` in `H` implies `j <_X i`). -/
def ADS : Prop :=
  ∀ X ∈ 𝔐.sets, Model.LO X → IsInfinite (Model.field X) →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ Model.field X ∧
      ((∀ i ∈ H, ∀ j ∈ H, i < j → Model.OrdLT X i j) ∨
        (∀ i ∈ H, ∀ j ∈ H, i < j → Model.OrdLT X j i))

/-- `CAC` holds in `𝔐`: every infinite partial ordering `X ∈ 𝔐.sets` has an infinite set
`H ∈ 𝔐.sets` in its field that is a chain (any two elements are comparable) or an antichain (no
two distinct elements are comparable). -/
def CAC : Prop :=
  ∀ X ∈ 𝔐.sets, Model.PO X → IsInfinite (Model.field X) →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ Model.field X ∧
      ((∀ i ∈ H, ∀ j ∈ H, ⟪i, j⟫ ∈ X ∨ ⟪j, i⟫ ∈ X) ∨
        (∀ i ∈ H, ∀ j ∈ H, i ≠ j → ⟪i, j⟫ ∉ X))

variable {𝔐}

/-! ## `RT¹` -/

/-- `RT¹_k` implies `RT¹_j` for `j ≤ k`: a coloring below `j` is below `k`. -/
lemma RT1.mono {j k : 𝔐.N} (hjk : j ≤ k) (h : RT1 𝔐 k) : RT1 𝔐 j :=
  fun c hc hcj ↦ h c hc fun n ↦ (hcj n).trans_le hjk

namespace RCA₀

variable [RCA₀ 𝔐]

/-- **`RCA₀` proves `RT¹_k` for every standard `k`** ([Simpson2009], §III.7), by induction on `k`
in the metatheory. In the step to `k + 1`, if the numbers with color `k` are unbounded they are
the homogeneous set. Otherwise they are bounded by `m`, and the coloring `n ↦ c (n + m + 1)` has
colors below `k`; an infinite homogeneous set `H'` for it shifts to `{x + m + 1 | x ∈ H'}`. -/
theorem rt1_nat (k : ℕ) : RT1 𝔐 (k : 𝔐.N) := by
  induction k with
  | zero =>
    intro c _ hc
    exact absurd (hc 0) (by simp)
  | succ k ih =>
    intro c hc hck
    by_cases hinf : IsInfinite {n | c n = (k : 𝔐.N)}
    · exact ⟨_, RCA₀.setOf_mem, hinf, k, fun n hn ↦ hn⟩
    · obtain ⟨m, hm⟩ : ∃ m, ∀ s, c s = (k : 𝔐.N) → s ≤ m := by
        simp only [IsInfinite, not_forall, not_exists, not_and, not_lt] at hinf
        exact hinf
      have hlt : ∀ n, c (n + (m + 1)) < (k : 𝔐.N) := by
        intro n
        have h1 : c (n + (m + 1)) < (k : 𝔐.N) + 1 := by simpa using hck (n + (m + 1))
        refine lt_of_le_of_ne (lt_succ_iff_le.1 h1) fun h ↦ ?_
        have := hm _ h
        exact absurd this (not_le.2 (lt_of_lt_of_le (lt_add_one m) le_add_self))
      have hc' : (fun n ↦ c (n + (m + 1))) ∈ 𝔐.funs :=
        RCA₀.fun_mem (f := fun n ↦ c (n + (m + 1)))
      obtain ⟨H', hH', hinf', a, ha⟩ := ih (fun n ↦ c (n + (m + 1))) hc' hlt
      refine ⟨{n | ∃ x ≤ n, n = x + (m + 1) ∧ x ∈ H'}, RCA₀.setOf_mem, fun n ↦ ?_, a, ?_⟩
      · obtain ⟨x, hx, hnx⟩ := hinf' n
        exact ⟨x + (m + 1), ⟨x, le_self_add, rfl, hx⟩, lt_of_lt_of_le hnx le_self_add⟩
      · rintro n ⟨x, -, rfl, hx⟩
        exact ha x hx

end RCA₀

/-! ## `BΣ⁰₂` and `RT¹_{<∞}` -/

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

/-! ## Implications between the principles over `RCA₀` -/

/-- `RT²_k` implies `RT²_j` for `j ≤ k`. -/
lemma RT2.mono {j k : 𝔐.N} (hjk : j ≤ k) (h : RT2 𝔐 k) : RT2 𝔐 j :=
  fun c hc hcj ↦ h c hc fun i l hil ↦ (hcj i l hil).trans_le hjk

/-- `RT²_k` implies `SRT²_k`: stable colorings are colorings. -/
lemma RT2.srt2 {k : 𝔐.N} (h : RT2 𝔐 k) : SRT2 𝔐 k :=
  fun c hc hck _ ↦ h c hc hck

/-- `SRT²_k` implies `SRT²_j` for `j ≤ k`. -/
lemma SRT2.mono {j k : 𝔐.N} (hjk : j ≤ k) (h : SRT2 𝔐 k) : SRT2 𝔐 j :=
  fun c hc hcj hst ↦ h c hc (fun i l hil ↦ (hcj i l hil).trans_le hjk) hst

/-- **`RT²_k` implies `RT¹_k` over `RCA₀`**: color the pair `⟪i, j⟫` by `c i`; a homogeneous set
for this coloring is constant for `c`, as every element of it has a larger one. -/
theorem RT2.rt1 [RCA₀ 𝔐] {k : 𝔐.N} (h : RT2 𝔐 k) : RT1 𝔐 k := by
  intro c hc hck
  obtain ⟨H, hH, hinf, a, ha⟩ := h (fun n ↦ c (π₁ n)) (RCA₀.fun_mem (f := fun n ↦ c (π₁ n)))
    (fun i j _ ↦ by simpa using hck i)
  refine ⟨H, hH, hinf, a, fun n hn ↦ ?_⟩
  obtain ⟨m, hm, hnm⟩ := hinf n
  simpa using ha n hn m hm hnm

/-- **`CAC` implies `ADS` over `RCA₀`**: apply `CAC` to the partial ordering
`i ≼ j ↔ i ≤ j ∧ i ≤_X j`. A chain is an ascending sequence; in an antichain `i < j` implies
`j <_X i`, by linearity of `X`. -/
theorem CAC.ads [RCA₀ 𝔐] (h : CAC 𝔐) : ADS 𝔐 := by
  intro X hX hLO hinf
  set P : Set 𝔐.N := {p | π₁ p ≤ π₂ p ∧ p ∈ X} with hPdef
  have hP : ∀ i j, ⟪i, j⟫ ∈ P ↔ i ≤ j ∧ ⟪i, j⟫ ∈ X := fun i j ↦ by simp [hPdef]
  have hPs : P ∈ 𝔐.sets := RCA₀.setOf_mem
  have hfield : Model.field P = Model.field X := by
    ext i
    simp only [Model.mem_field, hP, le_refl, true_and]
  have hPO : Model.PO P := by
    refine ⟨fun hij ↦ ?_, fun hij ↦ ?_, fun hij hji ↦ ?_, fun hij hjk ↦ ?_⟩
    · rw [Model.mem_field, hP]
      exact ⟨le_refl _, hLO.left_mem_field ((hP _ _).1 hij).2⟩
    · rw [Model.mem_field, hP]
      exact ⟨le_refl _, hLO.right_mem_field ((hP _ _).1 hij).2⟩
    · exact le_antisymm ((hP _ _).1 hij).1 ((hP _ _).1 hji).1
    · rw [hP] at hij hjk ⊢
      exact ⟨hij.1.trans hjk.1, hLO.trans hij.2 hjk.2⟩
  obtain ⟨H, hH, hHinf, hHf, hcase⟩ := h P hPs hPO (hfield ▸ hinf)
  refine ⟨H, hH, hHinf, hfield ▸ hHf, ?_⟩
  rcases hcase with hchain | hanti
  · refine .inl fun i hi j hj hij ↦ ?_
    rcases hchain i hi j hj with h1 | h1
    · have h1 := (hP _ _).1 h1
      exact ⟨h1.2, hij.ne⟩
    · exact absurd ((hP _ _).1 h1).1 (not_le.2 hij)
  · refine .inr fun i hi j hj hij ↦ ?_
    have hn : ⟪i, j⟫ ∉ P := hanti i hi j hj hij.ne
    rw [hP] at hn
    have hiF : i ∈ Model.field X := hfield ▸ hHf hi
    have hjF : j ∈ Model.field X := hfield ▸ hHf hj
    rcases hLO.total hiF hjF with hx | hx
    · exact absurd ⟨hij.le, hx⟩ hn
    · exact ⟨hx, hij.ne'⟩

/-! ## Semantic consequence

The same results as statements `T ⊨ₛ P` ([`Entails`](##ReverseMath.Entails)). The principles need
the `𝗜𝚺₁` structure that `RCA₀` provides, so the conclusion is `∃ _ : RCA₀ 𝔐, P 𝔐`, and standard
numbers `k : ℕ` are cast into `𝔐.N`. -/

/-- `RCA₀` proves `RT¹_k` for every standard `k`, e.g. `RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT1 𝔐 2`. -/
theorem rca₀_entails_rt1 (k : ℕ) : RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT1 𝔐 k :=
  fun _ h ↦ ⟨h, RCA₀.rt1_nat k⟩

/-- `RCA₀ + BΣ⁰₂` proves `RT¹_k` for every `k` of the model, that is `RT¹_{<∞}`. -/
theorem bSigma0_two_entails_rt1 :
    (fun 𝔐 ↦ RCA₀ 𝔐 ∧ BSigma0 2 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT1 𝔐 k :=
  fun _ ⟨h, hB⟩ ↦ ⟨h, BSigma0.rt1 hB⟩

/-- Over `RCA₀`, `RT²_k` implies `RT¹_k` for every standard `k`. -/
theorem rt2_entails_rt1 (k : ℕ) :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 k) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT1 𝔐 k :=
  fun _ ⟨h, hk⟩ ↦ ⟨h, hk.rt1⟩

/-- Over `RCA₀`, `RT²_{<∞}` implies `RT¹_{<∞}`. -/
theorem rt2_all_entails_rt1_all :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT2 𝔐 k) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT1 𝔐 k :=
  fun _ ⟨h, hk⟩ ↦ ⟨h, fun k ↦ (hk k).rt1⟩

/-- Over `RCA₀`, `RT²_k` implies `SRT²_k` for every standard `k`. -/
theorem rt2_entails_srt2 (k : ℕ) :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 k) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SRT2 𝔐 k :=
  fun _ ⟨h, hk⟩ ↦ ⟨h, hk.srt2⟩

/-- Over `RCA₀`, `RT²_k` implies `RT²_j` for standard `j ≤ k`. -/
theorem rt2_entails_rt2 {j k : ℕ} (hjk : j ≤ k) :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 k) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 j :=
  fun _ ⟨h, hk⟩ ↦ ⟨h, hk.mono (by exact_mod_cast hjk)⟩

/-- Over `RCA₀`, `CAC` implies `ADS`. -/
theorem cac_entails_ads :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CAC 𝔐) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.ads⟩

end ReverseMath
