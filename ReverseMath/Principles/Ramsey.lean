module

public import ReverseMath.Model.Column
public import ReverseMath.Principles.Trees
public import ReverseMath.Theories.Collection

/-!
# Ramsey-type principles

Ramsey's theorem for colorings of numbers (`RT¹`), pairs (`RT²`) and triples (`RT³`), and the
combinatorial principles around `RT²` studied in reverse mathematics: stable `RT²` (`SRT²`), its
limit-homogeneous form (`D²`) and cohesiveness (`COH`). Each is a property of a model `𝔐` of
second-order arithmetic, like [`WKL`](##ReverseMath.WKL). The reverse mathematics of `SRT²` and
`COH` starts with [CholakJockuschSlaman2001], Statements 7.5 and 7.7. The definitions follow
[Hirschfeldt2014] (Definitions 6.1, 6.28 and 6.30), and for `RT` also [Simpson2009], Definition
III.7.3. The ordering principles `ADS` and `CAC` are in
[`Principles.ADS`](##ReverseMath.Principles.ADS).

## Main definitions

Colorings are functions of the model (`c ∈ 𝔐.funs`); a coloring of pairs is evaluated at the
code `⟪i, j⟫` of the pair `i < j`, a coloring of triples at `⟪⟪i, j⟫, l⟫` for `i < j < l`. A set
is infinite if it is unbounded ([`IsInfinite`](##ReverseMath.IsInfinite)).

* `RT1 𝔐 k`: every coloring `c : ℕ → k` has an infinite homogeneous set. Here `k` is a number of
  `𝔐`, so `∀ k, RT1 𝔐 k` is `RT¹_{<∞}`; a standard `k : ℕ` is written through the cast.
* `RT2 𝔐 k`: every coloring of pairs with `k` colors has an infinite homogeneous set `H`, on
  whose pairs `i < j` the coloring is constant.
* `RT3 𝔐 k`: every coloring of triples with `k` colors has an infinite homogeneous set.
* `SRT2 𝔐 k`: `RT2` for stable colorings, those with `c ⟪i, j⟫` constant for large `j`, for each
  `i` (`Model.IsStable`).
* `D2 𝔐 k`: every stable coloring of pairs with `k` colors has an infinite limit-homogeneous set
  `H`: the limit color `lim_j c ⟪i, j⟫` is the same for all `i ∈ H` (`Model.LimitHomogeneousFor`).
* `COH 𝔐`: every sequence of sets `R` (the columns `Rᵢ`, see
  [`Model.column`](##ReverseMath.Model.column)) has an infinite cohesive set `C`: for each `i`,
  `C ⊆* Rᵢ` or `C ⊆* Rᵢᶜ` (`Model.AlmostSubset`).

## Main results

* `RCA₀.rt1_nat`: `RCA₀` proves `RT¹_k` for every standard `k`, by induction on `k`.
* `RT2.mono`, `RT2.rt1`, `RT2.srt2`: over `RCA₀`, `RT²_k` implies `RT²_j` for `j ≤ k`, `RT¹_k` and
  `SRT²_k`.
* `RT3.mono`, `RT3.rt2`: `RT³_k` implies `RT³_j` for `j ≤ k`, and `RT²_k`.
* `RCA₀.exists_image_set`: the image of an infinite set under a strictly increasing function is an
  infinite set of the model.
* `rca₀_entails_rt1`, `rt2_entails_rt1`, `rt2_entails_srt2`,
  `rt2_entails_rt2`, `rt3_entails_rt2`: the same results as `⊨ₛ` statements.

## Implementation notes

* The statements use the pairing `⟪i, j⟫` and the notion of infinite set of the library, so they
  need the `𝗜𝚺₁` structure of the first-order part, an instance argument as for `WKL`. A statement
  `T ⊨ₛ P` about such a principle is therefore written with the model in the form
  `∃ _ : RCA₀ 𝔐, P 𝔐`, as in [`aca₀_iff_rangeInj`](##ReverseMath.aca₀_iff_rangeInj).
* Homogeneity is "constant on the pairs below `H`": there is a color `a` with `c ⟪i, j⟫ = a` for
  all `i < j` in `H`. A coloring of pairs need only be below `k` on pairs `i < j`.
* A stable coloring has, for each `i`, a bound `s > i` beyond which `c ⟪i, j⟫ = c ⟪i, s⟫`.
* `RT¹_k` for standard `k` and the shift argument: if the set of `n` with color `k` is bounded,
  then beyond the bound the coloring has `k` colors, and the induction hypothesis applies to the
  shifted coloring.

## See also

* [`Principles.Trees`](##ReverseMath.Principles.Trees): `IsInfinite`, and the notation for finite
  sequences.
* [`Principles.ADS`](##ReverseMath.Principles.ADS): `ADS` and `CAC`.
* [`Theories.Collection`](##ReverseMath.Theories.Collection): the bounding schemes.
* [`Principles.RamseyBounding`](##ReverseMath.Principles.RamseyBounding): Hirst's theorem
  `RT¹_{<∞} ↔ BΣ⁰₂`, and `SRT²₂ → BΣ⁰₂`.
* [`Principles.LimitHomogeneousBounding`](##ReverseMath.Principles.LimitHomogeneousBounding):
  `D²₂ → BΣ⁰₂`.
* [`Principles.LimitHomogeneous`](##ReverseMath.Principles.LimitHomogeneous): `SRT²₂ ↔ D²₂`.
* [`Principles.Cohesiveness`](##ReverseMath.Principles.Cohesiveness): `ADS → COH` and
  `RT²₂ ↔ SRT²₂ + COH`.
* [`Principles.RamseyACA`](##ReverseMath.Principles.RamseyACA): `ACA₀` proves `RT²`.
* [`Principles.RamseyTriples`](##ReverseMath.Principles.RamseyTriples): `RT³₂ ↔ ACA` over `RCA₀`.
* [`Principles.RamseyExponents`](##ReverseMath.Principles.RamseyExponents): `RTⁿ` for every standard
  exponent `n`, and `RTⁿ₂ ↔ ACA` for `n ≥ 3`.
* [`Principles.RamseyOrdering`](##ReverseMath.Principles.RamseyOrdering): `RT²₂` implies `CAC`
  and `ADS`.

## References

* [CholakJockuschSlaman2001]
* [Hirschfeldt2014]
* [Simpson2009]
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

/-- `H` is homogeneous for the coloring `c` of triples: `c ⟪⟪i, j⟫, l⟫ = a` for a color `a` and all
`i < j < l` in `H`. -/
def HomogeneousFor3 (c : 𝔐.N → 𝔐.N) (H : Set 𝔐.N) : Prop :=
  ∃ a, ∀ i ∈ H, ∀ j ∈ H, ∀ l ∈ H, i < j → j < l → c ⟪⟪i, j⟫, l⟫ = a

/-- The coloring `c` of pairs is stable: for each `i` the color of `⟪i, j⟫` is constant for all
`j` beyond some `s > i`. -/
def IsStable (c : 𝔐.N → 𝔐.N) : Prop :=
  ∀ i, ∃ s, i < s ∧ ∀ j, s < j → c ⟪i, j⟫ = c ⟪i, s⟫

/-- `H` is limit-homogeneous for the coloring `c` of pairs: there is one color `a` such that for
every `i ∈ H`, the color of `⟪i, j⟫` is `a` for all large `j`. -/
def LimitHomogeneousFor (c : 𝔐.N → 𝔐.N) (H : Set 𝔐.N) : Prop :=
  ∃ a, ∀ i ∈ H, ∃ s, ∀ j, s < j → c ⟪i, j⟫ = a

/-- `C ⊆* A`: all elements of `C` beyond some number are in `A`. -/
def AlmostSubset (C A : Set 𝔐.N) : Prop := ∃ m, ∀ n ∈ C, m < n → n ∈ A

/-- `C` is cohesive for the sequence of sets `R` (with columns `Rᵢ`): for each `i`, `C ⊆* Rᵢ` or
`C ⊆* Rᵢᶜ`. -/
def IsCohesive (R C : Set 𝔐.N) : Prop :=
  ∀ i, AlmostSubset C (column R i) ∨ AlmostSubset C (column R i)ᶜ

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

/-- `RT³_k` holds in `𝔐`: every coloring `c ∈ 𝔐.funs` of triples `⟪⟪i, j⟫, l⟫` (`i < j < l`) with
values below `k` has an infinite homogeneous set in `𝔐`. -/
def RT3 (k : 𝔐.N) : Prop :=
  ∀ c ∈ 𝔐.funs, (∀ i j l, i < j → j < l → c ⟪⟪i, j⟫, l⟫ < k) →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ Model.HomogeneousFor3 c H

/-- `SRT²_k` holds in `𝔐`: `RT²_k` for stable colorings. -/
def SRT2 (k : 𝔐.N) : Prop :=
  ∀ c ∈ 𝔐.funs, (∀ i j, i < j → c ⟪i, j⟫ < k) → Model.IsStable c →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ Model.HomogeneousFor c H

/-- `D²_k` holds in `𝔐`: every stable coloring `c ∈ 𝔐.funs` of pairs with values below `k` has an
infinite limit-homogeneous set in `𝔐`. In other words, the coloring `i ↦ lim_j c ⟪i, j⟫` of
numbers, which need not be a function of the model, has an infinite homogeneous set. See
[CholakJockuschSlaman2001], Statements 7.8 and 7.9. -/
def D2 (k : 𝔐.N) : Prop :=
  ∀ c ∈ 𝔐.funs, (∀ i j, i < j → c ⟪i, j⟫ < k) → Model.IsStable c →
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ Model.LimitHomogeneousFor c H

/-- `COH` holds in `𝔐`: every sequence of sets `R ∈ 𝔐.sets` has an infinite cohesive set in
`𝔐`. -/
def COH : Prop :=
  ∀ R ∈ 𝔐.sets, ∃ C ∈ 𝔐.sets, IsInfinite C ∧ Model.IsCohesive R C

variable {𝔐}

/-! ## `RT¹` -/

/-- `RT¹_k` implies `RT¹_j` for `j ≤ k`: a coloring below `j` is below `k`. -/
lemma RT1.mono {j k : 𝔐.N} (hjk : j ≤ k) (h : RT1 𝔐 k) : RT1 𝔐 j :=
  fun c hc hcj ↦ h c hc fun n ↦ (hcj n).trans_le hjk

namespace RCA₀

variable [RCA₀ 𝔐]

/-- **`RCA₀` proves `RT¹_k` for every standard `k`** ([Hirschfeldt2014], Exercise 6.2 (a)), by
induction on `k` in the metatheory. In the step to `k + 1`, if the numbers with color `k` are
unbounded they are the homogeneous set. Otherwise they are bounded by `m`, and the coloring
`n ↦ c (n + m + 1)` has colors below `k`; an infinite homogeneous set `H'` for it shifts to
`{x + m + 1 | x ∈ H'}`. -/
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

/-! ## Image of a set under an increasing function -/

namespace RCA₀

variable [RCA₀ 𝔐]

/-- **Image of an infinite set under an increasing function** in `RCA₀`: if `f ∈ 𝔐.funs` is strictly
increasing and `G ∈ 𝔐.sets` is infinite, then `{f i | i ∈ G}` is an infinite set of the model. It
is `Δ⁰₁`, as `n = f i` forces `i ≤ n`. -/
lemma exists_image_set {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) (hinc : StrictMono f)
    {G : Set 𝔐.N} (hG : G ∈ 𝔐.sets) (hGinf : IsInfinite G) :
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ ∀ n, n ∈ H ↔ ∃ i ∈ G, f i = n := by
  have hfd := Model.DefinableFn.of_mem_funs hf
  have hge := le_apply_of_strictMono hf hinc
  refine ⟨{n | ∃ i ≤ n, i ∈ G ∧ f i = n}, RCA₀.setOf_mem (by rm_definability), fun m ↦ ?_,
    fun n ↦ ?_⟩
  · obtain ⟨i, hi, hmi⟩ := hGinf m
    exact ⟨f i, ⟨i, hge i, hi, rfl⟩, hmi.trans_le (hge i)⟩
  · constructor
    · rintro ⟨i, -, hi, h⟩
      exact ⟨i, hi, h⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, hge i, hi, rfl⟩

end RCA₀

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

/-- **`RT²_k` implies `RT¹_k` over `RCA₀`** ([Hirschfeldt2014], Exercise 6.2 (b)): color the pair
`⟪i, j⟫` by `c i`; a homogeneous set for this coloring is constant for `c`, as every element of it
has a larger one. -/
theorem RT2.rt1 [RCA₀ 𝔐] {k : 𝔐.N} (h : RT2 𝔐 k) : RT1 𝔐 k := by
  intro c hc hck
  obtain ⟨H, hH, hinf, a, ha⟩ := h (fun n ↦ c (π₁ n)) (RCA₀.fun_mem (f := fun n ↦ c (π₁ n)))
    (fun i j _ ↦ by simpa using hck i)
  refine ⟨H, hH, hinf, a, fun n hn ↦ ?_⟩
  obtain ⟨m, hm, hnm⟩ := hinf n
  simpa using ha n hn m hm hnm

/-- `RT³_k` implies `RT³_j` for `j ≤ k`. -/
lemma RT3.mono {j k : 𝔐.N} (hjk : j ≤ k) (h : RT3 𝔐 k) : RT3 𝔐 j :=
  fun c hc hcj ↦ h c hc fun i l m hil hlm ↦ (hcj i l m hil hlm).trans_le hjk

/-- **`RT³_k` implies `RT²_k` over `RCA₀`** ([Hirschfeldt2014], Exercise 6.2 (b)): color the triple
`⟪⟪i, j⟫, l⟫` by `c ⟪i, j⟫`; a homogeneous set for this coloring is homogeneous for `c`, as every
element of it has a larger one. -/
theorem RT3.rt2 [RCA₀ 𝔐] {k : 𝔐.N} (h : RT3 𝔐 k) : RT2 𝔐 k := by
  intro c hc hck
  obtain ⟨H, hH, hinf, a, ha⟩ := h (fun n ↦ c (π₁ n)) (RCA₀.fun_mem (f := fun n ↦ c (π₁ n)))
    (fun i j _ hij _ ↦ by simpa using hck i j hij)
  refine ⟨H, hH, hinf, a, fun i hi j hj hij ↦ ?_⟩
  obtain ⟨l, hl, hjl⟩ := hinf j
  simpa using ha i hi j hj l hl hij hjl

/-! ## Semantic consequence

The same results as statements `T ⊨ₛ P` ([`Entails`](##ReverseMath.Entails)). The principles need
the `𝗜𝚺₁` structure that `RCA₀` provides, so the conclusion is `∃ _ : RCA₀ 𝔐, P 𝔐`, and standard
numbers `k : ℕ` are cast into `𝔐.N`. -/

/-- `RCA₀` proves `RT¹_k` for every standard `k`, e.g. `RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT1 𝔐 2`. -/
theorem rca₀_entails_rt1 (k : ℕ) : RCA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT1 𝔐 k :=
  fun _ h ↦ ⟨h, RCA₀.rt1_nat k⟩

/-- Over `RCA₀`, `RT²_k` implies `RT¹_k` for every standard `k`. -/
theorem rt2_entails_rt1 (k : ℕ) :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 k) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT1 𝔐 k :=
  fun _ ⟨h, hk⟩ ↦ ⟨h, hk.rt1⟩

/-- Over `RCA₀`, `RT²_k` implies `SRT²_k` for every standard `k`. -/
theorem rt2_entails_srt2 (k : ℕ) :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 k) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SRT2 𝔐 k :=
  fun _ ⟨h, hk⟩ ↦ ⟨h, hk.srt2⟩

/-- Over `RCA₀`, `RT²_k` implies `RT²_j` for standard `j ≤ k`. -/
theorem rt2_entails_rt2 {j k : ℕ} (hjk : j ≤ k) :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 k) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 j :=
  fun _ ⟨h, hk⟩ ↦ ⟨h, hk.mono (by exact_mod_cast hjk)⟩

/-- Over `RCA₀`, `RT³_k` implies `RT²_k` for every standard `k`. -/
theorem rt3_entails_rt2 (k : ℕ) :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT3 𝔐 k) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 k :=
  fun _ ⟨h, hk⟩ ↦ ⟨h, hk.rt2⟩

end ReverseMath
