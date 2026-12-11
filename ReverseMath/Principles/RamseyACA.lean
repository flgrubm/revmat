module

public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.PreHomogeneous
public import ReverseMath.Principles.RamseyBounding
public import ReverseMath.Principles.Trees

/-!
# Ramsey's theorem for pairs in `ACA₀`

[`ACA₀`](##ReverseMath.ACA₀) proves Ramsey's theorem for pairs `RT²_k`, for every number `k` of the
model ([Simpson2009], Lemma III.7.4), and hence stable Ramsey's theorem `SRT²_k`.

## Main results

* `ACA₀.rt2`: `ACA₀` proves `RT²_k` for every `k` of the model.
* `ACA₀.srt2`: `ACA₀` proves `SRT²_k` for every `k` of the model.
* `aca₀_entails_rt2`, `aca₀_entails_rt2_all`, `aca₀_entails_srt2`, `aca₀_entails_srt2_all`: the
  same results as `⊨ₛ` statements.

## Implementation notes

The proof builds a pre-homogeneous sequence `x₀ < x₁ < ⋯`, that is, `c ⟪xᵢ, xⱼ⟫` depends only on `i`
for `i < j`, and applies `RT¹` to the coloring `i ↦ c ⟪xᵢ, xᵢ₊₁⟫`. This is the proof of
[Hirschfeldt2014], §6.1 (version 2) and Exercise 6.8. [Simpson2009], Lemma III.7.4, applies König's
lemma to the Erdős–Radó tree instead.

* A finite sequence `σ` is *pre-homogeneous* if it is increasing and
  `c ⟪σ i, σ j⟫ = c ⟪σ i, σ (i+1)⟫` for `i < j < lh σ`. A new entry `y` is *admissible* for `σ`
  if `σ ⁀' y` is pre-homogeneous.
* The path construction is in
  [`Principles.PreHomogeneous`](##ReverseMath.Principles.PreHomogeneous), for any notion of
  pre-homogeneity. Here its hypotheses are the pigeonhole principle for the
  finitely many colors `c ⟪u, ·⟫`, `u` the last entry of `σ`, and the fact that admissible `x < z`
  with `c ⟪u, z⟫ = c ⟪u, x⟫` make `z` admissible for `σ ⁀' x`.
* The path is a pre-homogeneous sequence `x₀ < x₁ < ⋯`.
  `RT¹` ([`BSigma0.rt1`](##ReverseMath.BSigma0.rt1), since `ACA₀` proves `BΣ⁰₂`) gives an infinite
  set `G` of indices on which `i ↦ c ⟪xᵢ, xᵢ₊₁⟫` is constant, and `{xᵢ | i ∈ G}` is homogeneous.

## See also

* [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): `RT2`, `SRT2` and `RT¹`.
* [`Principles.PreHomogeneous`](##ReverseMath.Principles.PreHomogeneous): the path construction.

## References

* [Hirschfeldt2014]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `σ` is pre-homogeneous for the coloring `c` of pairs: increasing, with `c ⟪σ i, σ j⟫`
determined by `i` for `i < j < lh σ`. -/
private def IsPreHom (c : 𝔐.N → 𝔐.N) (σ : 𝔐.N) : Prop :=
  (∀ i j, i < j → j < lh σ → znth σ i < znth σ j) ∧
    ∀ i j, i < j → j < lh σ → c ⟪znth σ i, znth σ j⟫ = c ⟪znth σ i, znth σ (i + 1)⟫

/-- `y` is admissible for the sequence `σ`: above all entries, and `c ⟪σ i, y⟫` has the color
forced by `σ (i + 1)`. -/
private def PairAdmits (c : 𝔐.N → 𝔐.N) (σ y : 𝔐.N) : Prop :=
  (∀ i < lh σ, znth σ i < y) ∧
    ∀ i, i + 1 < lh σ → c ⟪znth σ i, y⟫ = c ⟪znth σ i, znth σ (i + 1)⟫

/-- Characterization of the pre-homogeneous one-point extensions of `σ`: `y` is above all entries
and `c ⟪σ i, y⟫` has the color forced by `σ (i + 1)`.

Proof: the entries of `σ ⁀' y` are those of `σ` followed by `y`. The two defining conditions of
pre-homogeneity for the longer sequence split into those for `σ` and those for the pairs with `y`
as second entry. -/
private lemma isPreHom_seqCons_iff {c : 𝔐.N → 𝔐.N} {σ y : 𝔐.N} (hσ : Seq σ) :
    IsPreHom c (σ ⁀' y) ↔ IsPreHom c σ ∧ PairAdmits c σ y := by
  have hl : lh (σ ⁀' y) = lh σ + 1 := hσ.lh_seqCons y
  unfold PairAdmits
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨⟨fun i j hij hj ↦ ?_, fun i j hij hj ↦ ?_⟩, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · have := h₁ i j hij (hl ▸ hj.trans (lt_add_one _))
      rwa [hσ.znth_seqCons_of_lt (hij.trans hj), hσ.znth_seqCons_of_lt hj] at this
    · have hi1 : i + 1 < lh σ := lt_of_le_of_lt (succ_le_iff_lt.2 hij) hj
      have := h₂ i j hij (hl ▸ hj.trans (lt_add_one _))
      rwa [hσ.znth_seqCons_of_lt (hij.trans hj), hσ.znth_seqCons_of_lt hj,
        hσ.znth_seqCons_of_lt hi1] at this
    · have := h₁ i (lh σ) hi (hl ▸ lt_add_one _)
      rwa [hσ.znth_seqCons_of_lt hi, hσ.znth_seqCons_lh] at this
    · have hi' : i < lh σ := (lt_add_one i).trans hi
      have := h₂ i (lh σ) hi' (hl ▸ lt_add_one _)
      rwa [hσ.znth_seqCons_of_lt hi', hσ.znth_seqCons_lh,
        hσ.znth_seqCons_of_lt hi] at this
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨fun i j hij hj ↦ ?_, fun i j hij hj ↦ ?_⟩ <;> rw [hl, lt_succ_iff_le] at hj <;>
      rcases hj.lt_or_eq with hj | rfl
    · rw [hσ.znth_seqCons_of_lt (hij.trans hj), hσ.znth_seqCons_of_lt hj]
      exact h₁ i j hij hj
    · rw [hσ.znth_seqCons_of_lt hij, hσ.znth_seqCons_lh]
      exact h₃ i hij
    · rw [hσ.znth_seqCons_of_lt (hij.trans hj), hσ.znth_seqCons_of_lt hj]
      rw [hσ.znth_seqCons_of_lt (lt_of_le_of_lt (succ_le_iff_lt.2 hij) hj)]
      exact h₂ i j hij hj
    · rw [hσ.znth_seqCons_of_lt hij, hσ.znth_seqCons_lh]
      rcases (succ_le_iff_lt.2 hij).lt_or_eq with h | h
      · rw [hσ.znth_seqCons_of_lt h]
        exact h₄ i h
      · rw [h, hσ.znth_seqCons_lh]

/-- Admissibility is inherited: if `x < z` are admissible for `σ` and `c ⟪u, z⟫ = c ⟪u, x⟫` for
the last entry `u` of `σ`, then `z` is admissible for `σ ⁀' x`. The new entry `z` is above all
entries, and `c ⟪w, z⟫` has the color forced by `x` for `w` among the entries of `σ`. -/
private lemma pairAdmits_seqCons {c : 𝔐.N → 𝔐.N} {σ x z : 𝔐.N} (hseq : Seq σ)
    (hz : PairAdmits c σ z) (hxz : x < z)
    (hag : ∀ i, i + 1 = lh σ → c ⟪znth σ i, z⟫ = c ⟪znth σ i, x⟫) :
    PairAdmits c (σ ⁀' x) z := by
  refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hseq.lh_seqCons x, lt_succ_iff_le] at hi
    rcases hi.lt_or_eq with hi | rfl
    · rw [hseq.znth_seqCons_of_lt hi]
      exact hz.1 i hi
    · rw [hseq.znth_seqCons_lh]
      exact hxz
  · rw [hseq.lh_seqCons x] at hi
    have hi' : i < lh σ := lt_of_add_lt_add_right hi
    rw [hseq.znth_seqCons_of_lt hi']
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with h | h
    · rw [hseq.znth_seqCons_of_lt h]
      exact hz.2 i h
    · rw [h, hseq.znth_seqCons_lh]
      exact hag i h

/-- Pigeonhole for the pairs `⟪u, ·⟫`, `u` the last entry of `σ`: on an infinite set `Y` of
admissible entries, some `x` has infinitely many larger `z ∈ Y` with `c ⟪u, z⟫ = c ⟪u, x⟫`. -/
private lemma exists_pairAgree [ACA₀ 𝔐] {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) {k : 𝔐.N}
    (hk : ∀ i j, i < j → c ⟪i, j⟫ < k) {σ : 𝔐.N} {Y : Set 𝔐.N} (hY : Y ∈ 𝔐.sets)
    (hinf : IsInfinite Y) (hYA : ∀ y ∈ Y, PairAdmits c σ y) :
    ∃ x ∈ Y, IsInfinite {z | z ∈ Y ∧ x < z ∧
      ∀ i, i + 1 = lh σ → c ⟪znth σ i, z⟫ = c ⟪znth σ i, x⟫} := by
  have hcd := Model.DefinableFn.of_mem_funs hc
  by_cases hne : ∃ i₀, i₀ + 1 = lh σ
  · obtain ⟨i₀, hi₀⟩ := hne
    have hi (i : 𝔐.N) (h : i + 1 = lh σ) : i = i₀ := add_right_cancel (h.trans hi₀.symm)
    have hlt (y : 𝔐.N) (hy : y ∈ Y) : znth σ i₀ < y := (hYA y hy).1 i₀ (hi₀ ▸ lt_add_one i₀)
    classical
    have hg : (fun z ↦ if znth σ i₀ < z then c ⟪znth σ i₀, z⟫ else 0) ∈ 𝔐.funs :=
      RCA₀.fun_mem (by rm_definability)
    obtain ⟨x, hxY, hxinf⟩ := ACA₀.exists_infinite_color hY hinf hg (k := k + 1) fun y hy ↦ by
      show (if znth σ i₀ < y then c ⟪znth σ i₀, y⟫ else 0) < k + 1
      split_ifs with h
      · exact (hk _ y h).trans (lt_add_one k)
      · exact lt_of_le_of_lt zero_le (lt_add_one k)
    refine ⟨x, hxY, fun m ↦ ?_⟩
    obtain ⟨z, ⟨hzY, hxz, hgz⟩, hmz⟩ := hxinf m
    refine ⟨z, ⟨hzY, hxz, fun i h ↦ ?_⟩, hmz⟩
    rw [hi i h]
    simpa [hlt z hzY, hlt x hxY] using hgz
  · obtain ⟨x, hxY, -⟩ := hinf 0
    refine ⟨x, hxY, fun m ↦ ?_⟩
    obtain ⟨z, hzY, hz⟩ := hinf (max m x)
    exact ⟨z, ⟨hzY, (le_max_right m x).trans_lt hz, fun i hi ↦ absurd ⟨i, hi⟩ hne⟩,
      (le_max_left m x).trans_lt hz⟩

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- In `ACA₀`, a coloring `c` below `k` has a pre-homogeneous sequence `x₀ < x₁ < ⋯`, given by a
function `f` of the model, with `c ⟪xᵢ, xⱼ⟫ = c ⟪xᵢ, xᵢ₊₁⟫` for `i < j`. It is the path of
[`ACA₀.exists_preHomPath`](##ReverseMath.ACA₀.exists_preHomPath) for pre-homogeneous sequences
(`IsPreHom`), admissible entries (`PairAdmits`) and agreement with the last entry. -/
private lemma exists_preHom_function {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) {k : 𝔐.N}
    (hck : ∀ i j, i < j → c ⟪i, j⟫ < k) :
    ∃ f ∈ 𝔐.funs, (∀ i j, i < j → f i < f j) ∧
      ∀ i j, i < j → c ⟪f i, f j⟫ = c ⟪f i, f (i + 1)⟫ := by
  have hcd := Model.DefinableFn.of_mem_funs hc
  have hph0 : IsPreHom c (∅ : 𝔐.N) :=
    ⟨fun i j _ hj ↦ absurd (lh_empty (V := 𝔐.N) ▸ hj) (not_neg _),
      fun i j _ hj ↦ absurd (lh_empty (V := 𝔐.N) ▸ hj) (not_neg _)⟩
  obtain ⟨f, hf, hinc, hpath⟩ := ACA₀.exists_preHomPath (Ok := IsPreHom c)
    (A := PairAdmits c)
    (Agree := fun σ x z ↦ ∀ i, i + 1 = lh σ → c ⟪znth σ i, z⟫ = c ⟪znth σ i, x⟫)
    (by unfold IsPreHom; rm_definability) (by unfold PairAdmits; rm_definability) hph0
    (fun σ hσ ↦ hσ.1) (fun σ y hσ ↦ isPreHom_seqCons_iff hσ)
    (fun m ↦ ⟨m + 1, ⟨fun i hi ↦ absurd (lh_empty (V := 𝔐.N) ▸ hi) (not_neg _),
      fun i hi ↦ absurd (lh_empty (V := 𝔐.N) ▸ (lt_add_one i).trans hi) (not_neg _)⟩,
      lt_add_one m⟩)
    (fun σ hσ _ Y hY hinf hYA ↦ exists_pairAgree hc hck hY hinf hYA)
    (fun σ x z hσ _ _ hz hxz hag ↦ pairAdmits_seqCons hσ hz hxz hag)
  refine ⟨f, hf, fun i j hij ↦ hinc hij, fun i j hij ↦ ?_⟩
  obtain ⟨s, ⟨-, h₂⟩, hl, hz⟩ := hpath (j + 1)
  have := h₂ i j hij (hl ▸ lt_add_one j)
  rwa [hz i (hij.trans (lt_add_one j)), hz j (lt_add_one j),
    hz (i + 1) (lt_of_le_of_lt (succ_le_iff_lt.2 hij) (lt_add_one j))] at this

/-- In `ACA₀`, a pre-homogeneous sequence `f` gives a homogeneous set: `RT¹` (`BΣ⁰₂` holds in
`ACA₀`) for `i ↦ c ⟪f i, f (i + 1)⟫` gives an infinite set `G` of indices with one color, and
`{f i | i ∈ G}` is homogeneous. -/
private lemma exists_homogeneous_of_preHom {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) {k : 𝔐.N}
    (hck : ∀ i j, i < j → c ⟪i, j⟫ < k) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinc : ∀ i j, i < j → f i < f j)
    (hcol : ∀ i j, i < j → c ⟪f i, f j⟫ = c ⟪f i, f (i + 1)⟫) :
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ Model.HomogeneousFor c H := by
  have hcd := Model.DefinableFn.of_mem_funs hc
  have hfd := Model.DefinableFn.of_mem_funs hf
  have hd : (fun i ↦ c ⟪f i, f (i + 1)⟫) ∈ 𝔐.funs := RCA₀.fun_mem (by rm_definability)
  obtain ⟨G, hG, hGinf, a, ha⟩ := BSigma0.rt1 (bSigma0_of_aca₀ 𝔐 2) k _ hd
    fun i ↦ hck _ _ (hinc _ _ (lt_add_one i))
  obtain ⟨H, hH, hHinf, hmem⟩ := RCA₀.exists_image_set hf (fun _ _ h ↦ hinc _ _ h) hG hGinf
  refine ⟨H, hH, hHinf, a, fun u hu v hv huv ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := (hmem u).1 hu
  obtain ⟨j, hj, rfl⟩ := (hmem v).1 hv
  have hij : i < j := lt_of_not_ge fun h ↦ by
    rcases h.lt_or_eq with h | rfl
    · exact absurd huv (not_lt.2 (hinc j i h).le)
    · exact _root_.lt_irrefl _ huv
  rw [hcol i j hij]
  exact ha i hi

/-- **`ACA₀` proves Ramsey's theorem for pairs**, for every number `k` of the model ([Simpson2009],
Lemma III.7.4). The proof is that of [Hirschfeldt2014], Exercise 6.8: a pre-homogeneous sequence
`x₀ < x₁ < ⋯` is obtained as the leftmost path through the good sequences, and `RT¹` for
`i ↦ c ⟪xᵢ, xᵢ₊₁⟫` gives an infinite set `G` of indices; then `{xᵢ | i ∈ G}` is homogeneous. -/
theorem rt2 (k : 𝔐.N) : RT2 𝔐 k := by
  intro c hc hck
  obtain ⟨f, hf, hinc, hcol⟩ := exists_preHom_function hc hck
  exact exists_homogeneous_of_preHom hc hck hf hinc hcol

/-- **`ACA₀` proves stable Ramsey's theorem for pairs**, for every number `k` of the model: `RT²_k`
implies `SRT²_k` ([`RT2.srt2`](##ReverseMath.RT2.srt2)). -/
theorem srt2 (k : 𝔐.N) : SRT2 𝔐 k :=
  (rt2 k).srt2

end ACA₀

/-! ## Semantic consequence

The same results as statements `T ⊨ₛ P` ([`Entails`](##ReverseMath.Entails)). As in
[`Principles.Ramsey`](##ReverseMath.Principles.Ramsey), the conclusion is `∃ _ : RCA₀ 𝔐, P 𝔐`,
and standard numbers `k : ℕ` are cast into `𝔐.N`. -/

/-- `ACA₀` proves `RT²_k` for every standard `k`,
e.g. `ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 2`. -/
theorem aca₀_entails_rt2 (k : ℕ) : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 k :=
  fun _ _ ↦ ⟨inferInstance, ACA₀.rt2 _⟩

/-- `ACA₀` proves `RT²_k` for every `k` of the model, that is `RT²_{<∞}`. -/
theorem aca₀_entails_rt2_all : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT2 𝔐 k :=
  fun _ _ ↦ ⟨inferInstance, fun k ↦ ACA₀.rt2 k⟩

/-- `ACA₀` proves `SRT²_k` for every standard `k`. -/
theorem aca₀_entails_srt2 (k : ℕ) : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, SRT2 𝔐 k :=
  fun _ _ ↦ ⟨inferInstance, ACA₀.srt2 _⟩

/-- `ACA₀` proves `SRT²_k` for every `k` of the model, that is `SRT²_{<∞}`. -/
theorem aca₀_entails_srt2_all : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, SRT2 𝔐 k :=
  fun _ _ ↦ ⟨inferInstance, fun k ↦ ACA₀.srt2 k⟩

end ReverseMath
