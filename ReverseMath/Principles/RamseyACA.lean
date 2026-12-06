module

public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.RamseyBounding
public import ReverseMath.Principles.Trees

/-!
# Ramsey's theorem for pairs in `ACA₀`

[`ACA₀`](##ReverseMath.ACA₀) proves Ramsey's theorem for pairs `RT²_k`, for every number `k` of the
model, and hence stable Ramsey's theorem `SRT²_k` ([Simpson2009], §III.7).

## Main results

* `ACA₀.rt2`: `ACA₀` proves `RT²_k` for every `k` of the model.
* `ACA₀.srt2`: `ACA₀` proves `SRT²_k` for every `k` of the model.
* `aca₀_entails_rt2`, `aca₀_entails_rt2_all`, `aca₀_entails_srt2`, `aca₀_entails_srt2_all`: the
  same results as `⊨ₛ` statements.

## Implementation notes

The proof builds a pre-homogeneous sequence `x₀ < x₁ < ⋯`, that is, `c ⟪xᵢ, xⱼ⟫` depends only on
`i` for `i < j`, and applies `RT¹` to the coloring `i ↦ c ⟪xᵢ, xᵢ₊₁⟫`.

* A finite sequence `σ` is *pre-homogeneous* if it is increasing and
  `c ⟪σ i, σ j⟫ = c ⟪σ i, σ (i+1)⟫` for `i < j < lh σ`. It is *good* if it is pre-homogeneous and
  has unboundedly many pre-homogeneous one-point extensions `σ ⁀' y`.
* The good sequences form a set by arithmetical comprehension. Every good `σ` has a good
  extension `σ ⁀' x`: by arithmetical bounding (the pigeonhole principle for the finitely many
  colors), some `x` among the extensions has infinitely many larger extensions `z` with the same
  color `c ⟪u, z⟫` for the last entry `u` of `σ`. The extensions of `σ ⁀' x` include these `z`.
* The leftmost path through the good sequences
  ([`RCA₀.exists_isFunPath`](##ReverseMath.RCA₀.exists_isFunPath)) is a pre-homogeneous sequence.
  `RT¹` ([`BSigma0.rt1`](##ReverseMath.BSigma0.rt1), since `ACA₀` proves `BΣ⁰₂`) gives an infinite
  set `G` of indices on which `i ↦ c ⟪xᵢ, xᵢ₊₁⟫` is constant, and `{xᵢ | i ∈ G}` is homogeneous.

## See also

* [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): `RT2`, `SRT2` and `RT¹`.
* [`Principles.Trees`](##ReverseMath.Principles.Trees): the leftmost-path construction.

## References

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

/-- `σ` is good: a pre-homogeneous sequence with unboundedly many pre-homogeneous one-point
extensions. -/
private def Good (c : 𝔐.N → 𝔐.N) (σ : 𝔐.N) : Prop :=
  Seq σ ∧ IsPreHom c σ ∧ ∀ m, ∃ y, IsPreHom c (σ ⁀' y) ∧ m < y

/-- Characterization of the pre-homogeneous one-point extensions of `σ`: `y` is above all entries
and `c ⟪σ i, y⟫` has the color forced by `σ (i + 1)`.

Proof: the entries of `σ ⁀' y` are those of `σ` followed by `y`. The two defining conditions of
pre-homogeneity for the longer sequence split into those for `σ` and those for the pairs with `y`
as second entry. -/
private lemma isPreHom_seqCons_iff {c : 𝔐.N → 𝔐.N} {σ y : 𝔐.N} (hσ : Seq σ) :
    IsPreHom c (σ ⁀' y) ↔ IsPreHom c σ ∧ (∀ i < lh σ, znth σ i < y) ∧
      ∀ i, i + 1 < lh σ → c ⟪znth σ i, y⟫ = c ⟪znth σ i, znth σ (i + 1)⟫ := by
  have hl : lh (σ ⁀' y) = lh σ + 1 := hσ.lh_seqCons y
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

/-- Two pre-homogeneous extensions `σ ⁀' x` and `σ ⁀' z` of `σ`, with `x < z`, whose colors
`c ⟪u, ·⟫` against the last entry `u` of `σ` agree (as `if u < y then c ⟪u, y⟫ else 0`), combine
to the pre-homogeneous sequence `(σ ⁀' x) ⁀' z`: the new entry `z` is above all entries, and
`c ⟪w, z⟫` has the color forced by `x` for `w` among the entries of `σ`. -/
private lemma isPreHom_seqCons_seqCons {c : 𝔐.N → 𝔐.N} {σ x z u : 𝔐.N} (hseq : Seq σ)
    (hu : ∀ i, i + 1 = lh σ → znth σ i = u) (hxY : IsPreHom c (σ ⁀' x))
    (hzY : IsPreHom c (σ ⁀' z)) (hxz : x < z)
    (hgz : (if u < z then c ⟪u, z⟫ else 0) = (if u < x then c ⟪u, x⟫ else 0)) :
    IsPreHom c ((σ ⁀' x) ⁀' z) := by
  refine (isPreHom_seqCons_iff (hseq.seqCons x)).2 ⟨hxY, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [hseq.lh_seqCons x, lt_succ_iff_le] at hi
    rcases hi.lt_or_eq with hi | rfl
    · rw [hseq.znth_seqCons_of_lt hi]
      exact ((isPreHom_seqCons_iff hseq).1 hzY).2.1 i hi
    · rw [hseq.znth_seqCons_lh]
      exact hxz
  · rw [hseq.lh_seqCons x] at hi
    have hi' : i < lh σ := lt_of_add_lt_add_right hi
    obtain ⟨-, hz₂, hz₃⟩ := (isPreHom_seqCons_iff hseq).1 hzY
    obtain ⟨-, hx₂, -⟩ := (isPreHom_seqCons_iff hseq).1 hxY
    rw [hseq.znth_seqCons_of_lt hi']
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with h | h
    · rw [hseq.znth_seqCons_of_lt h]
      exact hz₃ i h
    · have hui := hu i h
      rw [h, hseq.znth_seqCons_lh, hui]
      have h1 : u < z := hui ▸ hz₂ i hi'
      have h2 : u < x := hui ▸ hx₂ i hi'
      simpa [h1, h2] using hgz

/-- In `ACA₀`, every good sequence has a good one-point extension. By the pigeonhole principle
for the finitely many colors `c ⟪u, ·⟫`, `u` the last entry of `σ`, some pre-homogeneous extension
`σ ⁀' x` has infinitely many larger pre-homogeneous extensions `σ ⁀' z` of the same color. -/
private lemma exists_good_child [ACA₀ 𝔐] {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) {k : 𝔐.N}
    (hk : ∀ i j, i < j → c ⟪i, j⟫ < k) {σ : 𝔐.N} (hσ : Good c σ) : ∃ x, Good c (σ ⁀' x) := by
  obtain ⟨hseq, hph, hinf⟩ := hσ
  have hcd := Model.DefinableFn.of_mem_funs hc
  -- the last entry of `σ`, or `0` if `σ` is empty
  obtain ⟨u, hu⟩ : ∃ u, ∀ i, i + 1 = lh σ → znth σ i = u := by
    by_cases h : ∃ i, i + 1 = lh σ
    · obtain ⟨i₀, hi₀⟩ := h
      exact ⟨znth σ i₀, fun i hi ↦ by rw [add_right_cancel (hi.trans hi₀.symm)]⟩
    · exact ⟨0, fun i hi ↦ absurd ⟨i, hi⟩ h⟩
  have hYs : {y | IsPreHom c (σ ⁀' y)} ∈ 𝔐.sets := by
    simp only [IsPreHom]
    exact ACA₀.setOf_mem
  classical
  have hg : (fun z ↦ if u < z then c ⟪u, z⟫ else 0) ∈ 𝔐.funs :=
    RCA₀.fun_mem (by rm_definability)
  obtain ⟨x, hxY, hxinf⟩ := ACA₀.exists_infinite_color (k := k + 1) hYs hinf hg fun y _ ↦ by
    show (if u < y then c ⟪u, y⟫ else 0) < k + 1
    split_ifs with h
    · exact (hk u y h).trans (lt_add_one k)
    · exact lt_of_le_of_lt zero_le (lt_add_one k)
  refine ⟨x, hseq.seqCons x, hxY, fun m ↦ ?_⟩
  obtain ⟨z, ⟨hzY, hxz, hgz⟩, hmz⟩ := hxinf m
  exact ⟨z, isPreHom_seqCons_seqCons hseq hu hxY hzY hxz hgz, hmz⟩

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- In `ACA₀`, a coloring `c` below `k` has a pre-homogeneous sequence `x₀ < x₁ < ⋯`, given by a
function `f` of the model, with `c ⟪xᵢ, xⱼ⟫ = c ⟪xᵢ, xᵢ₊₁⟫` for `i < j`. It is the leftmost path
through the good sequences. -/
private lemma exists_preHom_function {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) {k : 𝔐.N}
    (hck : ∀ i j, i < j → c ⟪i, j⟫ < k) :
    ∃ f ∈ 𝔐.funs, (∀ i j, i < j → f i < f j) ∧
      ∀ i j, i < j → c ⟪f i, f j⟫ = c ⟪f i, f (i + 1)⟫ := by
  have hcd := Model.DefinableFn.of_mem_funs hc
  have hE : {σ | Good c σ} ∈ 𝔐.sets := by
    simp only [Good, IsPreHom]
    exact ACA₀.setOf_mem
  have hph0 : IsPreHom c (∅ : 𝔐.N) :=
    ⟨fun i j _ hj ↦ absurd (lh_empty (V := 𝔐.N) ▸ hj) (not_neg _),
      fun i j _ hj ↦ absurd (lh_empty (V := 𝔐.N) ▸ hj) (not_neg _)⟩
  obtain ⟨f, hf, hpath⟩ := RCA₀.exists_isFunPath hE
    ⟨seq_empty, hph0, fun m ↦ ⟨m + 1, (isPreHom_seqCons_iff seq_empty).2 ⟨hph0,
      fun i hi ↦ absurd (lh_empty (V := 𝔐.N) ▸ hi) (not_neg _),
      fun i hi ↦ absurd (lh_empty (V := 𝔐.N) ▸ (lt_add_one i).trans hi) (not_neg _)⟩,
      lt_add_one m⟩⟩ fun σ hσ ↦ exists_good_child hc hck hσ
  refine ⟨f, hf, fun i j hij ↦ ?_, fun i j hij ↦ ?_⟩
  · obtain ⟨s, ⟨-, ⟨h₁, -⟩, -⟩, hl, hz⟩ := hpath (j + 1)
    have := h₁ i j hij (hl ▸ lt_add_one j)
    rwa [hz i (hij.trans (lt_add_one j)), hz j (lt_add_one j)] at this
  · obtain ⟨s, ⟨-, ⟨-, h₂⟩, -⟩, hl, hz⟩ := hpath (j + 1)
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
  have hge (i : 𝔐.N) : i ≤ f i := by
    refine ACA₀.induction (P := fun i ↦ i ≤ f i) zero_le (fun i ih ↦ ?_) i
    exact succ_le_iff_lt.2 (lt_of_le_of_lt ih (hinc i (i + 1) (lt_add_one i)))
  have hd : (fun i ↦ c ⟪f i, f (i + 1)⟫) ∈ 𝔐.funs := RCA₀.fun_mem (by rm_definability)
  obtain ⟨G, hG, hGinf, a, ha⟩ := BSigma0.rt1 (bSigma0_of_aca₀ 𝔐 2) k _ hd
    fun i ↦ hck _ _ (hinc _ _ (lt_add_one i))
  refine ⟨{n | ∃ i ≤ n, i ∈ G ∧ f i = n}, RCA₀.setOf_mem (by rm_definability), fun m ↦ ?_, a, ?_⟩
  · obtain ⟨i, hi, hmi⟩ := hGinf m
    exact ⟨f i, ⟨i, hge i, hi, rfl⟩, hmi.trans_le (hge i)⟩
  · rintro _ ⟨i, -, hi, rfl⟩ _ ⟨j, -, hj, rfl⟩ huv
    have hij : i < j := lt_of_not_ge fun h ↦ by
      rcases h.lt_or_eq with h | rfl
      · exact absurd huv (not_lt.2 (hinc j i h).le)
      · exact _root_.lt_irrefl _ huv
    rw [hcol i j hij]
    exact ha i hi

/-- **`ACA₀` proves Ramsey's theorem for pairs** ([Simpson2009], §III.7), for every number `k` of
the model. A pre-homogeneous sequence `x₀ < x₁ < ⋯` is obtained as the leftmost path through the
good sequences, and `RT¹` for `i ↦ c ⟪xᵢ, xᵢ₊₁⟫` gives an infinite set `G` of indices; then
`{xᵢ | i ∈ G}` is homogeneous. -/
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
