module

public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.PreHomogeneous
public import ReverseMath.Principles.Ramsey
public import ReverseMath.Principles.RamseyACA
public import ReverseMath.RCA0.Finite

/-!
# Ramsey's theorem for triples

`RT³₂` is equivalent to arithmetical comprehension over [`RCA₀`](##ReverseMath.RCA₀) ([Simpson2009],
Theorem III.7.6, due to Simpson after [Jockusch1972]), and `ACA₀` proves `RT³_k` for every `k` of
the model.

## Main results

* `RCA₀.rangeInj_of_rt3`, `RCA₀.aca_of_rt3`: over `RCA₀`, `RT³₂` implies `RangeInj`, the existence
  of the range of every injective function, and hence `ACA`.
* `ACA₀.rt3`: `ACA₀` proves `RT³_k` for every `k` of the model.
* `RCA₀.rt3_iff_aca`: over `RCA₀`, `RT³₂ ↔ ACA`.
* `rt3_entails_aca₀`, `aca₀_entails_rt3`, `aca₀_entails_rt3_all`: the same results as `⊨ₛ`
  statements.

## Implementation notes

* **`RT³₂ → ACA`** ([Simpson2009], Lemma III.7.5; [Jockusch1972] for computable colorings). For an
  injective `f`, color `⟪⟪x, y⟫, z⟫` by `1` if `f m < x` for some `m` with `y ≤ m < z`, and by `0`
  otherwise. A homogeneous set `H` of color `1` is impossible: for `x ∈ H` each interval `[y, z)`
  between elements of `H` above `x` would contain an `m` with `f m < x`, but by injectivity only
  boundedly many `m` have `f m < x`. On a homogeneous set of color `0`, for `x < y` in `H` and
  `n < x`: `n` is in the range of `f` iff `n = f m` for some `m < y`. So the range is `Δ⁰₁` in `H`.
* **`ACA₀ → RT³_k`.** As for pairs ([`Principles.RamseyACA`](##ReverseMath.Principles.RamseyACA)),
  with one more level: a finite sequence `σ` is pre-homogeneous if `c ⟪⟪σ i, σ j⟫, σ m⟫` depends
  only on `i < j` for `j < m < lh σ`. The path construction of
  [`Principles.PreHomogeneous`](##ReverseMath.Principles.PreHomogeneous) gives an increasing
  `f` with `c ⟪⟪f i, f j⟫, f m⟫ = c ⟪⟪f i, f j⟫, f (j + 1)⟫` for `i < j < m`; the coloring
  `⟪i, j⟫ ↦ c ⟪⟪f i, f j⟫, f (j + 1)⟫` of pairs has an infinite homogeneous set `G` by `RT²`
  ([`ACA₀.rt2`](##ReverseMath.ACA₀.rt2)), and `{f i | i ∈ G}` is homogeneous. The pigeonhole step is
  the iterated pigeonhole principle for the colors `c ⟪⟪σ i, u⟫, ·⟫`, `u` the last entry of `σ`,
  over `i < lh σ`.

## See also

* [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): `RT3`.
* [`Principles.RamseyACA`](##ReverseMath.Principles.RamseyACA): `ACA₀` proves `RT²`.
* [`Principles.ACA`](##ReverseMath.Principles.ACA): `RangeInj` and `ACA`.

## References

* [Hirschfeldt2014]
* [Jockusch1972]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## `RT³₂` implies `ACA` -/

open Classical in
/-- The coloring of the triple `⟪⟪x, y⟫, z⟫` by `1` if `f m < x` for some `m` with `y ≤ m < z`, and
by `0` otherwise. -/
private noncomputable def injColor (f : 𝔐.N → 𝔐.N) (p : 𝔐.N) : 𝔐.N :=
  if ∃ m < π₂ p, π₂ (π₁ p) ≤ m ∧ f m < π₁ (π₁ p) then 1 else 0

private lemma injColor_triple_eq_one (f : 𝔐.N → 𝔐.N) (x y z : 𝔐.N) :
    injColor f ⟪⟪x, y⟫, z⟫ = 1 ↔ ∃ m < z, y ≤ m ∧ f m < x := by
  by_cases h : ∃ m < z, y ≤ m ∧ f m < x <;> simp [injColor, h]

private lemma injColor_lt_two (f : 𝔐.N → 𝔐.N) (p : 𝔐.N) : injColor f p < 2 := by
  unfold injColor
  split_ifs
  · exact one_lt_two
  · exact Arithmetic.two_pos

private lemma injColor_mem_funs [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs) :
    injColor f ∈ 𝔐.funs := by
  classical
  have hfd := Model.DefinableFn.of_mem_funs hf
  exact RCA₀.fun_mem (by unfold injColor; rm_definability)

/-- **An injective function of the model has boundedly many arguments below any value** in `RCA₀`:
for every `x` there is `b` with `m < b` whenever `f m < x`. The range of `f` below `x` is a finite
set `V` by bounded `Σ⁰₁` comprehension. By `Σ⁰₁` bounding, every value in `V` is attained below
some `b`; if `f m < x` and `b ≤ m`, then `f m = f n` for some `n < b`, contradicting injectivity. -/
private lemma exists_bound_of_injective [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinj : Function.Injective f) (x : 𝔐.N) : ∃ b, ∀ m, f m < x → m < b := by
  have hfd := Model.DefinableFn.of_mem_funs hf
  obtain ⟨V, hV, hVmem⟩ : ∃ V ∈ 𝔐.sets, ∀ v, v ∈ V ↔ v < x ∧ ∃ n, f n = v :=
    ⟨_, RCA₀.bounded_sigma01_comprehension (φ := fun i ↦ ∃ n, f n = i) x, fun _ ↦ Iff.rfl⟩
  obtain ⟨b, hb⟩ := RCA₀.bounding (a := x) (R := fun v n ↦ v ∉ V ∨ f n = v) (fun v hv ↦ by
    by_cases hmem : ∃ n, f n = v
    · obtain ⟨n, hn⟩ := hmem
      exact ⟨n, .inr hn⟩
    · exact ⟨0, .inl fun h ↦ hmem ((hVmem v).1 h).2⟩)
  refine ⟨b, fun m hm ↦ ?_⟩
  obtain ⟨n, hn, hR⟩ := hb (f m) hm
  rcases hR with hR | hR
  · exact absurd ((hVmem _).2 ⟨hm, m, rfl⟩) hR
  · exact hinj hR ▸ hn

/-- A homogeneous set of color `1` is impossible: for `x ∈ H`, each `[y, z)` with `x < y < z` in `H`
would contain an `m` with `f m < x`, but only boundedly many `m` have `f m < x`. -/
private lemma false_of_color_one [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinj : Function.Injective f) {H : Set 𝔐.N} (hHinf : IsInfinite H)
    (h1 : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → ∃ m < z, y ≤ m ∧ f m < x) : False := by
  obtain ⟨x, hx, -⟩ := hHinf 0
  obtain ⟨b, hb⟩ := exists_bound_of_injective hf hinj x
  obtain ⟨y, hy, hby⟩ := hHinf (b + x)
  obtain ⟨z, hz, hyz⟩ := hHinf y
  obtain ⟨m, -, hym, hfm⟩ := h1 x hx y hy z hz (lt_of_le_of_lt le_add_self hby) hyz
  exact absurd (hb m hfm) (not_lt.2 (le_self_add.trans (hby.le.trans hym)))

/-- On a homogeneous set `H` of color `0`, for `n < x < y` in `H`, `n` is in the range of `f` iff
`n = f m` for some `m < y`: if `n = f m` with `y ≤ m`, then `m < z` for some `z ∈ H` and `m` would
lie in `[y, z)` with `f m < x`. -/
private lemma mem_range_iff_of_color_zero {f : 𝔐.N → 𝔐.N} {H : Set 𝔐.N} (hHinf : IsInfinite H)
    (h0 : ∀ x ∈ H, ∀ y ∈ H, ∀ z ∈ H, x < y → y < z → ¬∃ m < z, y ≤ m ∧ f m < x) (n : 𝔐.N) :
    n ∈ Set.range f ↔ ∀ x ∈ H, ∀ y ∈ H, n < x → x < y → ∃ m < y, f m = n := by
  constructor
  · rintro ⟨m₀, rfl⟩ x hx y hy hnx hxy
    refine ⟨m₀, lt_of_not_ge fun hym ↦ ?_, rfl⟩
    obtain ⟨z, hz, hmz⟩ := hHinf m₀
    exact h0 x hx y hy z hz hxy (hym.trans_lt hmz) ⟨m₀, hmz, hym, hnx⟩
  · intro h
    obtain ⟨x, hx, hnx⟩ := hHinf n
    obtain ⟨y, hy, hxy⟩ := hHinf x
    obtain ⟨m, -, hm⟩ := h x hx y hy hnx hxy
    exact ⟨m, hm⟩

namespace RCA₀

/-- **`RT³₂` implies the existence of the range of every injection over `RCA₀`** ([Simpson2009],
Lemma III.7.5, with the range of `f` in place of a `Σ⁰₁` set). For an injective `f`, color
`⟪⟪x, y⟫, z⟫` by `1` if `f m < x` for some `m` with `y ≤ m < z`, and by `0` otherwise. An infinite
homogeneous set `H` of color `1` is impossible (`false_of_color_one`). If `H` has color `0`, then
`n ∈ range f` iff `n = f m` for some `m < y` whenever `n < x < y` in `H`, which is `Δ⁰₁` in `H`
(`mem_range_iff_of_color_zero`). -/
theorem rangeInj_of_rt3 [RCA₀ 𝔐] (h : RT3 𝔐 2) : RangeInj 𝔐 := by
  intro f hf hinj
  obtain ⟨H, hH, hHinf, a, ha⟩ := h (injColor f) (injColor_mem_funs hf) fun _ _ _ _ _ ↦
    injColor_lt_two f _
  by_cases ha1 : a = 1
  · exact (false_of_color_one hf hinj hHinf fun x hx y hy z hz hxy hyz ↦
      (injColor_triple_eq_one f x y z).1 (ha1 ▸ ha x hx y hy z hz hxy hyz)).elim
  have hiff := mem_range_iff_of_color_zero hHinf fun x hx y hy z hz hxy hyz hc ↦
    ha1 ((ha x hx y hy z hz hxy hyz).symm.trans ((injColor_triple_eq_one f x y z).2 hc))
  have hset : Set.range f =
      {n | ∃ x ∈ H, ∃ y ∈ H, n < x ∧ x < y ∧ ∃ m < y, f m = n} := by
    ext n
    refine ⟨fun hn ↦ ?_, fun ⟨_, _, _, _, _, _, m, _, hm⟩ ↦ ⟨m, hm⟩⟩
    obtain ⟨x, hx, hnx⟩ := hHinf n
    obtain ⟨y, hy, hxy⟩ := hHinf x
    exact ⟨x, hx, y, hy, hnx, hxy, (hiff n).1 hn x hx y hy hnx hxy⟩
  have hfd := Model.DefinableFn.of_mem_funs hf
  rw [hset]
  refine RCA₀.setOf_mem (by rm_definability)
    ((show 𝔐.DefinablePred (𝚷⁰ 1)
      fun n ↦ ∀ x ∈ H, ∀ y ∈ H, n < x → x < y → ∃ m < y, f m = n by rm_definability).of_iff
      fun v ↦ ?_)
  dsimp only
  rw [← hiff (v 0)]
  exact Set.ext_iff.1 hset (v 0)

/-- **`RT³₂` implies `ACA` over `RCA₀`** ([Simpson2009], Lemma III.7.5), by the existence of the
range of every injection. -/
theorem aca_of_rt3 [RCA₀ 𝔐] (h : RT3 𝔐 2) : ACA 𝔐 :=
  aca_iff_rangeInj.2 (rangeInj_of_rt3 h)

end RCA₀

/-! ## `ACA₀` proves `RT³` -/

/-- `σ` is pre-homogeneous for the coloring `c` of triples: increasing, with
`c ⟪⟪σ i, σ j⟫, σ m⟫` determined by `i < j` for `i < j < m < lh σ`. -/
private def IsPreHom3 (c : 𝔐.N → 𝔐.N) (σ : 𝔐.N) : Prop :=
  (∀ i j, i < j → j < lh σ → znth σ i < znth σ j) ∧
    ∀ i j m, i < j → j < m → m < lh σ →
      c ⟪⟪znth σ i, znth σ j⟫, znth σ m⟫ = c ⟪⟪znth σ i, znth σ j⟫, znth σ (j + 1)⟫

/-- `y` is admissible for the sequence `σ`: above all entries, and `c ⟪⟪σ i, σ j⟫, y⟫` has the
color forced by `σ (j + 1)`. -/
private def TriAdmits (c : 𝔐.N → 𝔐.N) (σ y : 𝔐.N) : Prop :=
  (∀ i < lh σ, znth σ i < y) ∧ ∀ i j, i < j → j + 1 < lh σ →
    c ⟪⟪znth σ i, znth σ j⟫, y⟫ = c ⟪⟪znth σ i, znth σ j⟫, znth σ (j + 1)⟫

/-- Characterization of the pre-homogeneous one-point extensions of `σ`: `y` is admissible.

Proof: the entries of `σ ⁀' y` are those of `σ` followed by `y`. The two conditions of
pre-homogeneity for the longer sequence split into those for `σ` and those for the triples with
`y` as last entry; the entry `(σ ⁀' y) (j + 1)` is `y` for the last `j`. -/
private lemma isPreHom3_seqCons_mp {c : 𝔐.N → 𝔐.N} {σ y : 𝔐.N} (hσ : Seq σ) :
    IsPreHom3 c (σ ⁀' y) → IsPreHom3 c σ ∧ TriAdmits c σ y := by
  have hl : lh (σ ⁀' y) = lh σ + 1 := hσ.lh_seqCons y
  unfold TriAdmits
  rintro ⟨h₁, h₂⟩
  refine ⟨⟨fun i j hij hj ↦ ?_, fun i j m hij hjm hm ↦ ?_⟩, fun i hi ↦ ?_, fun i j hij hj ↦ ?_⟩
  · have := h₁ i j hij (hl ▸ hj.trans (lt_add_one _))
    rwa [hσ.znth_seqCons_of_lt (hij.trans hj), hσ.znth_seqCons_of_lt hj] at this
  · have hj1 : j + 1 < lh σ := lt_of_le_of_lt (succ_le_iff_lt.2 hjm) hm
    have := h₂ i j m hij hjm (hl ▸ hm.trans (lt_add_one _))
    rwa [hσ.znth_seqCons_of_lt (hij.trans hjm |>.trans hm), hσ.znth_seqCons_of_lt (hjm.trans hm),
      hσ.znth_seqCons_of_lt hm, hσ.znth_seqCons_of_lt hj1] at this
  · have := h₁ i (lh σ) hi (hl ▸ lt_add_one _)
    rwa [hσ.znth_seqCons_of_lt hi, hσ.znth_seqCons_lh] at this
  · have hj' : j < lh σ := (lt_add_one j).trans hj
    have := h₂ i j (lh σ) hij hj' (hl ▸ lt_add_one _)
    rwa [hσ.znth_seqCons_of_lt (hij.trans hj'), hσ.znth_seqCons_of_lt hj',
      hσ.znth_seqCons_lh, hσ.znth_seqCons_of_lt hj] at this

private lemma isPreHom3_seqCons_mpr {c : 𝔐.N → 𝔐.N} {σ y : 𝔐.N} (hσ : Seq σ) :
    IsPreHom3 c σ ∧ TriAdmits c σ y → IsPreHom3 c (σ ⁀' y) := by
  have hl : lh (σ ⁀' y) = lh σ + 1 := hσ.lh_seqCons y
  unfold TriAdmits
  rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
  refine ⟨fun i j hij hj ↦ ?_, fun i j m hij hjm hm ↦ ?_⟩
  · rw [hl, lt_succ_iff_le] at hj
    rcases hj.lt_or_eq with hj | rfl
    · rw [hσ.znth_seqCons_of_lt (hij.trans hj), hσ.znth_seqCons_of_lt hj]
      exact h₁ i j hij hj
    · rw [hσ.znth_seqCons_of_lt hij, hσ.znth_seqCons_lh]
      exact h₃ i hij
  · rw [hl, lt_succ_iff_le] at hm
    rcases hm.lt_or_eq with hm | rfl
    · have hj1 : j + 1 < lh σ := lt_of_le_of_lt (succ_le_iff_lt.2 hjm) hm
      rw [hσ.znth_seqCons_of_lt (hij.trans hjm |>.trans hm),
        hσ.znth_seqCons_of_lt (hjm.trans hm), hσ.znth_seqCons_of_lt hm,
        hσ.znth_seqCons_of_lt hj1]
      exact h₂ i j m hij hjm hm
    · rw [hσ.znth_seqCons_of_lt (hij.trans hjm), hσ.znth_seqCons_of_lt hjm,
        hσ.znth_seqCons_lh]
      rcases (succ_le_iff_lt.2 hjm).lt_or_eq with h | h
      · rw [hσ.znth_seqCons_of_lt h]
        exact h₄ i j hij h
      · rw [h, hσ.znth_seqCons_lh]

private lemma isPreHom3_seqCons_iff {c : 𝔐.N → 𝔐.N} {σ y : 𝔐.N} (hσ : Seq σ) :
    IsPreHom3 c (σ ⁀' y) ↔ IsPreHom3 c σ ∧ TriAdmits c σ y :=
  ⟨isPreHom3_seqCons_mp hσ, isPreHom3_seqCons_mpr hσ⟩

/-- Admissibility is inherited: if `x < z` are admissible for `σ` and
`c ⟪⟪σ i, u⟫, z⟫ = c ⟪⟪σ i, u⟫, x⟫` for `i` below the last index of `σ`, with `u` the last entry,
then `z` is admissible for `σ ⁀' x`. The new entry `z` is above all entries, and the colors
`c ⟪⟪w, w'⟫, z⟫` for `w < w'` among the entries of `σ` are forced by `σ` or by `x`. -/
private lemma triAdmits_seqCons {c : 𝔐.N → 𝔐.N} {σ x z : 𝔐.N} (hseq : Seq σ)
    (hz : TriAdmits c σ z) (hxz : x < z)
    (hag : ∀ i j, i < j → j + 1 = lh σ →
      c ⟪⟪znth σ i, znth σ j⟫, z⟫ = c ⟪⟪znth σ i, znth σ j⟫, x⟫) :
    TriAdmits c (σ ⁀' x) z := by
  refine ⟨fun i hi ↦ ?_, fun i j hij hj ↦ ?_⟩
  · rw [hseq.lh_seqCons x, lt_succ_iff_le] at hi
    rcases hi.lt_or_eq with hi | rfl
    · rw [hseq.znth_seqCons_of_lt hi]
      exact hz.1 i hi
    · rw [hseq.znth_seqCons_lh]
      exact hxz
  · rw [hseq.lh_seqCons x] at hj
    have hj' : j < lh σ := lt_of_add_lt_add_right hj
    rw [hseq.znth_seqCons_of_lt (hij.trans hj'), hseq.znth_seqCons_of_lt hj']
    rcases (lt_succ_iff_le.1 hj).lt_or_eq with h | h
    · rw [hseq.znth_seqCons_of_lt h]
      exact hz.2 i j hij h
    · rw [h, hseq.znth_seqCons_lh]
      exact hag i j hij h

/-- Pigeonhole for the colors `c ⟪⟪σ i, u⟫, ·⟫`, `i < j₀`, where `u = σ j₀` is the last entry of
`σ`: on an infinite set `Y` of admissible entries, some `x` has infinitely many larger `z ∈ Y` with
`c ⟪⟪σ i, u⟫, z⟫ = c ⟪⟪σ i, u⟫, x⟫` for all `i < j₀`. This is iterated pigeonhole
([`ACA₀.exists_iterated_color`](##ReverseMath.ACA₀.exists_iterated_color)). -/
private lemma exists_triAgree [ACA₀ 𝔐] {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) {k : 𝔐.N}
    (hk : ∀ i j l, i < j → j < l → c ⟪⟪i, j⟫, l⟫ < k) {σ : 𝔐.N} (hσ : IsPreHom3 c σ)
    {Y : Set 𝔐.N} (hY : Y ∈ 𝔐.sets) (hinf : IsInfinite Y) (hYA : ∀ y ∈ Y, TriAdmits c σ y) :
    ∃ x ∈ Y, IsInfinite {z | z ∈ Y ∧ x < z ∧ ∀ i j, i < j → j + 1 = lh σ →
      c ⟪⟪znth σ i, znth σ j⟫, z⟫ = c ⟪⟪znth σ i, znth σ j⟫, x⟫} := by
  have hcd := Model.DefinableFn.of_mem_funs hc
  by_cases hne : ∃ j₀, j₀ + 1 = lh σ
  · obtain ⟨j₀, hj₀⟩ := hne
    have hj (j : 𝔐.N) (h : j + 1 = lh σ) : j = j₀ := add_right_cancel (h.trans hj₀.symm)
    classical
    have hh : (fun p ↦ if π₁ p < j₀ then c ⟪⟪znth σ (π₁ p), znth σ j₀⟫, π₂ p⟫ else 0) ∈ 𝔐.funs :=
      RCA₀.fun_mem (by rm_definability)
    obtain ⟨x, hxY, hxinf⟩ := ACA₀.exists_iterated_color hY hinf hh (k := k + 1) (fun i y hy ↦ by
      change (if π₁ ⟪i, y⟫ < j₀ then c ⟪⟪znth σ (π₁ ⟪i, y⟫), znth σ j₀⟫, π₂ ⟪i, y⟫⟫ else 0) < k + 1
      simp only [pi₁_pair, pi₂_pair]
      split_ifs with h
      · exact (hk _ _ _ (hσ.1 i j₀ h (hj₀ ▸ lt_add_one j₀)) ((hYA y hy).1 j₀
          (hj₀ ▸ lt_add_one j₀))) |>.trans (lt_add_one k)
      · exact lt_of_le_of_lt zero_le (lt_add_one k)) j₀
    refine ⟨x, hxY, fun m ↦ ?_⟩
    obtain ⟨z, ⟨hzY, hxz, hz⟩, hmz⟩ := hxinf m
    refine ⟨z, ⟨hzY, hxz, fun i j hij hj1 ↦ ?_⟩, hmz⟩
    obtain rfl := hj j hj1
    have := hz i hij
    simpa [hij] using this
  · obtain ⟨x, hxY, -⟩ := hinf 0
    refine ⟨x, hxY, fun m ↦ ?_⟩
    obtain ⟨z, hzY, hz⟩ := hinf (max m x)
    exact ⟨z, ⟨hzY, (le_max_right m x).trans_lt hz, fun i j _ hj ↦ absurd ⟨j, hj⟩ hne⟩,
      (le_max_left m x).trans_lt hz⟩

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- In `ACA₀`, a coloring `c` of triples below `k` has an increasing function `f` of the model with
`c ⟪⟪f i, f j⟫, f m⟫ = c ⟪⟪f i, f j⟫, f (j + 1)⟫` for `i < j < m`. It is the path of
[`ACA₀.exists_preHomPath`](##ReverseMath.ACA₀.exists_preHomPath) for pre-homogeneous sequences
(`IsPreHom3`), admissible entries (`TriAdmits`) and agreement with the last entry. -/
private lemma exists_preHom3_function {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) {k : 𝔐.N}
    (hck : ∀ i j l, i < j → j < l → c ⟪⟪i, j⟫, l⟫ < k) :
    ∃ f ∈ 𝔐.funs, StrictMono f ∧ ∀ i j m, i < j → j < m →
      c ⟪⟪f i, f j⟫, f m⟫ = c ⟪⟪f i, f j⟫, f (j + 1)⟫ := by
  have hcd := Model.DefinableFn.of_mem_funs hc
  have hph0 : IsPreHom3 c (∅ : 𝔐.N) :=
    ⟨fun i j _ hj ↦ absurd (lh_empty (V := 𝔐.N) ▸ hj) (not_neg _),
      fun i j m _ _ hm ↦ absurd (lh_empty (V := 𝔐.N) ▸ hm) (not_neg _)⟩
  obtain ⟨f, hf, hinc, hpath⟩ := ACA₀.exists_preHomPath (Ok := IsPreHom3 c) (A := TriAdmits c)
    (Agree := fun σ x z ↦ ∀ i j, i < j → j + 1 = lh σ →
      c ⟪⟪znth σ i, znth σ j⟫, z⟫ = c ⟪⟪znth σ i, znth σ j⟫, x⟫)
    (by unfold IsPreHom3; rm_definability) (by unfold TriAdmits; rm_definability) hph0
    (fun σ hσ ↦ hσ.1) (fun σ y hσ ↦ isPreHom3_seqCons_iff hσ)
    (fun m ↦ ⟨m + 1, ⟨fun i hi ↦ absurd (lh_empty (V := 𝔐.N) ▸ hi) (not_neg _),
      fun i j _ hj ↦ absurd (lh_empty (V := 𝔐.N) ▸ hj) (not_neg _)⟩, lt_add_one m⟩)
    (fun σ hσ hok Y hY hinf hYA ↦ exists_triAgree hc hck hok hY hinf hYA)
    (fun σ x z hσ _ _ hz hxz hag ↦ triAdmits_seqCons hσ hz hxz hag)
  refine ⟨f, hf, hinc, fun i j m hij hjm ↦ ?_⟩
  obtain ⟨s, ⟨-, h₂⟩, hl, hz⟩ := hpath (m + 1)
  have := h₂ i j m hij hjm (hl ▸ lt_add_one m)
  rwa [hz i ((hij.trans hjm).trans (lt_add_one m)), hz j (hjm.trans (lt_add_one m)),
    hz m (lt_add_one m), hz (j + 1) (lt_of_le_of_lt (succ_le_iff_lt.2 hjm) (lt_add_one m))]
    at this

/-- In `ACA₀`, such a function `f` gives a homogeneous set for `c`: `RT²` for the coloring
`⟪i, j⟫ ↦ c ⟪⟪f i, f j⟫, f (j + 1)⟫` of pairs gives an infinite set `G` of indices, and
`{f i | i ∈ G}` is homogeneous. -/
private lemma exists_homogeneous3_of_preHom {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) {k : 𝔐.N}
    (hck : ∀ i j l, i < j → j < l → c ⟪⟪i, j⟫, l⟫ < k) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hinc : StrictMono f) (hcol : ∀ i j m, i < j → j < m →
      c ⟪⟪f i, f j⟫, f m⟫ = c ⟪⟪f i, f j⟫, f (j + 1)⟫) :
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ Model.HomogeneousFor3 c H := by
  have hcd := Model.DefinableFn.of_mem_funs hc
  have hfd := Model.DefinableFn.of_mem_funs hf
  have hd : (fun p ↦ c ⟪⟪f (π₁ p), f (π₂ p)⟫, f (π₂ p + 1)⟫) ∈ 𝔐.funs :=
    RCA₀.fun_mem (by rm_definability)
  obtain ⟨G, hG, hGinf, a, ha⟩ := ACA₀.rt2 k _ hd fun i j hij ↦ by
    simpa using hck _ _ _ (hinc hij) (hinc (lt_add_one j))
  obtain ⟨H, hH, hHinf, hmem⟩ := RCA₀.exists_image_set hf hinc hG hGinf
  refine ⟨H, hH, hHinf, a, fun u hu v hv w hw huv hvw ↦ ?_⟩
  obtain ⟨i, hi, rfl⟩ := (hmem u).1 hu
  obtain ⟨j, hj, rfl⟩ := (hmem v).1 hv
  obtain ⟨m, hm, rfl⟩ := (hmem w).1 hw
  have hij := hinc.lt_iff_lt.1 huv
  have hjm := hinc.lt_iff_lt.1 hvw
  rw [hcol i j m hij hjm]
  simpa using ha i hi j hj hij

/-- **`ACA₀` proves Ramsey's theorem for triples**, for every number `k` of the model
([Simpson2009], Lemma III.7.4). The proof is that of [Hirschfeldt2014], Exercise 6.8. As for pairs,
a pre-homogeneous sequence `x₀ < x₁ < ⋯` is the leftmost path through the good sequences, with
`c ⟪⟪xᵢ, xⱼ⟫, xₘ⟫` depending only on `i < j` for `j < m`. Then `RT²` for
`⟪i, j⟫ ↦ c ⟪⟪xᵢ, xⱼ⟫, xⱼ₊₁⟫` gives an infinite set `G` of indices, and `{xᵢ | i ∈ G}` is
homogeneous. -/
theorem rt3 (k : 𝔐.N) : RT3 𝔐 k := by
  intro c hc hck
  obtain ⟨f, hf, hinc, hcol⟩ := exists_preHom3_function hc hck
  exact exists_homogeneous3_of_preHom hc hck hf hinc hcol

end ACA₀

namespace RCA₀

/-- **`RT³₂ ↔ ACA` over `RCA₀`** ([Simpson2009], Theorem III.7.6, for two colors). -/
theorem rt3_iff_aca {𝔐 : Model.{u}} [RCA₀ 𝔐] : RT3 𝔐 2 ↔ ACA 𝔐 :=
  ⟨aca_of_rt3, fun h ↦ haveI : ACA₀ 𝔐 := ⟨h⟩; ACA₀.rt3 2⟩

end RCA₀

/-! ## Semantic consequence

The same results as statements `T ⊨ₛ P`, with the model in the form `∃ _ : RCA₀ 𝔐, P 𝔐` as in
[`Principles.Ramsey`](##ReverseMath.Principles.Ramsey), and standard numbers `k : ℕ` cast into
`𝔐.N`. -/

/-- Over `RCA₀`, `RT³₂` implies `ACA₀`. -/
theorem rt3_entails_aca₀ : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT3 𝔐 2) ⊨ₛ ACA₀ :=
  fun _ ⟨_, hk⟩ ↦ ⟨RCA₀.aca_of_rt3 hk⟩

/-- `ACA₀` proves `RT³_k` for every standard `k`. -/
theorem aca₀_entails_rt3 (k : ℕ) : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT3 𝔐 k :=
  fun _ _ ↦ ⟨inferInstance, ACA₀.rt3 _⟩

/-- `ACA₀` proves `RT³_k` for every `k` of the model, that is `RT³_{<∞}`. -/
theorem aca₀_entails_rt3_all : ACA₀ ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ∀ k, RT3 𝔐 k :=
  fun _ _ ↦ ⟨inferInstance, fun k ↦ ACA₀.rt3 k⟩

end ReverseMath
