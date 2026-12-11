module

public import ReverseMath.Principles.ADS
public import ReverseMath.Principles.Ramsey

/-!
# Ramsey's theorem for pairs implies the ordering principles

Over [`RCA₀`](##ReverseMath.RCA₀), `RT²₂` implies `CAC` and hence `ADS` ([HirschfeldtShore2007];
[Hirschfeldt2014], §9.1).

## Main results

* `RT2.cac`: over `RCA₀`, `RT²₂` implies `CAC`.
* `RT2.ads`: over `RCA₀`, `RT²₂` implies `ADS`.
* `RCA₀.exists_chain_or_antichain`: for the coloring of pairs by whether two elements of a partial
  ordering are comparable, an infinite homogeneous set gives an infinite chain or antichain.
* `rt2_entails_cac`, `rt2_entails_ads`: the same results as `⊨ₛ` statements.

## Implementation notes

Let `X` be an infinite partial ordering and `f` an increasing enumeration of its field
([`RCA₀.exists_increasing_enum`](##ReverseMath.RCA₀.exists_increasing_enum)). Color the pair
`⟪i, j⟫` by `1` if `f i` and `f j` are comparable in `X` and by `0` otherwise. An infinite
homogeneous set `G` of indices gives the chain or antichain `{f i | i ∈ G}`.

## See also

* [`Principles.ADS`](##ReverseMath.Principles.ADS): `CAC`, `ADS` and `CAC.ads`.
* [`Principles.Ramsey`](##ReverseMath.Principles.Ramsey): `RT2`.
* [`Principles.StableOrdering`](##ReverseMath.Principles.StableOrdering): the same coloring for
  stable orderings.

## References

* [Hirschfeldt2014]
* [HirschfeldtShore2007]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-! ## The coloring of an ordering -/

open Classical in
/-- The coloring of the pair `⟪i, j⟫` by `1` if `f i` and `f j` are comparable in `X`, else `0`. -/
noncomputable def compColor (X : Set 𝔐.N) (f : 𝔐.N → 𝔐.N) (p : 𝔐.N) : 𝔐.N :=
  if ⟪f (π₁ p), f (π₂ p)⟫ ∈ X ∨ ⟪f (π₂ p), f (π₁ p)⟫ ∈ X then 1 else 0

/-- The pair `⟪i, j⟫` has the color `1` iff `f i` and `f j` are comparable in `X`. -/
lemma compColor_pair (X : Set 𝔐.N) (f : 𝔐.N → 𝔐.N) (i j : 𝔐.N) :
    compColor X f ⟪i, j⟫ = 1 ↔ ⟪f i, f j⟫ ∈ X ∨ ⟪f j, f i⟫ ∈ X := by
  by_cases h : ⟪f i, f j⟫ ∈ X ∨ ⟪f j, f i⟫ ∈ X <;> simp [compColor, h]

/-- The coloring `compColor X f` has two colors. -/
lemma compColor_lt_two (X : Set 𝔐.N) (f : 𝔐.N → 𝔐.N) (p : 𝔐.N) :
    compColor X f p < 2 := by
  unfold compColor
  split_ifs
  · exact one_lt_two
  · exact Arithmetic.two_pos

/-- The coloring `compColor X f` is a function of the model if `X` and `f` are in the model. -/
lemma RCA₀.compColor_mem_funs [RCA₀ 𝔐] {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) {f : 𝔐.N → 𝔐.N}
    (hf : f ∈ 𝔐.funs) : compColor X f ∈ 𝔐.funs := by
  classical
  have hfd := Model.DefinableFn.of_mem_funs hf
  exact RCA₀.fun_mem (by unfold compColor; rm_definability)

/-- If the pairs `i < j` of `G` all have color `a` for `compColor X f`, the image
`H = {f i | i ∈ G}` is a chain (if `a = 1`) or an antichain (if `a ≠ 1`) of `X`, provided `f`
takes values in the field of `X`. -/
private lemma chain_or_antichain {X : Set 𝔐.N} {f : 𝔐.N → 𝔐.N} (hfF : ∀ n, f n ∈ Model.field X)
    {G H : Set 𝔐.N} (hH : ∀ n, n ∈ H ↔ ∃ i ∈ G, f i = n) {a : 𝔐.N}
    (ha : ∀ i ∈ G, ∀ j ∈ G, i < j → compColor X f ⟪i, j⟫ = a) :
    (∀ i ∈ H, ∀ j ∈ H, ⟪i, j⟫ ∈ X ∨ ⟪j, i⟫ ∈ X) ∨
      (∀ i ∈ H, ∀ j ∈ H, i ≠ j → ⟪i, j⟫ ∉ X) := by
  by_cases ha1 : a = 1
  · refine .inl fun _ hu _ hv ↦ ?_
    obtain ⟨i, hi, rfl⟩ := (hH _).1 hu
    obtain ⟨j, hj, rfl⟩ := (hH _).1 hv
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact (compColor_pair X f i j).1 (ha1 ▸ ha i hi j hj hij)
    · exact .inl (hfF i)
    · exact ((compColor_pair X f j i).1 (ha1 ▸ ha j hj i hi hij)).symm
  · refine .inr fun _ hu _ hv hne hmem ↦ ?_
    obtain ⟨i, hi, rfl⟩ := (hH _).1 hu
    obtain ⟨j, hj, rfl⟩ := (hH _).1 hv
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact ha1 ((ha i hi j hj hij).symm.trans ((compColor_pair X f i j).2 (.inl hmem)))
    · exact hne rfl
    · exact ha1 ((ha j hj i hi hij).symm.trans ((compColor_pair X f j i).2 (.inr hmem)))

/-- Let `f` be an increasing enumeration of elements of the ordering `X`, and color the pair
`⟪i, j⟫` by whether `f i` and `f j` are comparable (`compColor X f`). For an infinite homogeneous
set `G`, the set `{f i | i ∈ G}` is an infinite chain or antichain. -/
theorem RCA₀.exists_chain_or_antichain [RCA₀ 𝔐] {X G : Set 𝔐.N} {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (hmono : StrictMono f) (hfF : ∀ n, f n ∈ Model.field X) (hG : G ∈ 𝔐.sets) (hGinf : IsInfinite G)
    (h : Model.HomogeneousFor (compColor X f) G) :
    ∃ H ∈ 𝔐.sets, IsInfinite H ∧ H ⊆ Model.field X ∧
      ((∀ i ∈ H, ∀ j ∈ H, ⟪i, j⟫ ∈ X ∨ ⟪j, i⟫ ∈ X) ∨ ∀ i ∈ H, ∀ j ∈ H, i ≠ j → ⟪i, j⟫ ∉ X) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨H, hH, hHinf, hmem⟩ := RCA₀.exists_image_set hf hmono hG hGinf
  refine ⟨H, hH, hHinf, fun n hn ↦ ?_, chain_or_antichain hfF hmem ha⟩
  obtain ⟨i, -, rfl⟩ := (hmem n).1 hn
  exact hfF i

/-! ## `RT²₂` implies `CAC` and `ADS` -/

/-- **`RT²₂` implies `CAC` over `RCA₀`** ([Hirschfeldt2014], §9.1, after Definition 9.2). Enumerate
the field of an infinite partial ordering `X` increasingly by `f`. A homogeneous set `G` for the
coloring "`f i` and `f j` are comparable" gives the chain or antichain `{f i | i ∈ G}`. -/
theorem RT2.cac [RCA₀ 𝔐] (h : RT2 𝔐 2) : CAC 𝔐 := by
  intro X hX _ hinf
  obtain ⟨f, hf, hmono, hfF⟩ := RCA₀.exists_increasing_enum
    (RCA₀.setOf_mem (P := fun i ↦ ⟪i, i⟫ ∈ X)) hinf
  obtain ⟨G, hG, hGinf, hhom⟩ := h _ (RCA₀.compColor_mem_funs hX hf) fun i j _ ↦
    compColor_lt_two X f _
  exact RCA₀.exists_chain_or_antichain hf hmono hfF hG hGinf hhom

/-- **`RT²₂` implies `ADS` over `RCA₀`** ([HirschfeldtShore2007]; [Hirschfeldt2014], §9.1): `RT²₂`
implies `CAC` ([`RT2.cac`](##ReverseMath.RT2.cac)), which implies `ADS`
([`CAC.ads`](##ReverseMath.CAC.ads)). -/
theorem RT2.ads [RCA₀ 𝔐] (h : RT2 𝔐 2) : ADS 𝔐 := h.cac.ads

/-! ## Semantic consequence

The same results as statements `T ⊨ₛ P`, with the model in the form `∃ _ : RCA₀ 𝔐, P 𝔐` as in
[`Principles.Ramsey`](##ReverseMath.Principles.Ramsey). -/

/-- Over `RCA₀`, `RT²₂` implies `CAC`. -/
theorem rt2_entails_cac :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 2) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, CAC 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.cac⟩

/-- Over `RCA₀`, `RT²₂` implies `ADS`. -/
theorem rt2_entails_ads :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, RT2 𝔐 2) ⊨ₛ fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, ADS 𝔐 :=
  fun _ ⟨h, hc⟩ ↦ ⟨h, hc.ads⟩

end ReverseMath
