module

public import ReverseMath.OmegaModel.ScottIdeal
public import ReverseMath.OmegaModel.Separation
public import ReverseMath.OmegaModel.Arith

/-!
# Intersections of ω-models: `REC`, `ARITH`, and no minimum ω-model of `WKL₀`

The sets that belong to every ω-model of a system, and whether that intersection is a model itself
([Simpson2009], Corollaries VIII.1.4, VIII.1.11 and VIII.2.27):

| system | intersection of its ω-models | a model? |
|---|---|---|
| [`RCA₀`](##ReverseMath.RCA₀) | `REC`, the computable sets | yes |
| [`WKL₀`](##ReverseMath.WKL₀) | `REC` | no |
| [`ACA₀`](##ReverseMath.ACA₀) | `ARITH`, the arithmetical sets | yes |

So `RCA₀` and `ACA₀` have a minimum ω-model, and `WKL₀` has none.

## Main results

* `Model.recSets_eq_sInter_rca₀`: the computable sets are the sets in every ω-model of `RCA₀`.
* `Model.recSets_eq_sInter_wkl₀`: the same for `WKL₀`.
* `Model.arithSets_eq_sInter_aca₀`: the arithmetical sets are the sets in every ω-model of `ACA₀`.
* `Model.not_exists_minimum_wkl₀`: no ω-model of `WKL₀` is contained in all the others.

## Implementation notes

The inclusions `REC ⊆ 𝓢` and `ARITH ⊆ 𝓢` for the models `𝓢` of `RCA₀` and `ACA₀` are
`Model.recSets_subset_of_rca₀` and `Model.arithSets_subset_of_aca₀`. For `WKL₀`, a computable set
lies in every ω-model since `WKL₀` proves `RCA₀`. A set `C` that is not computable is omitted by
some ω-model of `WKL₀` (`Model.exists_wkl₀_not_mem`, the cone-avoidance construction). A minimum
ω-model of `WKL₀` would then equal the intersection `REC`, which is not a model of `WKL₀`.

## See also

* [`OmegaModel.Computable`](##ReverseMath.OmegaModel.Computable): `REC`.
* [`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal): the ω-model of `WKL₀` omitting a
  non-computable set.
* [`OmegaModel.Arith`](##ReverseMath.OmegaModel.Arith): `ARITH`.

## References

* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-- **`REC` is the intersection of the ω-models of `RCA₀`** ([Simpson2009], Corollary VIII.1.4): it
is the minimum ω-model of `RCA₀`. -/
theorem recSets_eq_sInter_rca₀ : recSets = ⋂₀ {𝓢 : Set (Set ℕ) | RCA₀ (omega 𝓢)} :=
  Set.Subset.antisymm (Set.subset_sInter fun _ h ↦ @recSets_subset_of_rca₀ _ h)
    (Set.sInter_subset_of_mem (show RCA₀ (omega recSets) from inferInstance))

/-- **`REC` is the intersection of the ω-models of `WKL₀`** ([Simpson2009], Corollary VIII.2.27): a
set is computable iff it belongs to every ω-model of `WKL₀`.

Proof: `WKL₀` proves `RCA₀`, so computable sets lie in every ω-model of `WKL₀`. A set that is not
computable is omitted by an ω-model of `WKL₀` (`exists_wkl₀_not_mem`). -/
theorem recSets_eq_sInter_wkl₀ : recSets = ⋂₀ {𝓢 : Set (Set ℕ) | WKL₀ (omega 𝓢)} := by
  refine Set.Subset.antisymm (Set.subset_sInter fun 𝓢 h ↦ ?_) fun C hC ↦ ?_
  · exact @recSets_subset_of_rca₀ 𝓢 h.toRCA₀
  · by_contra hCr
    obtain ⟨𝓢, h𝓢, hC𝓢⟩ := exists_wkl₀_not_mem (C := C) hCr
    exact hC𝓢 (hC 𝓢 h𝓢)

/-- **`ARITH` is the intersection of the ω-models of `ACA₀`** ([Simpson2009], Corollary VIII.1.11):
it is the minimum ω-model of `ACA₀`. -/
theorem arithSets_eq_sInter_aca₀ : arithSets ℕ = ⋂₀ {𝓢 : Set (Set ℕ) | ACA₀ (omega 𝓢)} :=
  Set.Subset.antisymm (Set.subset_sInter fun _ h ↦ @arithSets_subset_of_aca₀ _ h)
    (Set.sInter_subset_of_mem (show ACA₀ ARITH from inferInstance))

/-- **`WKL₀` has no minimum ω-model**: no ω-model of `WKL₀` is contained in every other. Such a
model would be the intersection `REC`, which fails `WKL₀`. [Simpson2009], Corollary VIII.2.8, proves
more: `WKL₀` has no minimal ω-model, as every ω-model of `WKL₀` properly contains another. -/
theorem not_exists_minimum_wkl₀ :
    ¬∃ 𝓢 : Set (Set ℕ), WKL₀ (omega 𝓢) ∧ ∀ 𝓣 : Set (Set ℕ), WKL₀ (omega 𝓣) → 𝓢 ⊆ 𝓣 := by
  rintro ⟨𝓢, h𝓢, hmin⟩
  have h : 𝓢 = recSets :=
    Set.Subset.antisymm (recSets_eq_sInter_wkl₀ ▸ Set.subset_sInter hmin)
      (@recSets_subset_of_rca₀ 𝓢 h𝓢.toRCA₀)
  subst h
  exact not_wkl₀_rec h𝓢

end Model

end ReverseMath
