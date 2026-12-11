module

public import ReverseMath.OmegaModel.Basic
public import ReverseMath.Principles.WKL
public import ReverseMath.Principles.ATR
public import ReverseMath.Principles.Choice

/-!
# The full ω-model

The full ω-model [`Model.full`](##ReverseMath.Model.full), whose sets are all subsets of `ℕ`, is the
intended model of second-order arithmetic ([Simpson2009], Definition I.2.2). It is a model of every
principle of the library that holds in the real world: `WKL₀`, `ATR₀`, `Σ¹ₖ-AC₀` and `Σ¹ₖ-DC₀` for
every `k`. These are instances, so `Model.full` can be used as a countermodel for any principle that
fails in it.

## Main results

* `instance : WKL₀ full`: every infinite binary tree has a path, the leftmost one (König's lemma
  in the real world).
* `Model.wellFounded_of_wf_full`, `instance : ATR₀ full`: `WF(X)` is well-foundedness in the full
  ω-model, and hierarchies are built by well-founded recursion.
* `Model.sigma1AC_full`, `Model.sigma1DC_full`, with the instances `Sigma1AC₀ k full` and
  `Sigma1DC₀ k full`: choice is done in the metatheory, dependent choice by well-founded
  recursion on `n`.

## See also

* [`OmegaModel.Basic`](##ReverseMath.OmegaModel.Basic): `Model.full` and its model of `Z₂`.
* [`Principles.WKL`](##ReverseMath.Principles.WKL),
  [`Principles.ATR`](##ReverseMath.Principles.ATR),
  [`Principles.Choice`](##ReverseMath.Principles.Choice): the principles.

## References

* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-- The full ω-model satisfies `WKL₀`: in the real world every infinite binary tree has a
path, the leftmost one, built by (real) induction on the length. -/
instance : WKL₀ full where
  wkl T _ hT hinf := by
    refine ⟨leftmostPath T, Set.mem_univ _, isPath_leftmostPath hT fun n ↦ ?_⟩
    induction n with
    | zero => exact ⟨∅, hT.extendible_empty hinf, lh_empty, isLeftmost_empty⟩
    | succ n ih =>
      obtain ⟨s, hs, hsl, hsL⟩ := ih
      obtain ⟨s', hs', hsl', hsL'⟩ := exists_leftmost_succ hT hs hsL
      exact ⟨s', hs', hsl'.trans (congrArg (· + 1) hsl), hsL'⟩

/-- In the full ω-model, `WF(X)` is well-foundedness: every sequence is a function of the
model. -/
lemma wellFounded_of_wf_full {X : Set full.N} (hX : WF X) : WellFounded (OrdLT X) :=
  wellFounded_iff_isEmpty_descending_chain.2 ⟨fun ⟨f, hf⟩ ↦ hX ⟨f, Set.mem_univ _, hf⟩⟩

/-- The full ω-model satisfies `ATR₀`: hierarchies are built by well-founded recursion. -/
instance : ATR₀ full where
  atr Θ _ _ _ hX :=
    let ⟨Y, hY⟩ := exists_isHierarchy_of_wellFounded Θ (wellFounded_of_wf_full hX.wf)
    ⟨Y, Set.mem_univ _, hY⟩

/-- In the full ω-model, every instance of `Σ¹ₖ` choice holds (and indeed every instance of
choice for any `θ`): the sets `Y_n` are chosen in the metatheory. -/
lemma sigma1AC_full (k : ℕ) : Sigma1AC full k := by
  intro Θ _ h
  choose g hg using h
  refine ⟨{p | π₂ p ∈ g (π₁ p)}, Set.mem_univ _, fun n ↦ ?_⟩
  have : column {p | π₂ p ∈ g (π₁ p)} n = g n := by
    ext m; simp [column]
  rw [this]
  exact (hg n).2

/-- In the full ω-model, every instance of `Σ¹ₖ` dependent choice holds: the columns are built by
well-founded recursion on `n`. -/
lemma sigma1DC_full (k : ℕ) : Sigma1DC full k := by
  intro η _ h
  choose g hg using fun n (X : Set full.N) ↦ h n X (Set.mem_univ _)
  have hwf : WellFounded fun a b : full.N ↦ a < b := Nat.lt_wfRel.wf
  let F : full.N → Set full.N := hwf.fix fun n ih ↦
    g n {p | ∃ h : π₁ p < n, π₂ p ∈ ih (π₁ p) h}
  refine ⟨{p | π₂ p ∈ F (π₁ p)}, Set.mem_univ _, fun n ↦ ?_⟩
  have h1 : column {p | π₂ p ∈ F (π₁ p)} n = F n := by
    ext m; simp [column]
  have h2 : colsLT {p | π₂ p ∈ F (π₁ p)} n = {p | ∃ h : π₁ p < n, π₂ p ∈ F (π₁ p)} := by
    ext p; simp [colsLT, colsBelow]
  have h3 : F n = g n {p | ∃ h : π₁ p < n, π₂ p ∈ F (π₁ p)} :=
    hwf.fix_eq _ n
  rw [h1, h2, h3]
  exact (hg _ _).2

/-- The full ω-model is a model of `Σ¹ₖ-AC₀` for every `k`. -/
instance (k : ℕ) : Sigma1AC₀ k full where
  sigma1_ac := sigma1AC_full k

/-- The full ω-model is a model of `Σ¹ₖ-DC₀` for every `k`. -/
instance (k : ℕ) : Sigma1DC₀ k full where
  sigma1_dc := sigma1DC_full k

end Model

end ReverseMath
