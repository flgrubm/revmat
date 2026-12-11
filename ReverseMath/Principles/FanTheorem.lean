module

public import ReverseMath.Principles.BoundedKL

/-!
# The fan theorem from weak König's lemma

The fan theorem is the combinatorial core of compactness arguments: it turns "every point is in some
open set of the cover" into "some finite part of the cover is enough". Here it is proved from weak
König's lemma ([`WKL`](##ReverseMath.WKL)) and used for the Heine–Borel theorem in compact metric
spaces ([`Principles.MetricHeineBorel`](##ReverseMath.Principles.MetricHeineBorel)).

Let some finite sequences of numbers be *marked*; they form a set of the model. Let `ν` be a
function of the model, and suppose that every function `f` of the model with `f i ≤ ν i` for all `i`
has a marked initial segment. The length of this segment depends on `f`. The fan theorem says that
it has a common bound: there is a number `l` such that every sequence of length `l` with entries
bounded by `ν` has a marked initial segment.

This file proves a uniform version: for a sequence of sets of marked sequences, the numbers
`l₀, l₁, …` are given by a function of the model. In intuitionistic mathematics, where the theorem
comes from, the tree of the sequences bounded by `ν` is called a fan, and a set of marked sequences
as above is called a bar.

## Main results

* `RCA₀.exists_uniform_bar_of_wkl`: over [`RCA₀`](##ReverseMath.RCA₀), `WKL` proves the uniform fan
  theorem.

## Implementation notes

* The sequences bounded by `ν` without a marked initial segment form a tree. A path through it would
  be a function without a marked initial segment, so there is no path. Bounded König's lemma
  ([`Principles.BoundedKL`](##ReverseMath.Principles.BoundedKL)), which `WKL` proves, says that such
  a tree is finite. So it has no node of some length `l`.
* For the uniform version, a function of the model must find such an `l` for the `n`-th tree. This
  works because "the `n`-th tree has no node of length `l`" is decidable: there are only finitely
  many sequences of length `l` bounded by `ν`, and a function of the model bounds their codes.

## References

* [Simpson2009], §IV.1
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- The `n`-th tree: the sequences `τ` bounded by `ν` without a marked initial segment, that is, no
initial segment `σ` of `τ` has `⟪n, σ⟫ ∈ S`. -/
private def unmarkedTree (S : Set 𝔐.N) (ν : 𝔐.N → 𝔐.N) (n : 𝔐.N) : Set 𝔐.N :=
  {τ | Seq τ ∧ (∀ i < lh τ, znth τ i ≤ ν i) ∧ ∀ σ ≤ τ, Seq σ → σ ⊆ τ → ⟪n, σ⟫ ∉ S}

private lemma isTree_unmarkedTree (S : Set 𝔐.N) (ν : 𝔐.N → 𝔐.N) (n : 𝔐.N) :
    IsTree (unmarkedTree S ν n) := by
  refine ⟨fun τ h ↦ h.1, fun τ ⟨hτ, hb, hS⟩ τ' hτ' hsub ↦ ?_⟩
  obtain ⟨hl, hz⟩ := (hτ'.subset_iff hτ).1 hsub
  refine ⟨hτ', fun i hi ↦ ?_, fun σ _ hσ hσs ↦ ?_⟩
  · rw [hz i hi]
    exact hb i (hi.trans_le hl)
  · exact hS σ (le_of_subset (subset_trans hσs hsub)) hσ (subset_trans hσs hsub)

/-- In `RCA₀`, a function of the model has a function of the model bounding its values on
`[0, l)`. -/
private lemma exists_bound_fun {ν : 𝔐.N → 𝔐.N} (hν : ν ∈ 𝔐.funs) :
    ∃ b ∈ 𝔐.funs, ∀ l, ∀ i < l, ν i < b l :=
  exists_fun_of_sigma01 (R := fun l b ↦ ∀ i < l, ν i < b) (exists_forall_lt_apply hν)

/-- **The uniform fan theorem**: let `ν` be a function and `S` a set of the model, and suppose that
for all `n`, every function `f` of the model with `f i ≤ ν i` for all `i` has an initial segment `σ`
with `⟪n, σ⟫ ∈ S` (`σ` is marked for `n`). By `WKL` there is a function `l` of the model such that
for all `n`, every sequence `τ` of length `l n` with `τ i ≤ ν i` for all `i < l n` has such an
initial segment.

Proof: for each `n`, the sequences bounded by `ν` without a marked initial segment form a tree
without a path. By bounded König's lemma the tree is finite, so it has no node of some length `l`. A
search finds such an `l` for every `n`. -/
theorem exists_uniform_bar_of_wkl (hW : WKL 𝔐) {ν : 𝔐.N → 𝔐.N} (hν : ν ∈ 𝔐.funs) {S : Set 𝔐.N}
    (hS : S ∈ 𝔐.sets) (h : ∀ n, ∀ f ∈ 𝔐.funs, (∀ i, f i ≤ ν i) →
      ∃ σ : 𝔐.N, Seq σ ∧ (∀ i < lh σ, znth σ i = f i) ∧ ⟪n, σ⟫ ∈ S) :
    ∃ l ∈ 𝔐.funs, ∀ n τ : 𝔐.N, Seq τ → lh τ = l n → (∀ i < lh τ, znth τ i ≤ ν i) →
      ∃ σ : 𝔐.N, Seq σ ∧ σ ⊆ τ ∧ ⟪n, σ⟫ ∈ S := by
  obtain ⟨b, hb, hbν⟩ := exists_bound_fun hν
  -- the trees are finite, because a path would be a function without a marked initial segment
  have hfin (n : 𝔐.N) : ∃ l, ∀ τ < Exp.exp ⟪l, b l⟫, lh τ = l → τ ∉ unmarkedTree S ν n := by
    by_contra! hinf
    have hT := isTree_unmarkedTree S ν n
    have hTs : unmarkedTree S ν n ∈ 𝔐.sets := by unfold unmarkedTree; exact setOf_mem
    obtain ⟨f, hf, hp⟩ := boundedKL_of_wkl hW _ hTs hT ν hν (fun σ hσ ↦ hσ.2.1) fun m ↦ by
      obtain ⟨τ, -, hl, hτ⟩ := hinf (2 * m + 1)
      refine ⟨τ, hτ, not_le.1 fun hle ↦ ?_⟩
      have h1 := lh_bound τ
      have h2 : 2 * τ ≤ 2 * m := by gcongr
      rw [hl] at h1
      exact absurd (h1.trans h2) (by simp)
    have hfν (i : 𝔐.N) : f i ≤ ν i := by
      obtain ⟨τ, hτ, hl, hz⟩ := hp (i + 1)
      rw [← hz i (lt_add_one i)]
      exact hτ.2.1 i (hl ▸ lt_add_one i)
    obtain ⟨σ, hσ, hσf, hσS⟩ := h n f hf hfν
    obtain ⟨τ, hτ, hl, hz⟩ := hp (lh σ)
    have hsub : σ ⊆ τ := (hσ.subset_iff hτ.1).2
      ⟨hl.ge, fun i hi ↦ (hσf i hi).trans (hz i hi).symm⟩
    exact hτ.2.2 σ (le_of_subset hsub) hσ hsub hσS
  obtain ⟨l, hl, hlT⟩ := exists_fun_of_sigma01
    (R := fun n l ↦ ∀ τ < Exp.exp ⟪l, b l⟫, lh τ = l → τ ∉ unmarkedTree S ν n) hfin
    (by unfold unmarkedTree; rm_definability)
  refine ⟨l, hl, fun n τ hτ hlτ hτν ↦ ?_⟩
  by_contra! hno
  refine hlT n τ ?_ hlτ ⟨hτ, hτν, fun σ _ hσ hσs ↦ hno σ hσ hσs⟩
  exact lt_exp_pair_of_seq hτ hlτ.le fun i hi ↦ (hτν i hi).trans_lt (hbν _ i (hlτ ▸ hi))

end RCA₀

end ReverseMath
