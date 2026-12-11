module

public import ReverseMath.Principles.BetterQuasiOrder
public import ReverseMath.Principles.OmegaPowerReversal

/-!
# Higman's lemma implies arithmetical comprehension

A quasi-ordering `Q` (a reflexive and transitive relation) is a *well quasi-ordering* if every
infinite sequence `x₀, x₁, …` in `Q` has `xᵢ ≤ xⱼ` for some `i < j`. *Higman's lemma* says: if `Q`
is a well quasi-ordering, then so is the ordering `Q^{<ω}` of the finite sequences in `Q`, where
`σ ≤ τ` if the entries of `σ` can be mapped to different entries of `τ` in the same order, such
that every entry is `≤` its image. For example, `⟨1, 3⟩ ≤ ⟨0, 2, 1, 3⟩` for `Q = ℕ`, because `1 ≤ 2`
and `3 ≤ 3`.

Over [`RCA₀`](##ReverseMath.RCA₀), Higman's lemma implies arithmetical comprehension (one half of
[Simpson2009], Theorem X.3.22).

## Main definitions

* `Model.WQO Q`: `Q` is a well quasi-ordering.
* `HigmanLemma`: Higman's lemma, for the quasi-orderings of the model.

## Main results

* `RCA₀.wqo_of_bqo`, `RCA₀.wqo_of_wo`: every better quasi-ordering and every well-ordering is a well
  quasi-ordering.
* `RCA₀.omegaPowWO_of_higmanLemma`: Higman's lemma implies that `ω^X` is a well-ordering for every
  well-ordering `X`.
* `RCA₀.aca_of_higmanLemma`: Higman's lemma implies `ACA`.

## Implementation notes

**The proof.** Arithmetical comprehension follows from the statement that `ω^X` is a well-ordering
for every well-ordering `X` ([`RCA₀.aca_of_omegaPowWO`](##ReverseMath.RCA₀.aca_of_omegaPowWO)). The
elements of `ω^X` are the finite non-increasing sequences `x₀ ≥ x₁ ≥ ⋯` in `X`, ordered
lexicographically.

Suppose that `σ₀ > σ₁ > ⋯` is an infinite descending sequence in `ω^X`. Since `X` is a
well-ordering, it is a well quasi-ordering. So by Higman's lemma, `σᵢ ≤ σⱼ` in `X^{<ω}` for some
`i < j`. This implies `σᵢ ≤ σⱼ` in `ω^X`, which contradicts `σᵢ > σⱼ`. To see this, compare the two
sequences place by place. The entry of `σᵢ` at the place `k` is `≤` the entry of `σⱼ` at some place
`k' ≥ k`, because the mapping keeps the order of the entries. Since `σⱼ` does not increase, its
entry at `k'` is `≤` its entry at `k`. So `σⱼ` is at least as long as `σᵢ`, and each entry of `σᵢ`
is `≤` the entry of `σⱼ` at the same place. Hence `σⱼ` is not lexicographically below `σᵢ`.

**The converse.** `ACA₀` proves Higman's lemma ([Simpson2009], Theorem X.3.22). This direction is
not formalized.

## See also

* [`Principles.BetterQuasiOrder`](##ReverseMath.Principles.BetterQuasiOrder): the definitions of
  `Q^{<ω}` and of better quasi-orderings, a strengthening of well quasi-orderings, and the
  generalized Higman lemma for them, which `ACA₀` does not prove.
* [`Principles.OmegaPowerReversal`](##ReverseMath.Principles.OmegaPowerReversal): arithmetical
  comprehension from the well-orderings `ω^X`.

## References

* [Simpson2009], §X.3
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {Q : Set 𝔐.N}

/-- `Q` is a **well quasi-ordering** ([Simpson2009], Definition X.3.17, in the form of Remark
X.3.18 (2)): a quasi-ordering such that every infinite sequence `f 0, f 1, …` in `Q` has
`f i ≤ f j` for some `i < j`. -/
structure WQO (Q : Set 𝔐.N) : Prop where
  /-- `Q` is a quasi-ordering. -/
  qo : QO Q
  /-- Every infinite sequence in `Q` has an element that is `≤` a later one. -/
  good {f : 𝔐.N → 𝔐.N} : f ∈ 𝔐.funs → (∀ n, f n ∈ field Q) → ∃ i j, i < j ∧ ⟪f i, f j⟫ ∈ Q

end Model

open Model

/-- **Higman's lemma**: if `Q` is a well quasi-ordering, then so is the ordering
[`Q^{<ω}`](##ReverseMath.Model.higman) of the finite sequences of elements of `Q`. -/
def HigmanLemma (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ Q ∈ 𝔐.sets, WQO Q → WQO (higman Q)

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {Q X : Set 𝔐.N} {σ τ : 𝔐.N}

/-- Every [better quasi-ordering](##ReverseMath.Model.BQO) `Q` is a well quasi-ordering.

Proof: the sequences `⟨i⟩` of length `1` form a barrier, and an infinite sequence `f 0, f 1, …` in
`Q` gives the map `⟨i⟩ ↦ f i` from this barrier to `Q`. Since `Q` is a better quasi-ordering,
`f i ≤ f j` for some `⟨i⟩ ◁ ⟨j⟩`, and `⟨i⟩ ◁ ⟨j⟩` implies `i < j`. -/
theorem wqo_of_bqo (h : BQO Q) : WQO Q where
  qo := h.qo
  good {f} hf hfQ := by
    obtain ⟨s, hs, t, ht, ⟨u, hu, hsu, htu, hti⟩, hst⟩ :=
      h.good (f := fun s ↦ f (znth s 0)) (isIncTuple_mem 1) (isBarrier_isIncTuple one_pos)
        fun_mem fun s _ ↦ hfQ _
    have hs1 : lh s = 1 := hs.2.1
    have ht1 : lh t = 1 := ht.2.1
    refine ⟨znth s 0, znth t 0, ?_, hst⟩
    rw [hsu.2 0 (by simp [hs1]), hti 0 (by simp [ht1])]
    rw [ht1] at htu
    exact hu.2.2.2 _ ((add_lt_add_left one_pos 1).trans_le htu) _ (by simp)

/-- Every well-ordering is a well quasi-ordering, because it is a better quasi-ordering. -/
theorem wqo_of_wo (h : WO X) : WQO X := wqo_of_bqo (bqo_of_wo h)

/-- For non-increasing sequences `σ` and `τ` in a linear ordering `X`, `σ ≤ τ` in `X^{<ω}` implies
`σ ≤ τ` in `ω^X`.

Proof: let `h` be a strictly increasing map from the places of `σ` to those of `τ` with
`σ i ≤ τ (h i)` for every `i`. Then `i ≤ h i`, so `τ` is at least as long as `σ`. Since `τ` does not
increase, `σ i ≤ τ (h i) ≤ τ i`. Hence `τ` is not lexicographically below `σ`. -/
private lemma mem_omegaPow_of_mem_higman (hX : LO X) (hσ : IsCantorSeq X σ) (hτ : IsCantorSeq X τ)
    (h : ⟪σ, τ⟫ ∈ higman X) : ⟪σ, τ⟫ ∈ omegaPow X := by
  obtain ⟨-, -, e, ⟨-, -, heτ, hinc⟩, hle⟩ := pair_mem_higman.1 h
  have hge (i : 𝔐.N) : i < lh σ → i ≤ znth e i := by
    refine induction (P := fun i ↦ i < lh σ → i ≤ znth e i) (by simp) (fun i ih hi ↦ ?_) i
    exact succ_le_iff_lt.2 ((ih ((lt_add_one i).trans hi)).trans_lt (hinc _ hi _ (lt_add_one i)))
  have hlh : lh σ ≤ lh τ := by
    by_contra! hlt
    exact (hge _ hlt).not_gt (heτ _ hlt)
  have hpt (i : 𝔐.N) (hi : i < lh σ) : ⟪znth σ i, znth τ i⟫ ∈ X := by
    rcases (hge i hi).eq_or_lt with he | hlt
    · have := hle i hi
      rwa [← he] at this
    · exact hX.trans (hle i hi) (hτ.antitone _ (heτ i hi) _ hlt)
  by_contra hn
  have hlt : OrdLT (omegaPow X) τ σ :=
    ⟨(hX.omegaPow.total (mem_field_omegaPow.2 hσ) (mem_field_omegaPow.2 hτ)).resolve_left hn,
      fun he ↦ hn (he ▸ mem_field_omegaPow.2 hτ)⟩
  rcases (ordLT_omegaPow.1 hlt).2.2 with ⟨hl, -⟩ | ⟨i, -, hi, -, hr⟩
  · exact hlh.not_gt hl
  · exact hr.2 (hX.antisymm hr.1 (hpt i hi))

/-- Higman's lemma implies that `ω^X` is a well-ordering for every well-ordering `X`.

Proof: let `f 0 > f 1 > ⋯` be a descending sequence in `ω^X`. By Higman's lemma, `f i ≤ f j` in
`X^{<ω}` for some `i < j`. So `f i ≤ f j` in `ω^X`, which contradicts `f i > f j`. -/
theorem omegaPowWO_of_higmanLemma (h : HigmanLemma 𝔐) : OmegaPowWO 𝔐 := by
  refine fun X hX hwo ↦ ⟨hwo.lo.omegaPow, fun ⟨f, hf, hdesc⟩ ↦ ?_⟩
  have hc (n : 𝔐.N) : IsCantorSeq X (f n) := (ordLT_omegaPow.1 (hdesc n)).2.1
  obtain ⟨i, j, hij, hle⟩ := (h X hX (wqo_of_wo hwo)).good hf fun n ↦
    mem_field_higman.2 ⟨(hc n).seq, (hc n).mem_field⟩
  have hlt : OrdLT (omegaPow X) (f j) (f i) :=
    ordLT_of_lt_of_descending (omegaPow_mem hX) hwo.lo.omegaPow hf hdesc hij
  exact hlt.2 (hwo.lo.omegaPow.antisymm hlt.1 (mem_omegaPow_of_mem_higman hwo.lo (hc i) (hc j) hle))

/-- **Higman's lemma implies arithmetical comprehension** over `RCA₀` (one half of [Simpson2009],
Theorem X.3.22): it implies that `ω^X` is a well-ordering for every well-ordering `X`, and this
implies arithmetical comprehension. -/
theorem aca_of_higmanLemma (h : HigmanLemma 𝔐) : ACA 𝔐 :=
  aca_of_omegaPowWO (omegaPowWO_of_higmanLemma h)

end RCA₀

/-- `RCA₀` with Higman's lemma proves `ACA₀` (one half of [Simpson2009], Theorem X.3.22). -/
theorem higmanLemma_entails_aca₀ : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, HigmanLemma 𝔐) ⊨ₛ ACA₀ :=
  fun 𝔐 ⟨hR, h⟩ ↦ (aca₀_iff 𝔐).2 ⟨hR, RCA₀.aca_of_higmanLemma h⟩

end ReverseMath
