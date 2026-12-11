module

public import ReverseMath.Principles.WKL
public import ReverseMath.RCA0.Finite

/-!
# Weak König's lemma for finite approximations

Weak König's lemma ([`WKL`](##ReverseMath.WKL)), that every infinite binary tree has a path, is
often used to find a set `X` with a property that can be checked on finite parts of `X`. Examples
are a prime ideal of a ring and the positive cone of an ordering of a field. The proofs all
translate between sets and trees in the same way: a binary sequence of length `n` is the
characteristic function of a finite set of numbers below `n`, the sequences whose finite set is good
so far form a tree, and a path through this tree is the characteristic function of `X`.

This file does the translation once, so that such proofs need not mention trees. Let some finite
sets be *good approximations below `n`*, and suppose that

* a good approximation below `n` is also one below every smaller `m`, and only its elements below
  `m` matter for this;
* for every `n` there is a good approximation below `n`.

Then some set `X` of the model agrees below every `n` with a good approximation below `n`.

## Main results

* `WKL₀.exists_set_of_approx`: the statement above.

## Implementation notes

* Finite sets are coded by numbers: `i ∈ y` means that the `i`-th binary digit of `y` is `1`
  (Foundation's coding).

## See also

* [`Principles.PrimeIdeal`](##ReverseMath.Principles.PrimeIdeal),
  [`Principles.RealField`](##ReverseMath.Principles.RealField): the uses. They obtain a good
  approximation as a maximal finite set
  ([`RCA₀.exists_maximal`](##ReverseMath.RCA₀.exists_maximal)).
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

variable {𝔐 : Model.{u}}

/-- Some number is above three given ones. So some finite approximation decides for all three of
them whether they belong to the set. -/
lemma exists_gt₃ [RCA₀ 𝔐] (a b c : 𝔐.N) : ∃ n, a < n ∧ b < n ∧ c < n :=
  ⟨a + b + c + 1, lt_succ_iff_le.2 ((le_add_right le_rfl).trans (le_add_right le_rfl)),
    lt_succ_iff_le.2 ((le_add_left le_rfl).trans (le_add_right le_rfl)),
    lt_succ_iff_le.2 (le_add_left le_rfl)⟩

/-- **Weak König's lemma for finite approximations.** Let `Q n y` say that the finite set `y` is a
good approximation below `n`, where `Q` is `Δ⁰₁`. Suppose that

* if `y` is good below `n`, `m ≤ n`, and `z` has the same elements below `m` as `y`, then `z` is
  good below `m` (`mono`);
* for every `n`, some `y` is good below `n` (`hex`).

Then there is a set `X` of the model that agrees below every `n` with some `y` that is good
below `n`. -/
theorem WKL₀.exists_set_of_approx [WKL₀ 𝔐] {Q : 𝔐.N → 𝔐.N → Prop}
    (mono : ∀ m n y z, m ≤ n → (∀ i < m, i ∈ z ↔ i ∈ y) → Q n y → Q m z)
    (hex : ∀ n, ∃ y, Q n y) (hQ : 𝔐.DefinableRel (𝚺⁰ 1) Q := by rm_definability)
    (hQ' : 𝔐.DefinableRel (𝚷⁰ 1) Q := by rm_definability) :
    ∃ X ∈ 𝔐.sets, ∀ n, ∃ y, Q n y ∧ ∀ i < n, i ∈ y ↔ i ∈ X := by
  classical
  let T : Set 𝔐.N := {s | IsBinarySeq s ∧
    ∃ y < Exp.exp (lh s), (∀ i < lh s, i ∈ y ↔ znth s i = 1) ∧ Q (lh s) y}
  -- the code of a finite set restricted to the numbers below `n`
  have hrestr (n y : 𝔐.N) : ∃ z < Exp.exp n, ∀ i < n, i ∈ z ↔ i ∈ y := by
    obtain ⟨z, hz⟩ := RCA₀.exists_code_of_sigma01 (φ := fun i ↦ i ∈ y) n
    exact ⟨z, lt_exp_iff.2 fun i hi ↦ ((hz i).1 hi).1, fun i hi ↦
      (hz i).trans (and_iff_right hi)⟩
  have hT : T ∈ 𝔐.sets := by
    unfold T IsBinarySeq
    exact RCA₀.setOf_mem
  have hBT : IsBinaryTree T := by
    refine ⟨⟨fun s hs ↦ hs.1.1, fun s ⟨hs, y, hy, hys, hQy⟩ t ht hts ↦ ?_⟩, fun s hs ↦ hs.1⟩
    obtain ⟨hl, hz⟩ := (ht.subset_iff hs.1).1 hts
    obtain ⟨z, hz', hzy⟩ := hrestr (lh t) y
    refine ⟨⟨ht, fun i hi ↦ hz i hi ▸ hs.2 i (hi.trans_le hl)⟩, z, hz', fun i hi ↦ ?_,
      mono _ _ y z hl hzy hQy⟩
    rw [hzy i hi, hys i (hi.trans_le hl), hz i hi]
  have hinf : IsInfinite T := by
    refine hBT.isInfinite_iff.2 fun n ↦ ?_
    obtain ⟨y, hy⟩ := hex n
    obtain ⟨z, hz, hzy⟩ := hrestr n y
    obtain ⟨s, hs, hl, hsz⟩ := RCA₀.exists_seq (𝔐 := 𝔐) (f := fun i ↦ if i ∈ z then 1 else 0) n
    refine ⟨s, ⟨⟨hs, fun i hi ↦ ?_⟩, z, hl ▸ hz, fun i hi ↦ ?_, hl ▸ mono n n y z le_rfl hzy hy⟩,
      hl⟩
    · rw [hsz i (hl ▸ hi)]
      split_ifs <;> simp
    · rw [hsz i (hl ▸ hi)]
      split_ifs with h <;> simp [h]
  obtain ⟨X, hX, hP⟩ := WKL₀.wkl T hT hBT hinf
  refine ⟨X, hX, fun n ↦ ?_⟩
  obtain ⟨s, ⟨-, y, -, hys, hQy⟩, rfl, hsX⟩ := hP n
  exact ⟨y, hQy, fun i hi ↦ (hys i hi).trans (hsX i hi)⟩

end ReverseMath
