module

public import ReverseMath.Principles.OmegaPowerIterate
public import ReverseMath.Principles.RamseyJump

/-!
# Good arrays `[ℕ]ⁿ⁺¹ → ℕⁿ × X` and Ramsey's theorem for all exponents

An infinite sequence `x₀, x₁, …` in an ordering is called *good* if `xᵢ ≤ xⱼ` for some `i < j`. In a
well-ordering, every sequence is good, since a sequence that is not good descends. *Arrays*
generalize infinite sequences: their indices are increasing sequences of numbers instead of numbers.

Let `[ℕ]ᵏ` be the set of the increasing sequences of `k` natural numbers. For `s` and `t` in `[ℕ]ᵏ`,
write `s ◁ t` if `t` results from `s` by removing the first entry and adding a last entry that is
larger than all entries of `s`, as in `⟨0, 3, 5⟩ ◁ ⟨3, 5, 7⟩`. An *array* is a map `F` from `[ℕ]ᵏ`
to an ordering, and it is *good* if `F s ≤ F t` for some `s ◁ t`. For `k = 1`, `⟨i⟩ ◁ ⟨j⟩` means
`i < j`, so this is the notion for infinite sequences.

This file is about the arrays `[ℕ]ⁿ⁺¹ → ℕⁿ × X` for a well-ordering `X`, where `ℕⁿ × X` is ordered
componentwise. The number `n` is any number of the model, standard or not. Over
[`RCA₀`](##ReverseMath.RCA₀):

* Ramsey's theorem for all exponents ([`RTAll`](##ReverseMath.RTAll)) implies that all these arrays
  are good.
* If all these arrays are good, then all iterated powers `ω_n^X` of well-orderings `X` are
  well-orderings ([`Principles.OmegaPowerIterate`](##ReverseMath.Principles.OmegaPowerIterate)).

The second result is due to Freund [Freund2024]. By a theorem of Marcone and Montalbán
[MarconeMontalban2011], the well-orderedness of all `ω_n^X` implies Ramsey's theorem for all
exponents in turn. So the three statements are equivalent
([`RCA₀.goodArrays_iff_rtAll`](##ReverseMath.RCA₀.goodArrays_iff_rtAll)).

## Main definitions

* `Model.natPowProd n X`: the ordering `ℕⁿ × X`.
* `Model.ShiftLT s t`: the relation `s ◁ t`.
* `GoodArrays`: the statement that all arrays `[ℕ]ⁿ⁺¹ → ℕⁿ × X` are good, for every well-ordering
  `X` and every number `n` of the model.

## Main results

* `RCA₀.wf_of_goodArrays`: if all arrays `[ℕ]ⁿ⁺¹ → ℕⁿ × X` are good, then `ω_n^X` is well-founded.
* `RCA₀.iterOmegaPowWO_of_goodArrays`: hence `GoodArrays` implies that all `ω_n^X` are
  well-orderings.
* `RCA₀.goodArrays_of_rtAll`: `RT` for all exponents implies `GoodArrays`.

## Implementation notes

**From a descending sequence to a bad array.** An array is *bad* if it is not good. Let
`f 0 > f 1 > ⋯` in `ω_n^X`. The proof turns `f` into a bad array `[ℕ]ⁿ⁺¹ → ℕⁿ × X`.

For `n = 1`, the values of `f` are non-increasing sequences in `X`. To compare `α = f u₀` with the
smaller `β = f u₁`, two data are enough: the first place `j` where `α` and `β` differ, and the entry
`c ∈ X` of `α` at this place. Let the array map `⟨u₀, u₁⟩` to the pair `⟨j + 1, c⟩`. For example,
let `X = {0 < 1}`, and let `f` begin with `⟨1, 1⟩ > ⟨1, 0, 0⟩ > ⟨1, 0⟩ > ⟨1⟩`:

| `u₀, u₁` | `f u₀` | `f u₁` | `j` | `c` | value of the array |
|---|---|---|---|---|---|
| `0, 1` | `⟨1, 1⟩` | `⟨1, 0, 0⟩` | `1` | `1` | `⟨2, 1⟩` |
| `1, 2` | `⟨1, 0, 0⟩` | `⟨1, 0⟩` | `2` | `0` | `⟨3, 0⟩` |
| `2, 3` | `⟨1, 0⟩` | `⟨1⟩` | `1` | `0` | `⟨2, 0⟩` |

From each row to the next one, `j` or `c` decreases, so the array is bad. In general, let
`α > β > γ`, and suppose that `j` does not decrease from the pair `α, β` to the pair `β, γ`. Then
`c` decreases (`IsDiff.entry_lt`): at the first place where `α` and `β` differ, the entry of `β` is
smaller than the one of `α`, and the later entries of `β` are not larger, because `β` does not
increase.

For larger `n`, the entries `c` are elements of `ω_{n-1}^X`, and the same step is applied to them.
It compares the values for `⟨u₀, u₁⟩` and `⟨u₁, u₂⟩` and gives an array on `[ℕ]³`. After `n` steps,
there are `n` numbers and an element of `X` for every `s ∈ [ℕ]ⁿ⁺¹`. The values of all steps for `s`
form a table with one row for each step (`IsTable`), which is computed by one recursion.

After the first step, the entries `c` need not decrease. If there is no decrease, then the number is
`0` (`dropAt`), and the next entry is a fixed element (`dropExp`). So `j + 1` is used above instead
of `j`. [Freund2024] assumes instead that `X` has an initial segment of type `ω`, and uses its least
element as the value where a sequence has no entry.

**From Ramsey's theorem to good arrays.** If an array `F` is bad, then for every increasing sequence
`u` of length `n + 2`, one of the `n + 1` components of `F` decreases from `⟨u₀, …, uₙ⟩` to
`⟨u₁, …, uₙ₊₁⟩`. The number of this component is a color of `u`. On an infinite homogeneous set, the
same component decreases forever, but `ℕ` and `X` are well-orderings.

## References

* [Freund2024]
* [Marcone2005]
* [MarconeMontalban2011]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X : Set 𝔐.N} {n k p q s t u v w x y : 𝔐.N}

/-- The product `ℕⁿ × X`, as a set of pairs. Its elements are the pairs `⟪v, x⟫` of a sequence `v`
of `n` numbers and an element `x` of `X`, and `⟪v, x⟫ ≤ ⟪w, y⟫` iff `v i ≤ w i` for all `i < n`, and
`x ≤_X y`. -/
def natPowProd (n : 𝔐.N) (X : Set 𝔐.N) : Set 𝔐.N :=
  {p | (Seq (π₁ (π₁ p)) ∧ lh (π₁ (π₁ p)) = n) ∧ (Seq (π₁ (π₂ p)) ∧ lh (π₁ (π₂ p)) = n) ∧
    (∀ i < n, znth (π₁ (π₁ p)) i ≤ znth (π₁ (π₂ p)) i) ∧ ⟪π₂ (π₁ p), π₂ (π₂ p)⟫ ∈ X}

/-- The ordering of `ℕⁿ × X`. -/
lemma pair_mem_natPowProd : ⟪⟪v, x⟫, ⟪w, y⟫⟫ ∈ natPowProd n X ↔
    (Seq v ∧ lh v = n) ∧ (Seq w ∧ lh w = n) ∧ (∀ i < n, znth v i ≤ znth w i) ∧ ⟪x, y⟫ ∈ X := by
  simp [natPowProd]

/-- The elements of `ℕⁿ × X`. -/
lemma pair_mem_field_natPowProd :
    ⟪v, x⟫ ∈ field (natPowProd n X) ↔ (Seq v ∧ lh v = n) ∧ x ∈ field X := by
  simp [pair_mem_natPowProd]

/-- `s ◁ t`: some finite increasing sequence `u = ⟨u₀, u₁, …⟩` has the initial segment `s`, and
`⟨u₁, u₂, …⟩` has the initial segment `t` ([Marcone2005], Definition 1.8). For example,
`⟨0, 3, 5⟩ ◁ ⟨3, 5, 7⟩` with `u = ⟨0, 3, 5, 7⟩`. The lengths of `s` and `t` may differ. -/
def ShiftLT (s t : 𝔐.N) : Prop :=
  ∃ u, IsIncTuple (lh u) Set.univ u ∧ (lh s ≤ lh u ∧ ∀ i < lh s, znth s i = znth u i) ∧
    lh t + 1 ≤ lh u ∧ ∀ i < lh t, znth t i = znth u (i + 1)

end Model

open Model

/-- The statement that every array `F : [ℕ]ⁿ⁺¹ → ℕⁿ × X` is good, for every well-ordering `X` and
every number `n` of the model: there are increasing sequences `s ◁ t` of length `n + 1` with
`F s ≤ F t`. -/
def GoodArrays (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ X ∈ 𝔐.sets, WO X → ∀ n, ∀ F ∈ 𝔐.funs,
    (∀ s, IsIncTuple (n + 1) Set.univ s → F s ∈ field (natPowProd n X)) →
      ∃ s t, IsIncTuple (n + 1) Set.univ s ∧ IsIncTuple (n + 1) Set.univ t ∧ ShiftLT s t ∧
        ⟪F s, F t⟫ ∈ natPowProd n X

/-! ### Comparing two sequences of `ω^Y` -/

section Compare

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {Y : Set 𝔐.N} {α β γ i j : 𝔐.N}

/-- `i` is the first place where `α` and `β` differ: they agree before `i`, and at `i` one of them
ends or the entries are different. If `α = β`, then `i` is their length. -/
private def IsDiff (α β i : 𝔐.N) : Prop :=
  i ≤ lh α ∧ (∀ j < i, znth α j = znth β j) ∧ (i = lh α ∨ i = lh β ∨ znth α i ≠ znth β i) ∧
    i ≤ lh β

/-- Any two sequences have a first place where they differ, in the sense of `IsDiff`. -/
private lemma exists_isDiff (α β : 𝔐.N) : ∃ i, IsDiff α β i := by
  obtain ⟨i, hi, hmin⟩ := RCA₀.least_number
    (P := fun i ↦ i = lh α ∨ i = lh β ∨ znth α i ≠ znth β i) (a := lh α) (.inl rfl)
  refine ⟨i, not_lt.1 fun h ↦ hmin _ h (.inl rfl), fun j hj ↦ ?_, hi,
    not_lt.1 fun h ↦ hmin _ h (.inr (.inl rfl))⟩
  by_contra hne
  exact hmin j hj (.inr (.inr hne))

/-- The first place where two sequences differ is unique. -/
private lemma IsDiff.unique (h : IsDiff α β i) (h' : IsDiff α β j) : i = j := by
  have key {i j : 𝔐.N} (h : IsDiff α β i) (h' : IsDiff α β j) : ¬i < j := fun hlt ↦ by
    rcases h.2.2.1 with rfl | rfl | hne
    · exact not_lt.2 h'.1 hlt
    · exact not_lt.2 h'.2.2.2 hlt
    · exact hne (h'.2.1 i hlt)
  exact le_antisymm (not_lt.1 (key h' h)) (not_lt.1 (key h h'))

/-- If `β < α`, then `α` has an entry at the first place where they differ, and it is larger than
the entry of `β` if there is one. -/
private lemma IsDiff.entry (h : IsDiff α β i) (hlt : OrdLT (omegaPow Y) β α) :
    i < lh α ∧ (i < lh β → OrdLT Y (znth β i) (znth α i)) := by
  obtain ⟨-, -, hl | ⟨k, hkβ, hkα, hag, hk⟩⟩ := ordLT_omegaPow.1 hlt
  · obtain rfl : i = lh β := by
      refine h.unique ⟨hl.1.le, fun j hj ↦ (hl.2 j hj).symm, .inr (.inl rfl), le_rfl⟩
    exact ⟨hl.1, fun h ↦ absurd h (_root_.lt_irrefl _)⟩
  · obtain rfl : i = k := h.unique
      ⟨hkα.le, fun j hj ↦ (hag j hj).symm, .inr (.inr hk.ne.symm), hkβ.le⟩
    exact ⟨hkα, fun _ ↦ hk⟩

/-- Let `α > β > γ` in `ω^Y`, and let `α` and `β` differ for the first time at `i`, and `β` and `γ`
at `j ≥ i`. Then the entry of `β` at `j` is smaller than the entry of `α` at `i`: it is at most the
entry of `β` at `i`, since `β` does not increase, and this entry is smaller than the one of `α`. -/
private lemma IsDiff.entry_lt (hY : LO Y) (h : IsDiff α β i) (h' : IsDiff β γ j)
    (hβα : OrdLT (omegaPow Y) β α) (hγβ : OrdLT (omegaPow Y) γ β) (hij : i ≤ j) :
    OrdLT Y (znth β j) (znth α i) := by
  have hj := (h'.entry hγβ).1
  have hlt := (h.entry hβα).2 (hij.trans_lt hj)
  rcases hij.lt_or_eq with hij | rfl
  · exact hY.ordLT_of_mem_of_ordLT ((ordLT_omegaPow.1 hβα).1.antitone j hj i hij) hlt
  · exact hlt

end Compare

/-! ### A bad array from a descending sequence in `ω_n^X` -/

section Table

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X W : Set 𝔐.N} {f : 𝔐.N → 𝔐.N} {U : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N}
  {n k l a o x₀ α β γ s t v : 𝔐.N}

/-- The first place where `α` and `β` differ, as a function of `α` and `β`. -/
private noncomputable def diff (α β : 𝔐.N) : 𝔐.N := Classical.choose (exists_isDiff α β)

private lemma isDiff_diff (α β : 𝔐.N) : IsDiff α β (diff α β) :=
  Classical.choose_spec (exists_isDiff α β)

open Classical in
/-- The number for `α, β ∈ ω_l^X`: `0` if `α` is not above `β`, and otherwise `i + 1` for the first
place `i` where they differ. -/
private noncomputable def dropAt (W : Set 𝔐.N) (l α β : 𝔐.N) : 𝔐.N :=
  if OrdLT (column W l) β α then diff α β + 1 else 0

open Classical in
/-- The exponent for `α, β ∈ ω_l^X`, an element of `ω_{l-1}^X`: the entry of `α` at the first place
where it differs from `β`, if `α` is above `β`. Otherwise it is a fixed element of `ω_{l-1}^X`: the
given `x₀ ∈ X` for `l = 1`, and the empty sequence for `l > 1`. -/
private noncomputable def dropExp (W : Set 𝔐.N) (x₀ l α β : 𝔐.N) : 𝔐.N :=
  if OrdLT (column W l) β α then znth α (diff α β) else if l = 1 then x₀ else ∅

private lemma dropAt_of_ordLT (h : OrdLT (column W l) β α) : dropAt W l α β = diff α β + 1 :=
  ite_eq_left h

private lemma dropExp_of_ordLT (h : OrdLT (column W l) β α) :
    dropExp W x₀ l α β = znth α (diff α β) := ite_eq_left h

private lemma definableFn_diff : Model.DefinableFn (𝔐 := 𝔐) (k := 2) fun v ↦ diff (v 0) (v 1) := by
  have h : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 3 → 𝔐.N ↦ IsDiff (v 1) (v 2) (v 0) := by
    unfold IsDiff
    rm_definability
  exact h.of_iff fun v ↦ ⟨fun h ↦ h.unique (isDiff_diff _ _), fun h ↦ by
    change v 0 = diff (v 1) (v 2) at h
    rw [h]
    exact isDiff_diff _ _⟩

private lemma definableFn_dropAt (hW : W ∈ 𝔐.sets) :
    Model.DefinableFn (k := 3) fun v ↦ dropAt W (v 0) (v 1) (v 2) := by
  classical
  have := definableFn_diff (𝔐 := 𝔐)
  unfold dropAt
  exact DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (by rm_definability) (.const 0)

private lemma definableFn_dropExp (hW : W ∈ 𝔐.sets) (x₀ : 𝔐.N) :
    Model.DefinableFn (k := 3) fun v ↦ dropExp W x₀ (v 0) (v 1) (v 2) := by
  classical
  have := definableFn_diff (𝔐 := 𝔐)
  unfold dropExp
  exact DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (by rm_definability)
    (DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (.const _) (.const _))

/-- `U r k a` is the entry number `a` in row `k` of the table of a sequence `r`. Row `0` consists of
the values `f (r a)` in `ω_n^X`. The entry number `a` of row `k + 1` is the exponent (`dropExp`) for
the entries number `a` and `a + 1` of row `k`. So row `k` consists of elements of `ω_{n-k}^X`, and
the entry number `a` of row `k` depends on `r a, …, r (a + k)`. -/
private def IsTable (W : Set 𝔐.N) (f : 𝔐.N → 𝔐.N) (n x₀ : 𝔐.N)
    (U : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N) : Prop :=
  (∀ r a, a < lh r → U r 0 a = f (znth r a)) ∧
    ∀ r k a, a < lh r → U r (k + 1) a = dropExp W x₀ (n - k) (U r k a) (U r k (a + 1))

/-- The tables of all sequences `r` are given by one definable function `U`. -/
private lemma exists_isTable (hW : W ∈ 𝔐.sets) (hf : f ∈ 𝔐.funs) (n x₀ : 𝔐.N) :
    ∃ U, IsTable W f n x₀ U ∧ Model.DefinableFn (k := 3) fun v ↦ U (v 0) (v 1) (v 2) := by
  have := Model.DefinableFn.of_mem_funs hf
  have hde := definableFn_dropExp hW x₀
  obtain ⟨h₀, hh₀, hs₀⟩ := RCA₀.exists_seq_fun (𝔐 := 𝔐) (l := fun r ↦ lh r)
    (g := fun r a ↦ f (znth r a))
  obtain ⟨h₁, hh₁, hs₁⟩ := RCA₀.exists_seq_fun (𝔐 := 𝔐) (l := fun p ↦ lh (π₂ p))
    (g := fun p a ↦ dropExp W x₀ (n - π₁ p) (znth (π₂ p) a) (znth (π₂ p) (a + 1)))
  have := Model.DefinableFn.of_mem_funs hh₀
  have := Model.DefinableFn.of_mem_funs hh₁
  obtain ⟨S, hS, hS0, hSs⟩ := RCA₀.exists_rec₂ h₀ (g := fun _ k s ↦ h₁ ⟪k, s⟫)
  have := Model.DefinableFn.of_mem_funs hS
  have hlh (r k : 𝔐.N) : lh (S ⟪r, k⟫) = lh r := by
    refine RCA₀.induction (P := fun k ↦ lh (S ⟪r, k⟫) = lh r) ?_ (fun k ih ↦ ?_) k
    · rw [hS0, (hs₀ r).2.1]
    · rw [hSs, (hs₁ _).2.1, pi₂_pair, ih]
  refine ⟨fun r k a ↦ znth (S ⟪r, k⟫) a, ⟨fun r a ha ↦ ?_, fun r k a ha ↦ ?_⟩, by rm_definability⟩
  · change znth (S ⟪r, 0⟫) a = _
    rw [hS0, (hs₀ r).2.2 a ha]
  · change znth (S ⟪r, k + 1⟫) a =
      dropExp W x₀ (n - k) (znth (S ⟪r, k⟫) a) (znth (S ⟪r, k⟫) (a + 1))
    rw [hSs, (hs₁ _).2.2 a (by simpa [hlh] using ha)]
    simp

/-- The entries of row `k` of the table are elements of `ω_{n-k}^X`. -/
private lemma IsTable.mem_field (hU : IsTable W f n x₀ U)
    (hseq : IsOmegaPowSeq n X W) (hx₀ : x₀ ∈ field X) (hf : ∀ m, f m ∈ field (column W n))
    (hk : k ≤ n) (ha : a < lh s) : U s k a ∈ field (column W (n - k)) := by
  rcases eq_zero_or_pos k with rfl | hk0
  · rw [hU.1 s a ha, tsub_zero]
    exact hf _
  obtain ⟨k, rfl⟩ := eq_succ_of_pos hk0
  obtain ⟨l, rfl⟩ := exists_add_of_le hk
  have h₁ : k + 1 + l - k = l + 1 := by rw [add_assoc, add_comm 1 l, add_tsub_cancel_left]
  rw [hU.2 s k a ha, add_tsub_cancel_left, h₁, dropExp, hseq.2 l (by simp)]
  split_ifs with hlt hl
  · exact (ordLT_omegaPow.1 hlt).2.1.mem_field _ ((isDiff_diff _ _).entry hlt).1
  · obtain rfl : l = 0 := by simpa using hl
    rwa [hseq.1]
  · have hl0 : l ≠ 0 := fun h ↦ hl (by rw [h, zero_add])
    obtain ⟨l, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.2 hl0)
    rw [hseq.2 l ((lt_add_one l).trans_le le_add_self), mem_field_omegaPow]
    exact ⟨seq_empty, fun i hi ↦ absurd hi (by simp), fun i hi ↦ absurd hi (by simp)⟩

/-- If `s` is the segment of `t` from place `o` on, then the table of `s` is a part of the table of
`t`: its entries are the ones of `t`, shifted by `o`. -/
private lemma IsTable.eq_of_segment (hU : IsTable W f n x₀ U)
    (hUd : Model.DefinableFn (k := 3) fun v ↦ U (v 0) (v 1) (v 2)) (hl : lh s + o ≤ lh t)
    (hst : ∀ a < lh s, znth s a = znth t (a + o)) (k : 𝔐.N) :
    ∀ a < lh s, a + k < lh s → U s k a = U t k (a + o) := by
  refine RCA₀.induction (P := fun k ↦ ∀ a < lh s, a + k < lh s → U s k a = U t k (a + o))
    (fun a ha _ ↦ ?_) (fun k ih a ha hak ↦ ?_) k
  · rw [hU.1 s a ha, hU.1 t _ ((add_lt_add_left ha o).trans_le hl), hst a ha]
  · have h₁ : a + 1 + k < lh s := by rwa [add_assoc, add_comm 1 k]
    rw [hU.2 s k a ha, hU.2 t k _ ((add_lt_add_left ha o).trans_le hl),
      ih a ha ((add_lt_add_right (lt_add_one k) a).trans hak),
      ih (a + 1) (lt_of_le_of_lt le_self_add h₁) h₁, add_right_comm]

/-- **Descent in the table.** Let `f (t 1) < f (t 0)`. For each row `k < n` of the table of `t`, let
the number `dropAt` for the first two entries be at most the one for the second and third entry.
Then in each row `k ≤ n` the second entry is below the first one.

Proof by induction on `k`: if the second entry of row `k` is below the first one, then their number
is not `0`. So the number for the second and third entry is not `0` either, and the third entry is
below the second one. Now `IsDiff.entry_lt` gives the claim for row `k + 1`. -/
private lemma IsTable.descends (hU : IsTable W f n x₀ U)
    (hUd : Model.DefinableFn (k := 3) fun v ↦ U (v 0) (v 1) (v 2)) (hW : W ∈ 𝔐.sets)
    (hX : LO X) (hseq : IsOmegaPowSeq n X W) (ht : 1 < lh t)
    (h₀ : OrdLT (column W n) (f (znth t 1)) (f (znth t 0)))
    (hdrop : ∀ k < n, dropAt W (n - k) (U t k 0) (U t k 1) ≤ dropAt W (n - k) (U t k 1) (U t k 2))
    (hk : k ≤ n) : OrdLT (column W (n - k)) (U t k 1) (U t k 0) := by
  have h0t : 0 < lh t := one_pos.trans ht
  refine RCA₀.induction (P := fun k ↦ k ≤ n → OrdLT (column W (n - k)) (U t k 1) (U t k 0))
    (fun _ ↦ ?_) (fun k ih hk ↦ ?_) k (by unfold OrdLT; simp only [mem_column]; rm_definability) hk
  · rwa [hU.1 t 0 h0t, hU.1 t 1 ht, tsub_zero]
  have hkn := succ_le_iff_lt.1 hk
  have hβα := ih hkn.le
  have hle := hdrop k hkn
  obtain ⟨l, rfl⟩ := exists_add_of_le hk
  have h₁ : k + 1 + l - k = l + 1 := by rw [add_assoc, add_comm 1 l, add_tsub_cancel_left]
  have hln : l < k + 1 + l := by simp
  rw [h₁] at hβα hle
  have hγβ : OrdLT (column W (l + 1)) (U t k 2) (U t k 1) := by
    by_contra h
    simp [dropAt, hβα, h] at hle
  rw [dropAt_of_ordLT hβα, dropAt_of_ordLT hγβ] at hle
  rw [add_tsub_cancel_left, hU.2 t k 0 h0t, hU.2 t k 1 ht, h₁, zero_add, one_add_one_eq_two,
    dropExp_of_ordLT hβα, dropExp_of_ordLT hγβ]
  rw [hseq.2 l hln] at hβα hγβ
  exact (isDiff_diff _ _).entry_lt (hseq.lo hW hX hln.le) (isDiff_diff _ _) hβα hγβ
    (le_of_add_le_add_right hle)

end Table

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X W : Set 𝔐.N} {n : 𝔐.N}

/-- **If every array `[ℕ]ⁿ⁺¹ → ℕⁿ × X` is good, then `ω_n^X` is well-founded**
([Freund2024], Theorem 6), for a nonempty linear ordering `X`.

Proof: let `f` be a descending sequence in `ω_n^X`. Map `s ∈ [ℕ]ⁿ⁺¹` to the numbers `dropAt` for the
first two entries of the rows `0, …, n - 1` of its table, and to the entry of row `n`, which is in
`X`. This array is good, so its value for `s` is at most the one for `t`, for some `s ◁ t`. Let `u`
be an increasing sequence that contains `s` from place `0` on and `t` from place `1` on. The table
of `u` contains the tables of `s` and `t`. By `IsTable.descends`, the second entry of its row `n` is
below the first one. But these are the last components of the values for `t` and `s`, a
contradiction. -/
theorem wf_of_goodArrays (hlo : LO X) (hne : (field X).Nonempty)
    (hW : W ∈ 𝔐.sets) (hseq : IsOmegaPowSeq n X W)
    (hgood : ∀ F ∈ 𝔐.funs, (∀ s, IsIncTuple (n + 1) Set.univ s → F s ∈ field (natPowProd n X)) →
      ∃ s t, IsIncTuple (n + 1) Set.univ s ∧ IsIncTuple (n + 1) Set.univ t ∧ ShiftLT s t ∧
        ⟪F s, F t⟫ ∈ natPowProd n X) : WF (column W n) := by
  rintro ⟨f, hf, hdesc⟩
  obtain ⟨x₀, hx₀⟩ := hne
  have hWlo := hseq.lo hW hlo le_rfl
  obtain ⟨U, hU, hUd⟩ := exists_isTable hW hf n x₀
  have hdd := definableFn_dropAt hW
  obtain ⟨d, hd, hds⟩ := exists_seq_fun (𝔐 := 𝔐) (l := fun _ ↦ n)
    (g := fun s i ↦ dropAt W (n - i) (U s i 0) (U s i 1))
  have := Model.DefinableFn.of_mem_funs hd
  obtain ⟨s, t, hs, ht, ⟨u, hu, ⟨hsu, hsu'⟩, htu, htu'⟩, hle⟩ :=
    hgood (fun s ↦ ⟪d s, U s n 0⟫) fun_mem fun s hs ↦ by
      refine pair_mem_field_natPowProd.2 ⟨⟨(hds s).1, (hds s).2.1⟩, ?_⟩
      have h := hU.mem_field (k := n) (a := 0) (s := s) hseq hx₀
        (fun m ↦ hWlo.ordLT_right_mem_field (hdesc m)) le_rfl (by simp [hs.2.1])
      rwa [tsub_self, hseq.1] at h
  obtain ⟨-, -, hd', hx⟩ := pair_mem_natPowProd.1 hle
  have hls := hs.2.1
  have hlt := ht.2.1
  have hn2 : n + 1 + 1 ≤ lh u := hlt ▸ htu
  have h1u : 1 < lh u := lt_of_lt_of_le (by simp) hn2
  have hUs {k a : 𝔐.N} (h : a + k < n + 1) : U s k a = U u k a := by
    have := hU.eq_of_segment (o := 0) (s := s) (t := u) hUd (by simpa using hsu)
      (by simpa using hsu') k a (hls ▸ lt_of_le_of_lt le_self_add h) (hls ▸ h)
    simpa using this
  have hUt {k a : 𝔐.N} (h : a + k < n + 1) : U t k a = U u k (a + 1) :=
    hU.eq_of_segment (o := 1) (s := t) (t := u) hUd htu htu' k a
      (hlt ▸ lt_of_le_of_lt le_self_add h) (hlt ▸ h)
  have h := hU.descends (k := n) (t := u) hUd hW hlo hseq h1u ?_ (fun k hk ↦ ?_) le_rfl
  · rw [hUs (by simp), hUt (by simp), zero_add] at hx
    rw [tsub_self, hseq.1] at h
    exact h.ne (hlo.antisymm h.mem hx)
  · exact ordLT_of_lt_of_descending (column_mem hW n) hWlo hf hdesc
      (hu.2.2.2 1 h1u 0 one_pos)
  · have h₁ : 1 + k < n + 1 := by rw [add_comm]; gcongr
    have := hd' k hk
    rwa [(hds s).2.2 k hk, (hds t).2.2 k hk, hUs (by simpa using hk.trans (lt_add_one n)), hUs h₁,
      hUt (by simpa using hk.trans (lt_add_one n)), hUt h₁, zero_add, one_add_one_eq_two] at this

/-- **If all arrays `[ℕ]ⁿ⁺¹ → ℕⁿ × X` are good, then all `ω_n^X` are well-orderings**, for
well-orderings `X`. For nonempty `X`, this is `wf_of_goodArrays`. If `X` is empty, then `ω_n^X` is
contained in `ω_n^Y` for an ordering `Y` with one element. -/
theorem iterOmegaPowWO_of_goodArrays (h : GoodArrays 𝔐) : IterOmegaPowWO 𝔐 := by
  intro X hX hwo n W hW hseq
  refine ⟨hseq.lo hW hwo.lo le_rfl, ?_⟩
  by_cases hne : (field X).Nonempty
  · exact wf_of_goodArrays hwo.lo hne hW hseq (h X hX hwo n)
  have hXe (p : 𝔐.N) : p ∉ X := fun hp ↦ hne ⟨π₁ p, hwo.lo.left_mem_field (j := π₂ p) (by simpa)⟩
  let Y : Set 𝔐.N := {p | p = ⟪0, 0⟫}
  have hY : Y ∈ 𝔐.sets := setOf_mem
  have hYp {a b : 𝔐.N} : ⟪a, b⟫ ∈ Y ↔ a = 0 ∧ b = 0 := by simp [Y]
  have hYwo : WO Y :=
    { lo :=
        { left_mem_field := fun h ↦ hYp.2 ⟨(hYp.1 h).1, (hYp.1 h).1⟩
          right_mem_field := fun h ↦ hYp.2 ⟨(hYp.1 h).2, (hYp.1 h).2⟩
          antisymm := fun h _ ↦ (hYp.1 h).1.trans (hYp.1 h).2.symm
          trans := fun h h' ↦ hYp.2 ⟨(hYp.1 h).1, (hYp.1 h').2⟩
          total := fun h h' ↦ .inl (hYp.2 ⟨(hYp.1 h).1, (hYp.1 h').1⟩) }
      wf := fun ⟨f, _, hf⟩ ↦ (hf 0).ne ((hYp.1 (hf 0).mem).1.trans (hYp.1 (hf 0).mem).2.symm) }
  obtain ⟨V, hV, hVseq⟩ := exists_isOmegaPowSeq hY
  have hsub := hseq.mono hW hV (hVseq n) (fun p hp ↦ absurd hp (hXe p)) le_rfl
  exact fun ⟨f, hf, hdesc⟩ ↦ wf_of_goodArrays hYwo.lo ⟨0, hYp.2 ⟨rfl, rfl⟩⟩ hV (hVseq n)
    (h Y hY hYwo n) ⟨f, hf, fun m ↦ ⟨hsub (hdesc m).mem, (hdesc m).ne⟩⟩

/-- The coloring of the increasing sequences `u` of length `n + 2` for an array `F`: the least
`i < n` such that the component `i` decreases from `F ⟨u₀, …, uₙ⟩` to `F ⟨u₁, …, uₙ₊₁⟩`, and `n` if
there is none. -/
private lemma exists_array_coloring {F : 𝔐.N → 𝔐.N} (hF : F ∈ 𝔐.funs) (n : 𝔐.N) :
    ∃ e₀ ∈ 𝔐.funs, ∃ e₁ ∈ 𝔐.funs, ∃ c ∈ 𝔐.funs,
      (∀ u, Seq (e₀ u) ∧ lh (e₀ u) = n + 1 ∧ ∀ i < n + 1, znth (e₀ u) i = znth u i) ∧
      (∀ u, Seq (e₁ u) ∧ lh (e₁ u) = n + 1 ∧ ∀ i < n + 1, znth (e₁ u) i = znth u (i + 1)) ∧
      (∀ u, c u < n + 1) ∧
      (∀ u, c u < n → znth (π₁ (F (e₁ u))) (c u) < znth (π₁ (F (e₀ u))) (c u)) ∧
      ∀ u, ∀ i < c u, znth (π₁ (F (e₀ u))) i ≤ znth (π₁ (F (e₁ u))) i := by
  have := Model.DefinableFn.of_mem_funs hF
  obtain ⟨e₀, h₀, hs₀⟩ := exists_seq_fun (𝔐 := 𝔐) (l := fun _ ↦ n + 1) (g := fun u i ↦ znth u i)
  obtain ⟨e₁, h₁, hs₁⟩ :=
    exists_seq_fun (𝔐 := 𝔐) (l := fun _ ↦ n + 1) (g := fun u i ↦ znth u (i + 1))
  have := Model.DefinableFn.of_mem_funs h₀
  have := Model.DefinableFn.of_mem_funs h₁
  have hex (u : 𝔐.N) : ∃ i,
      (i = n ∨ i < n ∧ znth (π₁ (F (e₁ u))) i < znth (π₁ (F (e₀ u))) i) ∧
      ∀ j < i, ¬(j = n ∨ j < n ∧ znth (π₁ (F (e₁ u))) j < znth (π₁ (F (e₀ u))) j) :=
    least_number (a := n) (P := fun i ↦
      i = n ∨ i < n ∧ znth (π₁ (F (e₁ u))) i < znth (π₁ (F (e₀ u))) i) (.inl rfl)
  choose c hc hmin using hex
  have hle (u : 𝔐.N) : c u ≤ n := not_lt.1 fun h ↦ hmin u n h (.inl rfl)
  exact ⟨e₀, h₀, e₁, h₁, c, fun_mem (definableFn_of_least hc hmin), hs₀, hs₁,
    fun u ↦ lt_succ_iff_le.2 (hle u), fun u h ↦ ((hc u).resolve_left h.ne).2,
    fun u i hi ↦ not_lt.1 fun h ↦ hmin u i hi (.inr ⟨hi.trans_le (hle u), h⟩)⟩

/-- **Ramsey's theorem for all exponents implies that all arrays are good.** Suppose that
`F : [ℕ]ⁿ⁺¹ → ℕⁿ × X` is not good. Then for every increasing sequence `u` of length `n + 2`, one of
the `n + 1` components of `F` decreases from `⟨u₀, …, uₙ⟩` to `⟨u₁, …, uₙ₊₁⟩`. On an infinite set
`h 0 < h 1 < ⋯` it is always the same component. The values at `⟨h k, …, h (k + n)⟩`, for
`k = 0, 1, …`, descend in this component, but `ℕ` and `X` are well-orderings. -/
theorem goodArrays_of_rtAll (hRT : RTAll 𝔐) : GoodArrays 𝔐 := by
  intro X hX hwo n F hF hFX
  by_contra! hbad
  obtain ⟨e₀, h₀, e₁, h₁, c, hc, hs₀, hs₁, hcn, hc₁, hc₂⟩ := exists_array_coloring hF n
  obtain ⟨H, hH, hinf, a, ha⟩ := hRT (n + 1 + 1) (n + 1) c hc fun u _ ↦ hcn u
  obtain ⟨h, hh, hmono, hhH⟩ := exists_strictMono_mem (W := {p | π₂ p ∈ H}) setOf_mem
    fun _ m ↦ (hinf m).imp fun x hx ↦ ⟨hx.2, by simpa using hx.1⟩
  have := Model.DefinableFn.of_mem_funs hF
  have := Model.DefinableFn.of_mem_funs hh
  have := Model.DefinableFn.of_mem_funs h₀
  obtain ⟨w, hw, hws⟩ :=
    exists_seq_fun (𝔐 := 𝔐) (l := fun _ ↦ n + 1 + 1) (g := fun k i ↦ h (k + i))
  have := Model.DefinableFn.of_mem_funs hw
  have hwinc (k : 𝔐.N) : IsIncTuple (n + 1 + 1) H (w k) :=
    ⟨(hws k).1, (hws k).2.1, fun i hi ↦ by
      rw [(hws k).2.2 i hi]
      simpa using hhH (k + i), fun i hi j hj ↦ by
      rw [(hws k).2.2 i hi, (hws k).2.2 j (hj.trans hi)]
      exact hmono (add_lt_add_right hj k)⟩
  have hn1 : n + 1 < n + 1 + 1 := lt_add_one _
  have hinc₀ (k : 𝔐.N) : IsIncTuple (n + 1) Set.univ (e₀ (w k)) :=
    ⟨(hs₀ _).1, (hs₀ _).2.1, fun _ _ ↦ trivial, fun i hi j hj ↦ by
      rw [(hs₀ _).2.2 i hi, (hs₀ _).2.2 j (hj.trans hi)]
      exact (hwinc k).2.2.2 i (hi.trans hn1) j hj⟩
  -- the shifted sequence for `k` is the initial segment for `k + 1`
  have hshift (k : 𝔐.N) : e₁ (w k) = e₀ (w (k + 1)) := by
    refine (hs₁ _).1.ext_znth (hs₀ _).1 ((hs₁ _).2.1.trans (hs₀ _).2.1.symm) fun i hi ↦ ?_
    rw [(hs₁ _).2.1] at hi
    rw [(hs₁ _).2.2 i hi, (hs₀ _).2.2 i hi, (hws k).2.2 _ (by simpa using hi),
      (hws _).2.2 i (hi.trans hn1), add_right_comm, add_assoc]
  have hlt (k : 𝔐.N) : ShiftLT (e₀ (w k)) (e₀ (w (k + 1))) := by
    refine ⟨w k, ?_, ⟨?_, fun i hi ↦ ?_⟩, ?_, fun i hi ↦ ?_⟩
    · rw [(hws k).2.1]
      exact (hwinc k).mono (Set.subset_univ _)
    · rw [(hs₀ _).2.1, (hws k).2.1]
      exact hn1.le
    · exact (hs₀ _).2.2 i ((hs₀ _).2.1 ▸ hi)
    · rw [(hs₀ _).2.1, (hws k).2.1]
    · rw [← hshift]
      exact (hs₁ _).2.2 i ((hs₀ _).2.1 ▸ hi)
  have hcol (k : 𝔐.N) : c (w k) = a := ha _ (hwinc k)
  rcases (lt_succ_iff_le.1 (hcol 0 ▸ hcn (w 0))).lt_or_eq with han | rfl
  · -- a component in `ℕ` descends
    refine wo_leSet.wf ⟨fun k ↦ znth (π₁ (F (e₀ (w k)))) a, fun_mem, fun k ↦ ordLT_leSet.2 ?_⟩
    have := hc₁ (w k) (by rwa [hcol])
    rwa [hcol, hshift] at this
  · -- the component in `X` descends
    refine hwo.wf ⟨fun k ↦ π₂ (F (e₀ (w k))), fun_mem, fun k ↦ ?_⟩
    have hf (k : 𝔐.N) := pair_mem_field_natPowProd.1
      ((pair_unpair (F (e₀ (w k)))).symm ▸ hFX _ (hinc₀ k))
    by_contra h
    refine hbad _ _ (hinc₀ k) (hinc₀ (k + 1)) (hlt k) ?_
    rw [← pair_unpair (F (e₀ (w k))), ← pair_unpair (F (e₀ (w (k + 1))))]
    refine pair_mem_natPowProd.2 ⟨(hf k).1, (hf (k + 1)).1, fun i hi ↦ ?_,
      (hwo.lo.not_ordLT_iff (hf k).2 (hf (k + 1)).2).1 h⟩
    rw [← hshift]
    exact hc₂ (w k) i (by rwa [hcol])

end RCA₀

end ReverseMath
