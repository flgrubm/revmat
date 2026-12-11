module

public import ReverseMath.Principles.OmegaPower

/-!
# Approximating a Turing jump by finite strings: true stages

The Turing jump `Z′` of a set `Z` is not computable from `Z`, but it can be enumerated in stages
`0, 1, 2, …`: at each stage, finitely many numbers have been enumerated, and `Z′` consists of the
numbers that are enumerated at some stage. So a stage gives a guess for the first few numbers: `j`
is in `Z′` iff `j` has been enumerated by now. The guess "yes" is final, but the guess "no" is
refuted if `j` is enumerated later. A stage `t` *looks true* at a later stage `m` if none of its
guesses has been refuted up to stage `m`. A stage is *true* if it looks true at all later stages.
Then its guesses are correct.

This file treats the approximation for one jump, in a form that can be iterated: the jump is taken
of a set that is itself given only by an approximation. A *level* is a function `C` that lists for
every stage `m` the stages that look true at `m`, with the guesses made there. From a level `C`, and
a relation `E` that says which numbers the string `C m` enumerates, the next level `C'` is defined
(`IsNextLevel`).

The main result says what a level costs. Let `Y` be a linear ordering, and let `g` map the stages to
elements of `Y` such that `g m < g t` whenever an earlier stage `t` looks true at `m` in `C'`. Then
there is a map `f` of the stages to the ordering `ω^Y`
([`Principles.OmegaPower`](##ReverseMath.Principles.OmegaPower)) such that `f m < f t` whenever an
earlier stage `t` looks true at `m` in `C`. A stage that looks true in `C'` also looks true in `C`,
but not conversely. So `f` descends in more cases than `g`, and the cost is one power of `ω`.
[`Principles.OmegaPowerJump`](##ReverseMath.Principles.OmegaPowerJump) applies the result `n` times,
to show that the first `n` jumps of `Z` exist if `ω_n^X` is a well-ordering for every well-ordering
`X`.

## Main definitions

* `IsLevel C`: `C` is a level.
* `IsStage C t m`: the stage `t` looks true at stage `m` in the level `C`.
* `IsNextLevel E C C'`: `C'` is the level after `C`, for the enumeration relation `E`.
* `IsPowSeq C' g m τ`: `τ` is the element `f m` of `ω^Y` for the stage `m`.

## Main results

* `IsNextLevel.isLevel`: the next level is a level.
* `IsNextLevel.isStage`: if `t` looks true at `m` in `C'`, then also in `C`.
* `IsNextLevel.bit`: the bits of `C' m` tell which numbers `C m` enumerates.
* `IsNextLevel.ordLT_of_isPowSeq`: if `g` descends along `C'` in `Y`, then `f` descends along `C` in
  `ω^Y`.

## Implementation notes

**The next level, on an example.** Let `C` be a level in which all stages `t ≤ m` look true at `m`,
and suppose that the number `0` is enumerated from stage `3` on, and no other number is enumerated
up to stage `4`. The third column lists the stages that look true in `C'`, each with its guess. The
last column is the element `f m` of `ω^Y`, which is explained below.

| `m` | enumerated | stages in `C' m`, with guesses | `f m` |
|---|---|---|---|
| `0` | | `0` | `⟨g 0, g 0⟩` |
| `1` | | `0`; `1` (`0`: no) | `⟨g 0, g 1, g 1⟩` |
| `2` | | `0`; `1` (`0`: no); `2` (`1`: no) | `⟨g 0, g 1, g 2, g 2⟩` |
| `3` | `0` | `0`; `3` (`0`: yes) | `⟨g 3, g 3, g 3⟩` |
| `4` | `0` | `0`; `3` (`0`: yes); `4` (`1`: no) | `⟨g 3, g 3, g 4, g 4⟩` |

The first stage in the list makes no guess, the next one guesses about the number `0`, the next one
about the number `1`, and so on. A new stage is appended with the guess about the next number. But
at stage `3`, the number `0` is enumerated. This refutes the guess of the stage `1`. So this stage
and all later ones are removed, and stage `3` takes the place of stage `1`, with the correct guess.

**The sequence for a stage.** Let `t₀ < t₁ < ⋯ < tₗ = m` be the stages in `C' m`, so that `tⱼ₊₁`
guesses about the number `j`. By assumption, `g t₀ > g t₁ > ⋯ > g tₗ`. The sequence `f m` has
`l + 2` entries:

* For `j < l`, the entry number `j` is `g tⱼ₊₁` if `j` has been enumerated, and the larger value
  `g tⱼ` if not.
* The last two entries are `g tₗ = g m`.

Now let `m` be a new stage, and let `t` be the stage before `m` in `C m`. In the example,
`t = m - 1`. Let `t₀ < ⋯ < tₗ = t` be the stages in `C' t`. Then `f m < f t` in the lexicographic
ordering, where the first place of difference decides:

* If a number `j < l` is enumerated at `m`, but not at `t`, take the least such `j`. The entries
  before place `j` stay. The entry at place `j` changes from `g tⱼ` to `g m`, which is smaller,
  since `tⱼ` looks true at `m` in `C'`. The entries after it do not matter. In the example, this is
  the step from `t = 2` to `m = 3`, with `j = 0`.
* Otherwise, `m` is appended to the list, with its guess about the number `l`. The entries before
  place `l` stay. If `l` is enumerated at `m`, then the entry at place `l` changes from `g t` to
  `g m`. If not, it stays `g t`, and the entry at place `l + 1` changes from `g t` to `g m`. This is
  why the last value occurs twice. In the example, these are the other three steps.

**Finite strings.** The values `C m` are codes of finite sequences, so a level is a function, and
the statements about levels are arithmetical. The theorems are proved in `ACA₀` by arithmetical
induction.

## See also

* [`Principles.OmegaPowerReversal`](##ReverseMath.Principles.OmegaPowerReversal): a similar descent
  in `ω^X`, for the range of one function instead of a Turing jump.

## References

* [MarconeMontalban2011], §4 and §5, which use other approximations of the jump.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic Model

/-! ### Levels -/

section Defs

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `C` is a *level*: `C m` lists the stages up to `m` that look true at stage `m`. It is a finite
sequence of pairs `⟪t, b⟫` of a stage `t` and a bit `b`, with increasing stages from `0` to `m`. The
bit of the entry number `j + 1` is the guess about the number `j`; the bit of the entry number `0`
has no meaning. If `⟪t, b⟫` is an entry of `C m`, then `C t` is the initial segment of `C m` that
ends with this entry. -/
structure IsLevel (C : V → V) : Prop where
  /-- `C m` is a finite sequence. -/
  seq (m : V) : Seq (C m)
  /-- `C m` is not empty. -/
  pos (m : V) : 0 < lh (C m)
  /-- The first stage is `0`. -/
  zero (m : V) : π₁ (znth (C m) 0) = 0
  /-- The last stage is `m`. -/
  last (m l : V) : lh (C m) = l + 1 → π₁ (znth (C m) l) = m
  /-- The other stages are smaller than `m`. -/
  lt (m j : V) : j + 1 < lh (C m) → π₁ (znth (C m) j) < m
  /-- Coherence: if `t` is the stage number `j` of `C m`, then `C t` is the initial segment of
  length `j + 1` of `C m`. -/
  coherent (m j : V) : j < lh (C m) → lh (C (π₁ (znth (C m) j))) = j + 1 ∧
    ∀ k < j + 1, znth (C (π₁ (znth (C m) j))) k = znth (C m) k

/-- The stage `t` looks true at stage `m`: it occurs in `C m`. -/
def IsStage (C : V → V) (t m : V) : Prop := ∃ j < lh (C m), π₁ (znth (C m) j) = t

/-- `C'` is the level after `C`, for a relation `E`, where `E σ p` says that the number `p` is
enumerated by the string `σ`.

At a stage `m > 0`, let `t` be the stage before `m` in `C m`. Then `C' m` is obtained from `C' t` in
two steps:

1. Cut `C' t` after the entry number `j`. Here `j` is the least number that is enumerated by `C m`,
   but not by `C t`, if this number is smaller than the length of `C' t`. So the entry number
   `j + 1`, if there is one, is removed together with all later entries, because its guess about `j`
   is refuted. If there is no such number, then `j` is the number of the last entry, and nothing is
   removed.
2. Append the pair of `m` and the bit that tells whether `j` is enumerated by `C m`. -/
structure IsNextLevel (E : V → V → Prop) (C C' : V → V) : Prop where
  /-- At stage `0`, there is only the stage `0`. -/
  zero : Seq (C' 0) ∧ lh (C' 0) = 1 ∧ π₁ (znth (C' 0) 0) = 0
  /-- The step from the stage `t` before `m` to `m`. -/
  step (m l : V) : lh (C m) = l + 1 + 1 → ∃ j < lh (C' (π₁ (znth (C m) l))),
    ((∀ i < j, E (C m) i → E (C (π₁ (znth (C m) l))) i) ∧
      (j + 1 = lh (C' (π₁ (znth (C m) l))) ∨ E (C m) j ∧ ¬E (C (π₁ (znth (C m) l))) j)) ∧
    Seq (C' m) ∧ lh (C' m) = j + 1 + 1 ∧
    (∀ k < j + 1, znth (C' m) k = znth (C' (π₁ (znth (C m) l))) k) ∧
    π₁ (znth (C' m) (j + 1)) = m ∧
    (π₂ (znth (C' m) (j + 1)) = 1 ∧ E (C m) j ∨ π₂ (znth (C' m) (j + 1)) = 0 ∧ ¬E (C m) j)

end Defs

variable {𝔐 : Model.{u}}

namespace IsLevel

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {C : 𝔐.N → 𝔐.N} {j k l m s t : 𝔐.N} (h : IsLevel C)
include h

/-- If `t` looks true at `m`, then `C t` is an initial segment of `C m`. -/
lemma le_lh (ht : IsStage C t m) :
    lh (C t) ≤ lh (C m) ∧ ∀ k < lh (C t), znth (C t) k = znth (C m) k := by
  obtain ⟨j, hj, rfl⟩ := ht
  obtain ⟨h₁, h₂⟩ := h.coherent m j hj
  exact ⟨h₁ ▸ succ_le_iff_lt.2 hj, fun k hk ↦ h₂ k (h₁ ▸ hk)⟩

/-- Every stage looks true at itself. -/
lemma refl (m : 𝔐.N) : IsStage C m m := by
  obtain ⟨l, hl⟩ := eq_succ_of_pos (h.pos m)
  exact ⟨l, hl ▸ lt_add_one l, h.last m l hl⟩

/-- "Looks true at" is transitive. -/
lemma trans (hst : IsStage C s t) (htm : IsStage C t m) : IsStage C s m := by
  obtain ⟨j, hj, rfl⟩ := hst
  obtain ⟨h₁, h₂⟩ := h.le_lh htm
  exact ⟨j, hj.trans_le h₁, by rw [h₂ j hj]⟩

/-- If `t ≠ m` looks true at `m`, then it is an earlier stage, and `C t` is a proper initial segment
of `C m`. -/
lemma lt_of_ne (ht : IsStage C t m) (hne : t ≠ m) : t < m ∧ lh (C t) < lh (C m) := by
  obtain ⟨j, hj, rfl⟩ := ht
  have hj' : j + 1 < lh (C m) :=
    (succ_le_iff_lt.2 hj).lt_of_ne fun he ↦ hne (h.last m j he.symm)
  exact ⟨h.lt m j hj', (h.coherent m j hj).1 ▸ hj'⟩

/-- A stage that looks true at `m` is at most `m`. -/
lemma le (ht : IsStage C t m) : t ≤ m := by
  by_cases hne : t = m
  · exact hne.le
  · exact (h.lt_of_ne ht hne).1.le

/-- Of two entries of `C m`, the stage of the first one looks true at the stage of the second one,
and is smaller. -/
lemma isStage_entry (hk : k < lh (C m)) (hjk : j < k) :
    IsStage C (π₁ (znth (C m) j)) (π₁ (znth (C m) k)) ∧
      π₁ (znth (C m) j) ≠ π₁ (znth (C m) k) := by
  obtain ⟨h₁, h₂⟩ := h.coherent m k hk
  have hjk' : j < k + 1 := hjk.trans (lt_add_one k)
  refine ⟨⟨j, h₁ ▸ hjk', by rw [h₂ j hjk']⟩, fun he ↦ ?_⟩
  have h₃ := (h.coherent m j (hjk.trans hk)).1
  rw [he, h₁] at h₃
  exact hjk.ne' (by simpa using h₃)

/-- At a stage `m > 0`, at least two stages look true: `0` and `m`. -/
lemma exists_lh_eq (hm : 0 < m) : ∃ l, lh (C m) = l + 1 + 1 := by
  obtain ⟨l, hl⟩ := eq_succ_of_pos (h.pos m)
  rcases eq_zero_or_pos l with rfl | hl0
  · exact absurd ((h.zero m).symm.trans (h.last m 0 hl)) hm.ne
  · obtain ⟨l, rfl⟩ := eq_succ_of_pos hl0
    exact ⟨l, hl⟩

/-- The stage before `m` in `C m` looks true at `m` and is smaller. All stages `t ≠ m` that look
true at `m` also look true at this stage. -/
lemma isStage_pred (hl : lh (C m) = l + 1 + 1) : IsStage C (π₁ (znth (C m) l)) m ∧
    π₁ (znth (C m) l) < m ∧ lh (C (π₁ (znth (C m) l))) = l + 1 ∧
    ∀ t, IsStage C t m → t ≠ m → IsStage C t (π₁ (znth (C m) l)) := by
  have hl₁ : l + 1 < lh (C m) := hl ▸ lt_add_one _
  have hl₀ : l < lh (C m) := (lt_add_one l).trans hl₁
  obtain ⟨h₁, h₂⟩ := h.coherent m l hl₀
  refine ⟨⟨l, hl₀, rfl⟩, h.lt m l hl₁, h₁, ?_⟩
  rintro _ ⟨j, hj, rfl⟩ hne
  have hj' : j < l + 1 := (lt_succ_iff_le.1 (hl ▸ hj)).lt_of_ne fun he ↦ hne <| by
    rw [he]
    exact h.last m _ hl
  exact ⟨j, h₁ ▸ hj', by rw [h₂ j hj']⟩

end IsLevel

/-! ### The next level -/

section Next

variable [ACA₀ 𝔐] {E : 𝔐.N → 𝔐.N → Prop} {C C' : 𝔐.N → 𝔐.N} {j m t : 𝔐.N}

/-- The next level of a level is a level. Moreover, the stages of `C' m` are stages of `C m`, and
the entry number `j + 1` of `C' m` tells whether `j` is enumerated by `C m`. The three claims are
proved together by induction on `m`, using the claims for the stage before `m` in `C m`. The
hypothesis `hE` says that a string enumerates all numbers that its initial segments enumerate. -/
private lemma IsNextLevel.aux (h : IsNextLevel E C C') (hC : IsLevel C)
    (hE : ∀ t m p, IsStage C t m → E (C t) p → E (C m) p)
    (hCd : Model.DefinableFn (k := 1) fun v ↦ C (v 0))
    (hCd' : Model.DefinableFn (k := 1) fun v ↦ C' (v 0)) (hEd : 𝔐.DefinableRel .arith E) (m : 𝔐.N) :
    (Seq (C' m) ∧ 0 < lh (C' m) ∧ π₁ (znth (C' m) 0) = 0 ∧
      (∀ l, lh (C' m) = l + 1 → π₁ (znth (C' m) l) = m) ∧
      (∀ j, j + 1 < lh (C' m) → π₁ (znth (C' m) j) < m) ∧
      ∀ j < lh (C' m), lh (C' (π₁ (znth (C' m) j))) = j + 1 ∧
        ∀ k < j + 1, znth (C' (π₁ (znth (C' m) j))) k = znth (C' m) k) ∧
    (∀ j < lh (C' m), IsStage C (π₁ (znth (C' m) j)) m) ∧
    ∀ j, j + 1 < lh (C' m) → (π₂ (znth (C' m) (j + 1)) = 1 ∧ E (C m) j ∨
      π₂ (znth (C' m) (j + 1)) = 0 ∧ ¬E (C m) j) := by
  refine ACA₀.strong_induction (P := fun m ↦
    (Seq (C' m) ∧ 0 < lh (C' m) ∧ π₁ (znth (C' m) 0) = 0 ∧
      (∀ l, lh (C' m) = l + 1 → π₁ (znth (C' m) l) = m) ∧
      (∀ j, j + 1 < lh (C' m) → π₁ (znth (C' m) j) < m) ∧
      ∀ j < lh (C' m), lh (C' (π₁ (znth (C' m) j))) = j + 1 ∧
        ∀ k < j + 1, znth (C' (π₁ (znth (C' m) j))) k = znth (C' m) k) ∧
    (∀ j < lh (C' m), IsStage C (π₁ (znth (C' m) j)) m) ∧
    ∀ j, j + 1 < lh (C' m) → (π₂ (znth (C' m) (j + 1)) = 1 ∧ E (C m) j ∨
      π₂ (znth (C' m) (j + 1)) = 0 ∧ ¬E (C m) j)) (fun m ih ↦ ?_) m
    (by unfold IsStage; rm_definability)
  rcases eq_zero_or_pos m with rfl | hm
  · obtain ⟨hs, hl, h0⟩ := h.zero
    have hz {j : 𝔐.N} (hj : j < lh (C' 0)) : j = 0 := by simpa [hl] using hj
    refine ⟨⟨hs, by simp [hl], h0, fun l hl' ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩, fun j hj ↦ ?_,
      fun j hj ↦ ?_⟩
    · have hl0 : l = 0 := hz (hl' ▸ lt_add_one l)
      rwa [hl0]
    · exact absurd (hl ▸ hj) (by simp)
    · obtain rfl := hz hj
      rw [h0]
      exact ⟨by simpa using hl, fun _ _ ↦ rfl⟩
    · rw [hz hj, h0]
      exact hC.refl 0
    · exact absurd (hl ▸ hj) (by simp)
  obtain ⟨l, hl⟩ := hC.exists_lh_eq hm
  obtain ⟨hpm, hplt, -, -⟩ := hC.isStage_pred hl
  obtain ⟨i, hi, ⟨hmin, -⟩, hs, hl', hag, hlast, hbit⟩ := h.step m l hl
  obtain ⟨⟨-, -, hp0, hplast, hplt', hpcoh⟩, hpst, hpbit⟩ := ih _ hplt
  set p := π₁ (znth (C m) l)
  -- the entries up to number `i` are the ones of the stage `p`, and the last entry is for `m`
  have hcases {j : 𝔐.N} (hj : j < lh (C' m)) : j < i + 1 ∨ j = i + 1 :=
    (lt_succ_iff_le.1 (hl' ▸ hj)).lt_or_eq
  have hlt {j : 𝔐.N} (hj : j < i + 1) : j < lh (C' p) := (lt_succ_iff_le.1 hj).trans_lt hi
  have hltm {j : 𝔐.N} (hj : j < i + 1) : π₁ (znth (C' m) j) < m := by
    rw [hag j hj]
    exact (hC.le (hpst j (hlt hj))).trans_lt hplt
  refine ⟨⟨hs, by simp [hl'], by rw [hag 0 (by simp), hp0], fun l hl'' ↦ ?_, fun j hj ↦ ?_,
    fun j hj ↦ ?_⟩, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · obtain rfl : l = i + 1 := by simpa using hl''.symm.trans hl'
    exact hlast
  · exact hltm (by simpa [hl'] using hj)
  · rcases hcases hj with hj | rfl
    · rw [hag j hj]
      obtain ⟨h₁, h₂⟩ := hpcoh j (hlt hj)
      exact ⟨h₁, fun k hk ↦ (h₂ k hk).trans
        (hag k ((lt_succ_iff_le.1 hk).trans_lt hj)).symm⟩
    · rw [hlast]
      exact ⟨hl', fun _ _ ↦ rfl⟩
  · rcases hcases hj with hj | rfl
    · rw [hag j hj]
      exact hC.trans (hpst j (hlt hj)) hpm
    · rw [hlast]
      exact hC.refl m
  · rcases hcases hj with hj | hj
    · have hji : j < i := by simpa using hj
      rw [hag _ hj]
      exact (hpbit j (hlt hj)).imp (fun ⟨h₁, h₂⟩ ↦ ⟨h₁, hE p m j hpm h₂⟩)
        fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun h₃ ↦ h₂ (hmin j hji h₃)⟩
    · obtain rfl : j = i := by simpa using hj
      exact hbit

namespace IsNextLevel

variable (h : IsNextLevel E C C') (hC : IsLevel C)
  (hE : ∀ t m p, IsStage C t m → E (C t) p → E (C m) p)
  (hCd : Model.DefinableFn (k := 1) fun v ↦ C (v 0))
  (hCd' : Model.DefinableFn (k := 1) fun v ↦ C' (v 0)) (hEd : 𝔐.DefinableRel .arith E)
include h hC hE hCd hCd' hEd

/-- The next level of a level is a level. -/
theorem isLevel : IsLevel C' where
  seq m := (h.aux hC hE hCd hCd' hEd m).1.1
  pos m := (h.aux hC hE hCd hCd' hEd m).1.2.1
  zero m := (h.aux hC hE hCd hCd' hEd m).1.2.2.1
  last m := (h.aux hC hE hCd hCd' hEd m).1.2.2.2.1
  lt m := (h.aux hC hE hCd hCd' hEd m).1.2.2.2.2.1
  coherent m := (h.aux hC hE hCd hCd' hEd m).1.2.2.2.2.2

/-- A stage that looks true at `m` in the next level also looks true at `m` in the level itself. -/
theorem isStage (ht : IsStage C' t m) : IsStage C t m := by
  obtain ⟨j, hj, rfl⟩ := ht
  exact (h.aux hC hE hCd hCd' hEd m).2.1 j hj

/-- The entry number `j + 1` of `C' m` tells whether `j` is enumerated by `C m`: its bit is `1` if
it is, and `0` otherwise. -/
theorem bit (hj : j + 1 < lh (C' m)) : π₂ (znth (C' m) (j + 1)) = 1 ∧ E (C m) j ∨
    π₂ (znth (C' m) (j + 1)) = 0 ∧ ¬E (C m) j := (h.aux hC hE hCd hCd' hEd m).2.2 j hj

end IsNextLevel

/-! ### From a level to the next one by an ordering `ω^Y` -/

section Descent

open Classical in
/-- The place in `σ = C' m` of the stage that gives the entry number `j` of the element of `ω^Y` for
`m` (`IsPowSeq`). If `σ` has an entry number `j + 1`, that is, a guess about `j`, then the place is
`j + 1` if the guess is that `j` is enumerated, and `j` if not. For larger `j`, it is the last place
of `σ`. -/
noncomputable def place (σ j : 𝔐.N) : 𝔐.N :=
  if j + 1 < lh σ then if π₂ (znth σ (j + 1)) = 1 then j + 1 else j else lh σ - 1

/-- `place σ j = j + 1` if the guess of `σ` about `j` is "yes". -/
private lemma place_of_one {σ j : 𝔐.N} (hj : j + 1 < lh σ) :
    π₂ (znth σ (j + 1)) = 1 → place σ j = j + 1 := fun h ↦ by simp [place, hj, h]

/-- `place σ j = j` if the guess of `σ` about `j` is "no". -/
private lemma place_of_ne {σ j : 𝔐.N} (hj : j + 1 < lh σ) :
    π₂ (znth σ (j + 1)) ≠ 1 → place σ j = j := fun h ↦ by simp [place, hj, h]

/-- `place σ j` is the last place of `σ` if `σ` has no guess about `j`. -/
private lemma place_of_le {σ j l : 𝔐.N} (hl : lh σ = l + 1) (hj : l ≤ j) : place σ j = l := by
  have : ¬j + 1 < lh σ := by simpa [hl] using hj
  simp [place, hl, hj]

/-- `τ` is the element of `ω^Y` for the stage `m`, if `g t` is the element of `Y` for the stage `t`.
Its length is the one of `C' m` plus `1`, and its entry number `j` is `g t` for the stage `t` at
`place (C' m) j` in `C' m`. -/
def IsPowSeq (C' g : 𝔐.N → 𝔐.N) (m τ : 𝔐.N) : Prop :=
  Seq τ ∧ lh τ = lh (C' m) + 1 ∧
    ∀ j < lh (C' m) + 1, znth τ j = g (π₁ (znth (C' m) (place (C' m) j)))

/-- `place (C' m) j` is a place of `C' m`. -/
lemma place_lt (h' : IsLevel C') (m j : 𝔐.N) : place (C' m) j < lh (C' m) := by
  obtain ⟨l, hl⟩ := eq_succ_of_pos (h'.pos m)
  rcases lt_or_ge j l with hj | hj
  · have hj' : j + 1 < lh (C' m) := by rw [hl]; gcongr
    by_cases hb : π₂ (znth (C' m) (j + 1)) = 1
    · exact (place_of_one hj' hb).trans_lt hj'
    · exact (place_of_ne hj' hb).trans_lt ((lt_add_one j).trans hj')
  · rw [place_of_le hl hj, hl]
    exact lt_add_one l

/-- `place (C' m) j` does not decrease when `j` grows. -/
private lemma place_mono (h' : IsLevel C') (m : 𝔐.N) {i j : 𝔐.N} (hij : i < j) :
    place (C' m) i ≤ place (C' m) j := by
  obtain ⟨l, hl⟩ := eq_succ_of_pos (h'.pos m)
  rcases lt_or_ge j l with hj | hj
  · have hj' : j + 1 < lh (C' m) := by rw [hl]; gcongr
    have hi' : i + 1 < lh (C' m) := (add_lt_add_left hij 1).trans hj'
    have h₁ : place (C' m) i ≤ i + 1 := by
      by_cases hb : π₂ (znth (C' m) (i + 1)) = 1
      · exact (place_of_one hi' hb).le
      · exact (place_of_ne hi' hb).trans_le (lt_add_one i).le
    have h₂ : j ≤ place (C' m) j := by
      by_cases hb : π₂ (znth (C' m) (j + 1)) = 1
      · exact (lt_add_one j).le.trans (place_of_one hj' hb).ge
      · exact (place_of_ne hj' hb).ge
    exact h₁.trans ((succ_le_iff_lt.2 hij).trans h₂)
  · rw [place_of_le hl hj, ← lt_succ_iff_le, ← hl]
    exact place_lt h' m i

variable {Y : Set 𝔐.N} {g : 𝔐.N → 𝔐.N} {τ : 𝔐.N}

/-- The sequence for a stage `m` (`IsPowSeq`) is an element of `ω^Y`, that is, non-increasing, if
`g` maps the stages to elements of `Y`, and `g m < g t` whenever `t ≠ m` looks true at `m`. -/
theorem IsPowSeq.isCantorSeq (hτ : IsPowSeq C' g m τ) (h' : IsLevel C') (hg : ∀ m, g m ∈ field Y)
    (hlt : ∀ t m, IsStage C' t m → t ≠ m → OrdLT Y (g m) (g t)) : IsCantorSeq Y τ := by
  obtain ⟨hs, hl, hv⟩ := hτ
  refine ⟨hs, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
  · rw [hv i (hl ▸ hi)]
    exact hg _
  · rw [hv i (hl ▸ hi), hv j (hl ▸ hj.trans hi)]
    rcases (place_mono h' m hj).lt_or_eq with hlt' | heq
    · obtain ⟨h₁, h₂⟩ := h'.isStage_entry (place_lt h' m i) hlt'
      exact (hlt _ _ h₁ h₂).mem
    · rw [heq]
      exact hg _

/-- **One step of the descent**: let `t` be the stage before `m` in `C m`. Then the element `σ` of
`ω^Y` for `m` is lexicographically below the element `τ` for `t`.

Proof: let `i` be the place after which `C' t` is cut to obtain `C' m`. Then `σ` and `τ` agree
before place `i`, and the entry of `τ` at place `i` is `g tᵢ` for the stage `tᵢ` number `i` of
`C' t`. If `i` is enumerated by `C m`, then the entry of `σ` at place `i` is `g m < g tᵢ`. If not,
then nothing was cut off, so `tᵢ = t`. Then `σ` and `τ` agree also at place `i`, and at place
`i + 1` the entries are `g m < g t`. -/
private lemma IsNextLevel.seqLT_pred (h : IsNextLevel E C C') (hC : IsLevel C)
    (hE : ∀ t m p, IsStage C t m → E (C t) p → E (C m) p)
    (hCd : Model.DefinableFn (k := 1) fun v ↦ C (v 0))
    (hCd' : Model.DefinableFn (k := 1) fun v ↦ C' (v 0)) (hEd : 𝔐.DefinableRel .arith E)
    (hlt : ∀ t m, IsStage C' t m → t ≠ m → OrdLT Y (g m) (g t)) {l σ : 𝔐.N}
    (hl : lh (C m) = l + 1 + 1) (hσ : IsPowSeq C' g m σ) :
    IsPowSeq C' g (π₁ (znth (C m) l)) τ → SeqLT (OrdLT Y) σ τ := by
  intro hτ
  have h' := h.isLevel hC hE hCd hCd' hEd
  obtain ⟨i, hi, ⟨-, hor⟩, -, hl', hag, hlast, hb⟩ := h.step m l hl
  set t := π₁ (znth (C m) l)
  have h01 : i + 1 < lh (C' m) := hl' ▸ lt_add_one _
  have hgt : OrdLT Y (g m) (g (π₁ (znth (C' t) i))) := by
    have := h'.isStage_entry h01 (lt_add_one i)
    rw [hlast, hag i (lt_add_one i)] at this
    exact hlt _ _ this.1 this.2
  -- before the place `i`, the two sequences agree
  have hbefore {j : 𝔐.N} (hj : j < i) : znth σ j = znth τ j := by
    have hj₁ : j + 1 < i + 1 := by gcongr
    have hjt : j + 1 < lh (C' t) := (lt_succ_iff_le.1 hj₁).trans_lt hi
    have hjm : j + 1 < lh (C' m) := hj₁.trans h01
    rw [hσ.2.2 j ((lt_add_one j).trans (hjm.trans (lt_add_one _))),
      hτ.2.2 j ((lt_add_one j).trans (hjt.trans (lt_add_one _)))]
    by_cases hb₁ : π₂ (znth (C' t) (j + 1)) = 1
    · rw [place_of_one hjt hb₁, place_of_one hjm (by rwa [hag _ hj₁]), hag _ hj₁]
    · rw [place_of_ne hjt hb₁, place_of_ne hjm (by rwa [hag _ hj₁]),
        hag _ (hj.trans (lt_add_one i))]
  -- at the place `i`, the sequence for `t` has the element for the stage number `i`
  have hτi : znth τ i = g (π₁ (znth (C' t) i)) := by
    rw [hτ.2.2 i (hi.trans (lt_add_one _))]
    by_cases hit : i + 1 = lh (C' t)
    · rw [place_of_le hit.symm le_rfl]
    · have hit' : i + 1 < lh (C' t) := (succ_le_iff_lt.2 hi).lt_of_ne hit
      rw [place_of_ne hit' fun hb₁ ↦ ?_]
      have hbit := h.bit hC hE hCd hCd' hEd hit'
      refine (hor.resolve_left hit).2 ((hbit.resolve_right fun h0 ↦ ?_).2)
      exact zero_ne_one (h0.1.symm.trans hb₁)
  have hil : i < lh τ := hτ.2.1 ▸ hi.trans (lt_add_one _)
  have hiσ : i + 1 < lh σ := hσ.2.1 ▸ h01.trans (lt_add_one _)
  rcases hb with ⟨hb₁, -⟩ | ⟨hb₀, hE₀⟩
  · -- `i` is enumerated by `C m`: the sequences differ at the place `i`
    refine .inr ⟨i, (lt_add_one i).trans hiσ, hil, fun j hj ↦ hbefore hj, ?_⟩
    rw [hτi, hσ.2.2 i (hσ.2.1 ▸ (lt_add_one i).trans hiσ), place_of_one h01 hb₁, hlast]
    exact hgt
  · -- `i` is not enumerated by `C m`: the sequences differ at the place `i + 1`
    have hit : i + 1 = lh (C' t) := hor.resolve_right fun h ↦ hE₀ h.1
    refine .inr ⟨i + 1, hiσ, hτ.2.1 ▸ hit ▸ lt_add_one _, fun j hj ↦ ?_, ?_⟩
    · rcases (lt_succ_iff_le.1 hj).lt_or_eq with hj | rfl
      · exact hbefore hj
      · rw [hτi, hσ.2.2 j (hσ.2.1 ▸ (lt_add_one j).trans hiσ),
          place_of_ne h01 (by simp [hb₀]), hag j (lt_add_one j)]
    · rw [hσ.2.2 _ (hσ.2.1 ▸ hiσ), place_of_le hl' le_rfl, hlast,
        hτ.2.2 _ (hit ▸ lt_add_one _), place_of_le hit.symm (lt_add_one i).le]
      exact hgt

/-- **Descent**: let `g` map the stages to elements of `Y` such that `g m < g t` if `t ≠ m` looks
true at `m` in the next level `C'`. Then the sequences `f m` with `IsPowSeq C' g m (f m)` have the
same property for the level `C` and the ordering `ω^Y`. This follows from the step from `m` to the
stage before it in `C m` (`IsNextLevel.seqLT_pred`) by induction on `m`. -/
theorem IsNextLevel.ordLT_of_isPowSeq (h : IsNextLevel E C C') (hC : IsLevel C)
    (hE : ∀ t m p, IsStage C t m → E (C t) p → E (C m) p)
    (hCd : Model.DefinableFn (k := 1) fun v ↦ C (v 0))
    (hCd' : Model.DefinableFn (k := 1) fun v ↦ C' (v 0)) (hEd : 𝔐.DefinableRel .arith E)
    (hYs : Y ∈ 𝔐.sets) (hY : LO Y) (hg : ∀ m, g m ∈ field Y)
    (hlt : ∀ t m, IsStage C' t m → t ≠ m → OrdLT Y (g m) (g t)) {f : 𝔐.N → 𝔐.N}
    (hfd : Model.DefinableFn (k := 1) fun v ↦ f (v 0)) (hf : ∀ m, IsPowSeq C' g m (f m))
    (ht : IsStage C t m) (hne : t ≠ m) : OrdLT (omegaPow Y) (f m) (f t) := by
  have h' := h.isLevel hC hE hCd hCd' hEd
  have hYs' := RCA₀.omegaPow_mem hYs
  refine ACA₀.strong_induction (P := fun m ↦ ∀ t, IsStage C t m → t ≠ m →
    OrdLT (omegaPow Y) (f m) (f t)) (fun m ih t ht hne ↦ ?_) m
    (by unfold IsStage OrdLT; rm_definability) t ht hne
  obtain ⟨l, hl⟩ := hC.exists_lh_eq (zero_le.trans_lt (hC.lt_of_ne ht hne).1)
  obtain ⟨-, hp, -, hpred⟩ := hC.isStage_pred hl
  have hstep := ordLT_omegaPow.2 ⟨(hf m).isCantorSeq h' hg hlt, (hf _).isCantorSeq h' hg hlt,
    h.seqLT_pred hC hE hCd hCd' hEd hlt hl (hf m) (hf _)⟩
  by_cases htp : t = π₁ (znth (C m) l)
  · rwa [htp]
  · exact hY.omegaPow.ordLT_trans hstep (ih _ hp t (hpred t ht hne) htp)

end Descent

end Next

end ReverseMath
