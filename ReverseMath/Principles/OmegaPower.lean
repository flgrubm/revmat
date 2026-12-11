module

public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.Lexicographic
public import ReverseMath.Principles.Ordering

/-!
# The ordering `ω^X`

For a linear ordering `X`, the ordering `ω^X` consists of the finite non-increasing sequences
`⟨x₀, x₁, …⟩`, `x₀ ≥_X x₁ ≥_X ⋯`, of elements of `X`, ordered lexicographically: a sequence is below
its proper extensions, and otherwise the first place where two sequences differ decides. If `X` is
an ordinal, then the sequence stands for the ordinal `ω^x₀ + ω^x₁ + ⋯` in Cantor normal form, and
`ω^X` is the ordinal power.

For example, let `X` have the two elements `0 < 1`. A sequence of `m` ones followed by `n` zeros
stands for the ordinal `ω · m + n`, since `ω^1 = ω` and `ω^0 = 1`. So `ω^X` is the ordinal `ω²`:

`⟨⟩ < ⟨0⟩ < ⟨0, 0⟩ < ⋯ < ⟨1⟩ < ⟨1, 0⟩ < ⟨1, 0, 0⟩ < ⋯ < ⟨1, 1⟩ < ⟨1, 1, 0⟩ < ⋯`.

Sequences that increase have to be excluded, because `⟨1⟩ > ⟨0, 1⟩ > ⟨0, 0, 1⟩ > ⋯` descends.

[`ACA₀`](##ReverseMath.ACA₀) proves that `ω^X` is a well-ordering if `X` is one. Over
[`RCA₀`](##ReverseMath.RCA₀), this statement is equivalent to `ACA`
([`Principles.OmegaPowerReversal`](##ReverseMath.Principles.OmegaPowerReversal)).

## Main definitions

* `Model.IsCantorSeq X σ`: `σ` is a finite non-increasing sequence of elements of `X`.
* `Model.omegaPow X`: the ordering `ω^X`.
* `OmegaPowWO`: the statement that `ω^X` is a well-ordering for every well-ordering `X`.

## Main results

* `Model.LO.omegaPow`: `ω^X` is a linear ordering if `X` is one.
* `RCA₀.omegaPow_mem`: `RCA₀` proves that `ω^X` exists.
* `ACA₀.wo_omegaPow`: in `ACA₀`, `ω^X` is a well-ordering if `X` is one.

## Implementation notes

Let `X` be a well-ordering and `Y` a nonempty set of elements of `ω^X`. The proof in `ACA₀` finds a
least element of `Y`.

**The greedy choice.** The first entry is the least first entry of a sequence in `Y`, the second is
the least second entry of the sequences in `Y` with this first entry, and so on. For example, let
`Y` consist of `⟨1, 1⟩`, `⟨1, 0, 0⟩` and `⟨1, 0, 0, 0⟩`, with `X` as above. The greedy choice gives
`1, 0, 0, 0`, the entries of `σ = ⟨1, 0, 0, 0⟩`. The least element of `Y` is the shortest initial
segment of `σ` in `Y`, here `⟨1, 0, 0⟩`.

**Why the choice stops.** For an infinite `Y`, each new entry may come from another, longer
sequence. So it must be shown that all entries of a single `σ ∈ Y` are greedy. Let `x` be the least
entry that the greedy choice can ever produce, as entry number `n` of a sequence `σ ∈ Y`. The later
entries of `σ` are `≤ x`, because `σ` does not increase. A greedy entry at such a place is at most
the entry of `σ`, and at least `x` by the choice of `x`. So the later entries of `σ` are equal to
`x` and greedy as well.

The proof in [MarconeMontalban2011], Theorem 3.1, starts with a descending sequence in `ω^X`
instead, and computes one in `X` from its Turing jump.

## See also

* [`Principles.Ordering`](##ReverseMath.Principles.Ordering): countable orderings.
* [`Principles.Lexicographic`](##ReverseMath.Principles.Lexicographic): the lexicographic ordering.

## References

* [Hirst1994]
* [MarconeMontalban2011]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X : Set 𝔐.N} {σ τ : 𝔐.N}

/-- `σ` is a finite sequence `⟨x₀, x₁, …⟩` of elements of `X` with `x₀ ≥_X x₁ ≥_X ⋯`. It stands for
the ordinal `ω^x₀ + ω^x₁ + ⋯` in Cantor normal form. -/
structure IsCantorSeq (X : Set 𝔐.N) (σ : 𝔐.N) : Prop where
  /-- `σ` is a finite sequence. -/
  seq : Seq σ
  /-- The entries of `σ` are elements of `X`. -/
  mem_field : ∀ i < lh σ, znth σ i ∈ field X
  /-- The entries of `σ` do not increase. -/
  antitone : ∀ i < lh σ, ∀ j < i, ⟪znth σ i, znth σ j⟫ ∈ X

/-- `IsCantorSeq` as a conjunction, for definability. -/
lemma isCantorSeq_iff : IsCantorSeq X σ ↔ Seq σ ∧ (∀ i < lh σ, znth σ i ∈ field X) ∧
    ∀ i < lh σ, ∀ j < i, ⟪znth σ i, znth σ j⟫ ∈ X :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- The ordering `ω^X` of the finite non-increasing sequences of elements of `X`, as a set of pairs:
`⟪σ, τ⟫ ∈ ω^X` iff `σ` and `τ` are such sequences, and `σ = τ` or `σ` is lexicographically below
`τ`. -/
def omegaPow (X : Set 𝔐.N) : Set 𝔐.N := ordOf (IsCantorSeq X) (SeqLT (OrdLT X))

/-- The elements of `ω^X` are the finite non-increasing sequences of elements of `X`. -/
lemma mem_field_omegaPow : σ ∈ field (omegaPow X) ↔ IsCantorSeq X σ := mem_field_ordOf

/-- No sequence is below itself in the lexicographic ordering for `<_X`. -/
private lemma seqLT_ordLT_irrefl (σ : 𝔐.N) : ¬SeqLT (OrdLT X) σ σ :=
  SeqLT.irrefl (fun _ h ↦ h.ne rfl) σ

/-- The strict ordering of `ω^X` is the lexicographic ordering. -/
lemma ordLT_omegaPow : OrdLT (omegaPow X) σ τ ↔
    IsCantorSeq X σ ∧ IsCantorSeq X τ ∧ SeqLT (OrdLT X) σ τ := ordLT_ordOf seqLT_ordLT_irrefl

/-- If `X` is a linear ordering, then so is `ω^X`. -/
theorem LO.omegaPow (hX : LO X) : LO (omegaPow X) :=
  lo_ordOf seqLT_ordLT_irrefl
    (fun _ _ _ h h' ↦ h.trans (fun _ _ _ h h' ↦ hX.ordLT_trans h h') h')
    fun _ _ hσ hτ ↦ SeqLT.total (fun _ _ hx hy hne ↦
      (hX.total hx hy).imp (fun h ↦ ⟨h, hne⟩) fun h ↦ ⟨h, hne.symm⟩)
      hσ.seq hτ.seq hσ.mem_field hτ.mem_field

/-- If the sequence `π⌢z`, that is, `π` followed by the entry `z`, is an element of `ω^X`, then so
is `π`, and `π` is below `π⌢z`. -/
lemma IsCantorSeq.ordLT_of_seqCons {π z : 𝔐.N} (h : IsCantorSeq X (π ⁀' z)) (hπ : Seq π) :
    OrdLT (omegaPow X) π (π ⁀' z) := by
  have hlt : lh π < lh (π ⁀' z) := by simp [hπ.lh_seqCons]
  have hi {i : 𝔐.N} (hi : i < lh π) : znth (π ⁀' z) i = znth π i := hπ.znth_seqCons_of_lt hi
  refine ordLT_omegaPow.2 ⟨⟨hπ, fun i h' ↦ ?_, fun i h' j hj ↦ ?_⟩, h,
    .inl ⟨hlt, fun i h' ↦ (hi h').symm⟩⟩
  · rw [← hi h']
    exact h.mem_field i (h'.trans hlt)
  · rw [← hi h', ← hi (hj.trans h')]
    exact h.antitone i (h'.trans hlt) j hj

end Model

open Model

/-- In `RCA₀`, `ω^X` is a set of the model if `X` is. -/
theorem RCA₀.omegaPow_mem {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) :
    omegaPow X ∈ 𝔐.sets := by
  unfold omegaPow ordOf SeqLT OrdLT
  simp only [isCantorSeq_iff, mem_field]
  exact RCA₀.setOf_mem

/-- The statement that `ω^X` is a well-ordering for every well-ordering `X` of the model. -/
def OmegaPowWO (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ X ∈ 𝔐.sets, WO X → WO (omegaPow X)

/-! ### `ACA₀` proves that `ω^X` is a well-ordering -/

section Least

variable {𝔐 : Model.{u}} {X Y : Set 𝔐.N} {σ τ i : 𝔐.N}

/-- The first `i` entries of `σ ∈ Y` are chosen greedily: each of them is `X`-least among the
entries at the same place of the sequences in `Y` that agree with `σ` before that place. -/
private def Greedy [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (X Y : Set 𝔐.N) (σ i : 𝔐.N) : Prop :=
  ∀ j < i, ∀ τ ∈ Y, j < lh τ → (∀ k < j, znth τ k = znth σ k) → ⟪znth σ j, znth τ j⟫ ∈ X

variable [ACA₀ 𝔐]

/-- The greedy choice of one more entry: if `σ ∈ Y` is greedy up to `i` and some sequence in `Y` has
an entry at `i` and agrees with `σ` before `i`, then such a sequence can be chosen that is greedy up
to `i + 1`. -/
private lemma Greedy.exists_extend (hX : X ∈ 𝔐.sets) (hwo : WO X) (hY : Y ∈ 𝔐.sets)
    (hYX : ∀ τ ∈ Y, IsCantorSeq X τ) (h : Greedy X Y σ i)
    (hτ : ∃ τ ∈ Y, i < lh τ ∧ ∀ k < i, znth τ k = znth σ k) :
    ∃ τ ∈ Y, i < lh τ ∧ (∀ k < i, znth τ k = znth σ k) ∧ Greedy X Y τ (i + 1) := by
  let Z : Set 𝔐.N := {x | ∃ τ, τ ∈ Y ∧ i < lh τ ∧ (∀ k < i, znth τ k = znth σ k) ∧ x = znth τ i}
  have hZ : Z ∈ 𝔐.sets := ACA₀.setOf_mem
  obtain ⟨τ₀, hτ₀, hi₀, hag₀⟩ := hτ
  obtain ⟨_, ⟨τ, hτ, hi, hag, rfl⟩, hmin⟩ := RCA₀.exists_least hX hwo hZ
    (by rintro _ ⟨τ, hτ, hi, -, rfl⟩; exact (hYX τ hτ).mem_field i hi)
    ⟨_, τ₀, hτ₀, hi₀, hag₀, rfl⟩
  refine ⟨τ, hτ, hi, hag, fun j hj ρ hρ hjρ hagρ ↦ ?_⟩
  rcases (lt_succ_iff_le.1 hj).lt_or_eq with hj | rfl
  · rw [hag j hj]
    exact h j hj ρ hρ hjρ fun k hk ↦ (hagρ k hk).trans (hag k (hk.trans hj))
  · exact hmin _ ⟨ρ, hρ, hjρ, fun k hk ↦ (hagρ k hk).trans (hag k hk), rfl⟩

/-- Some `σ ∈ Y` is greedy in all its entries. Choose entries greedily, and let `x` be the `X`-least
entry that can ever be chosen, at the place `n` of the sequence `σ`. The entries of `σ` after `n`
are `≤_X x`, since `σ` does not increase, and a greedy choice at their places is `≥_X x`. So they
are equal to `x` and greedy as well. -/
private lemma exists_greedy_lh (hX : X ∈ 𝔐.sets) (hwo : WO X) (hY : Y ∈ 𝔐.sets)
    (hYX : ∀ τ ∈ Y, IsCantorSeq X τ) (hne : Y.Nonempty) : ∃ σ ∈ Y, Greedy X Y σ (lh σ) := by
  let Z : Set 𝔐.N :=
    {x | ∃ σ, σ ∈ Y ∧ ∃ i, i < lh σ ∧ (∀ j < i + 1, ∀ τ, τ ∈ Y → j < lh τ →
      (∀ k < j, znth τ k = znth σ k) → ⟪znth σ j, znth τ j⟫ ∈ X) ∧ x = znth σ i}
  have hZ : Z ∈ 𝔐.sets := ACA₀.setOf_mem
  obtain ⟨σ₀, hσ₀⟩ := hne
  by_cases hZne : Z.Nonempty
  swap
  · refine ⟨σ₀, hσ₀, fun j hj ↦ ?_⟩
    obtain ⟨τ, hτ, h0, -, hG⟩ := Greedy.exists_extend (σ := σ₀) (i := 0) hX hwo hY hYX
      (fun j hj ↦ absurd hj (by simp))
      ⟨σ₀, hσ₀, zero_le.trans_lt hj, fun k hk ↦ absurd hk (by simp)⟩
    exact absurd ⟨_, τ, hτ, 0, h0, hG, rfl⟩ hZne
  obtain ⟨_, ⟨σ, hσ, n, hn, hG, rfl⟩, hmin⟩ := RCA₀.exists_least hX hwo hZ
    (by rintro _ ⟨σ, hσ, i, hi, -, rfl⟩; exact (hYX σ hσ).mem_field i hi) hZne
  refine ⟨σ, hσ, ?_⟩
  -- `σ` is greedy up to `i`, for every `i ≤ lh σ`
  have key (i : 𝔐.N) : i ≤ lh σ → Greedy X Y σ i := by
    refine ACA₀.induction (P := fun i ↦ i ≤ lh σ → ∀ j < i, ∀ τ, τ ∈ Y → j < lh τ →
      (∀ k < j, znth τ k = znth σ k) → ⟪znth σ j, znth τ j⟫ ∈ X)
      (fun _ j hj ↦ absurd hj (by simp)) (fun i ih hi ↦ ?_) i
    have hilt : i < lh σ := succ_le_iff_lt.1 hi
    rcases le_or_gt i n with hin | hin
    · exact fun j hj ↦ hG j (hj.trans_le (by gcongr))
    obtain ⟨τ, hτ, hiτ, hagτ, hGτ⟩ := Greedy.exists_extend hX hwo hY hYX (ih hilt.le)
      ⟨σ, hσ, hilt, fun _ _ ↦ rfl⟩
    intro j hj ρ hρ hjρ hagρ
    rcases (lt_succ_iff_le.1 hj).lt_or_eq with hj | rfl
    · exact ih hilt.le j hj ρ hρ hjρ hagρ
    · have h₁ : ⟪znth σ j, znth σ n⟫ ∈ X := (hYX σ hσ).antitone j hilt n hin
      have h₂ : ⟪znth σ n, znth τ j⟫ ∈ X := hmin _ ⟨τ, hτ, j, hiτ, hGτ, rfl⟩
      have h₃ : ⟪znth τ j, znth ρ j⟫ ∈ X :=
        hGτ j (lt_add_one j) ρ hρ hjρ fun k hk ↦ (hagρ k hk).trans (hagτ k hk).symm
      exact hwo.lo.trans (hwo.lo.trans h₁ h₂) h₃
  exact key _ le_rfl

/-- **`ACA₀` proves that `ω^X` is a well-ordering if `X` is one** ([MarconeMontalban2011], Corollary
3.2). Every nonempty set `Y` of elements of `ω^X` has a least element: take `σ ∈ Y` whose entries
are chosen greedily (`exists_greedy_lh`), and the shortest initial segment of `σ` in `Y`. -/
theorem ACA₀.wo_omegaPow (hX : X ∈ 𝔐.sets) (hwo : WO X) : WO (omegaPow X) := by
  refine ⟨hwo.lo.omegaPow, RCA₀.wf_of_exists_minimal (RCA₀.omegaPow_mem hX) hwo.lo.omegaPow
    fun Y hY hYX hne ↦ ?_⟩
  obtain ⟨σ, hσ, hG⟩ := exists_greedy_lh hX hwo hY (fun τ hτ ↦ mem_field_omegaPow.1 (hYX hτ)) hne
  -- the shortest `ρ ∈ Y` that is an initial segment of `σ`
  obtain ⟨l, ⟨ρ, hρ, rfl, hl, hag⟩, hmin⟩ := ACA₀.least_number
    (P := fun l ↦ ∃ ρ, ρ ∈ Y ∧ lh ρ = l ∧ l ≤ lh σ ∧ ∀ k < l, znth ρ k = znth σ k)
    ⟨σ, hσ, rfl, le_rfl, fun _ _ ↦ rfl⟩
  refine ⟨ρ, hρ, fun τ hτ hlt ↦ ?_⟩
  obtain ⟨-, -, ⟨h, hagτ⟩ | ⟨i, hi, hiρ, hagτ, hlt⟩⟩ := ordLT_omegaPow.1 hlt
  · exact hmin _ h ⟨τ, hτ, rfl, h.le.trans hl, fun k hk ↦ (hagτ k hk).trans (hag k (hk.trans h))⟩
  · have hle := hG i (hiρ.trans_le hl) τ hτ hi
      fun k hk ↦ (hagτ k hk).trans (hag k (hk.trans hiρ))
    rw [← hag i hiρ] at hle
    exact hlt.ne (hwo.lo.antisymm hlt.mem hle)

end Least

end ReverseMath
