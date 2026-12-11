module

public import ReverseMath.Principles.OmegaPowerReversal

/-!
# Weak well-orderings

A linear ordering `X` is a *weak well-ordering* if no initial segment of `X` embeds in a proper
initial segment of itself ([FreundManca2025], Definition 1.1). An *embedding* is an order-preserving
map, and an *initial segment* contains with each element all smaller ones.

For example, the natural numbers in reverse order, `0 > 1 > 2 > ⋯`, are not a weak well-ordering:
the map `n ↦ n + 1` embeds the whole ordering in the proper initial segment of the elements below
`0`.

The definition restates well-foundedness with embeddings. If `f` embeds an initial segment `I` in a
proper one `J`, then every `x ∈ I` outside `J` starts a descending sequence `x > f x > f (f x) > ⋯`.
So every well-ordering is a weak well-ordering, and [`RCA₀`](##ReverseMath.RCA₀) proves this.
Conversely, a descending sequence `x 0 > x 1 > ⋯` can be shifted by `x n ↦ x (n + 1)`. But this map
is defined only on the elements of the sequence, which need not form an initial segment. To find an
embedding of an initial segment, one needs stronger axioms: the statement that every weak
well-ordering is a well-ordering is equivalent to [`ATR`](##ReverseMath.ATR) over `RCA₀`
([FreundManca2025], Theorem 3.5). This equivalence is not formalized here. This file proves that the
statement implies [`ACA`](##ReverseMath.ACA).

The proof uses the ordering `ω^X` of the finite non-increasing sequences in `X`, ordered
lexicographically ([`Principles.OmegaPower`](##ReverseMath.Principles.OmegaPower)). Over `RCA₀`, a
linear ordering `X` is a well-ordering iff `ω^X` is a weak well-ordering. Now let every weak
well-ordering be a well-ordering. Then `ω^X` is a well-ordering for every well-ordering `X`, and
this implies `ACA` ([`Principles.OmegaPowerReversal`](##ReverseMath.Principles.OmegaPowerReversal)).

## Main definitions

* `Model.IsInitSeg X I`: `I` is an initial segment of `X`.
* `Model.WeakWO X`: `X` is a weak well-ordering.
* `WeakWOImpWO`: the statement that every weak well-ordering is a well-ordering.

## Main results

* `RCA₀.weakWO_of_wo`: a well-ordering is a weak well-ordering.
* `RCA₀.weakWO_omegaPow_iff`: for a linear ordering `X`, `ω^X` is a weak well-ordering iff `X` is a
  well-ordering.
* `RCA₀.weakWO_omegaPow_leSet`: `RCA₀` proves that `ω^ω` is a weak well-ordering.
* `RCA₀.aca_of_weakWOImpWO`: over `RCA₀`, if every weak well-ordering is a well-ordering, then
  `ACA`.

## Implementation notes

Below, `π⌢z` is the sequence `π` followed by the entry `z`.

**If `X` is a well-ordering, then `ω^X` is a weak well-ordering.** Suppose that `f` embeds an
initial segment `I` of `ω^X` in a proper one. Say that `f` *moves `σ` down* if `f σ < σ`. As above,
`f` moves some `σ ∈ I` down. Take a shortest such `σ`. It is not empty, because nothing is below the
empty sequence. So `σ = π⌢z`, and `f` does not move the shorter sequence `π` down. From `π⌢z`, the
proof finds another sequence `ρ⌢y` that `f` moves down, while it does not move `ρ` down, with
`y <_X z`:

1. Since `π ≤ f π < f (π⌢z) < π⌢z`, the sequence `f (π⌢z)` is a proper extension of `π`, and its
   next entry `y` is `<_X z`.
2. The entries of `f (π⌢z)` after `π` are `≤_X y`, because the sequence does not increase. So
   `f (π⌢z)` is below `τ = π⌢y⌢⋯⌢y`, if `τ` has more copies of `y` than `f (π⌢z)` has entries.
3. `τ < π⌢z`, because `y <_X z`. So `f τ < f (π⌢z) < τ`, and `f` moves `τ` down.
4. Take the smallest number of copies of `y` for which `f` moves `π⌢y⌢⋯⌢y` down. It is not `0`,
   because `f` does not move `π` down. Without the last copy of `y`, this sequence is `ρ`.

Repeating this gives smaller and smaller last entries, which contradicts that `X` is a
well-ordering. In `RCA₀`, the proof takes an `X`-minimal last entry `z` with this property (`Drops`)
instead. It exists because the property is `Σ⁰₁`
([`RCA₀.exists_minimal_of_sigma01`](##ReverseMath.RCA₀.exists_minimal_of_sigma01)).

For example, let `X` have the elements `0 < 1 < 2`, and suppose that `f` moves `⟨2, 1⟩` down to
`⟨2, 0, 0⟩`, but does not move `⟨2⟩` down. Here `π = ⟨2⟩`, `z = 1` and `y = 0`. With three copies of
`0`, `f ⟨2, 0, 0, 0⟩ < f ⟨2, 1⟩ = ⟨2, 0, 0⟩ < ⟨2, 0, 0, 0⟩`. So `f` moves `⟨2, 0, 0, 0⟩` down.
The shortest of the sequences `⟨2, 0⟩`, `⟨2, 0, 0⟩` and `⟨2, 0, 0, 0⟩` that `f` moves down has the
last entry `0`. The next step would give an entry `<_X 0`, but there is none. So there is no such
`f`.

**If `X` is not a well-ordering, then `ω^X` is not a weak well-ordering.** Let `x 0 >_X x 1 >_X ⋯`.
Then every linear ordering `L` in the model embeds in `ω^X` below the sequence `⟨x 0⟩`. For
`L = ω^X`, this is an embedding of `ω^X` in a proper initial segment of itself.

The embedding sends an element `n` of `L` to a sequence with the entries number `0, …, n`. All of
them are terms of the sequence `x`. The entry number `i` tells how `i` and `n` are ordered in `L`:

* it is `x (3i + 1)` if `i <_L n`,
* it is `x (3i + 3)` if `n <_L i`,
* it is `x (3i + 2)` otherwise, that is, if `i = n` or `i` is not an element of `L`.

For example, let `L` have the elements `0 <_L 2 <_L 1`:

| element `n` of `L` | entry number `0` | entry number `1` | entry number `2` | sequence |
|---|---|---|---|---|
| `0` | `0 = n` | | | `⟨x 2⟩` |
| `2` | `0 <_L n` | `n <_L 1` | `2 = n` | `⟨x 1, x 6, x 8⟩` |
| `1` | `0 <_L n` | `1 = n` | | `⟨x 1, x 5⟩` |

The sequences are in the same order as the elements of `L`: `⟨x 2⟩ < ⟨x 1, x 6, x 8⟩ < ⟨x 1, x 5⟩`,
because `x 2 <_X x 1` and `x 6 <_X x 5`. In general:

* The indices increase with `i`, so the entries descend, and the sequence is an element of `ω^X`.
  The first index is at least `1`, so the sequence is below `⟨x 0⟩`.
* Let `m <_L n`. At each place, the index for `n` is at most the index for `m`, because every
  `i <_L m` is also `<_L n`, and every `i >_L n` is also `>_L m`. A smaller index means a larger
  entry of `x`. So at the first place where the two sequences differ, the one for `n` has the larger
  entry.
* The two sequences do differ at a place that both have. If `m` is the smaller number, then both
  have an entry number `m`, with the indices `3m + 2` for `m` and `3m + 1` for `n`. If `n` is the
  smaller number, then both have an entry number `n`, with the indices `3n + 3` for `m` and `3n + 2`
  for `n`.

**Comparison with the literature.** [FreundManca2025] proves the first part with ordinal arithmetic
and the pigeonhole principle, and the second one by embedding `ω^X` in a countable dense ordering.

## See also

* [`Principles.OmegaPowerReversal`](##ReverseMath.Principles.OmegaPowerReversal): "`ω^X` is a
  well-ordering for every well-ordering `X`" `↔ ACA`.
* [`Principles.OrderingEmbedding`](##ReverseMath.Principles.OrderingEmbedding): embeddings of
  countable orderings.

## References

* [FreundManca2025]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `I` is an initial segment of the ordering `X`: a subset of the field that contains, with `j`,
every `i <_X j`. -/
def IsInitSeg (X I : Set 𝔐.N) : Prop := I ⊆ field X ∧ ∀ j ∈ I, ∀ i, OrdLT X i j → i ∈ I

/-- `X` is a *weak well-ordering*: a linear ordering such that no initial segment `I` embeds in a
proper initial segment `J` of itself. -/
structure WeakWO (X : Set 𝔐.N) : Prop where
  /-- `X` is a linear ordering. -/
  lo : LO X
  /-- No initial segment `I` embeds in a proper initial segment `J` of itself. -/
  not_embeds : ∀ I ∈ 𝔐.sets, ∀ J ∈ 𝔐.sets, IsInitSeg X I → IsInitSeg X J → J ⊂ I →
    ¬∃ f ∈ 𝔐.funs, (∀ i ∈ I, f i ∈ J) ∧ ∀ i ∈ I, ∀ j ∈ I, OrdLT X i j → OrdLT X (f i) (f j)

/-- The elements below `u`, as an initial segment. -/
lemma LO.isInitSeg_setOf_ordLT {X : Set 𝔐.N} (hX : LO X) (u : 𝔐.N) :
    IsInitSeg X {i | OrdLT X i u} :=
  ⟨fun _ hi ↦ hX.ordLT_left_mem_field hi, fun _ hj _ hi ↦ hX.ordLT_trans hi hj⟩

/-- The field of a linear ordering is an initial segment. -/
lemma LO.isInitSeg_field {X : Set 𝔐.N} (hX : LO X) : IsInitSeg X (field X) :=
  ⟨subset_rfl, fun _ _ _ hi ↦ hX.ordLT_left_mem_field hi⟩

/-- An embedding `f` of an initial segment `I` in a proper initial segment `J` moves some `i ∈ I`
down, `f i <_X i`. Every `i ∈ I` outside `J` is an example: `f i` is in `J`, so it is not above `i`,
since `i` would be in `J` as well. -/
lemma LO.exists_ordLT_of_embeds {X I J : Set 𝔐.N} (hX : LO X) (hI : IsInitSeg X I)
    (hJ : IsInitSeg X J) (hJI : J ⊂ I) {f : 𝔐.N → 𝔐.N} (hf : ∀ i ∈ I, f i ∈ J) :
    ∃ i ∈ I, OrdLT X (f i) i := by
  obtain ⟨i, hi, hiJ⟩ := Set.exists_of_ssubset hJI
  have hne : f i ≠ i := fun h ↦ hiJ (h ▸ hf i hi)
  refine ⟨i, hi, (hX.total (hJ.1 (hf i hi)) (hI.1 hi)).elim (⟨·, hne⟩) fun h ↦ ?_⟩
  exact absurd (hJ.2 _ (hf i hi) i ⟨h, hne.symm⟩) hiJ

end Model

open Model

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : Set 𝔐.N}

/-- **Every well-ordering is a weak well-ordering** ([FreundManca2025], Lemma 1.2). An embedding of
an initial segment in a proper one moves some `x` down, `f x <_X x`. Then it moves `f x` down as
well, since `f (f x) <_X f x`. So there is no least such `x`, and transfinite induction shows that
there is none at all. -/
theorem weakWO_of_wo (hX : X ∈ 𝔐.sets) (hwo : WO X) : WeakWO X := by
  refine ⟨hwo.lo, fun I hI J hJ hIs hJs hJI ⟨f, hf, hfJ, hmono⟩ ↦ ?_⟩
  have := Model.DefinableFn.of_mem_funs hf
  obtain ⟨x, hx, hlt⟩ := hwo.lo.exists_ordLT_of_embeds hIs hJs hJI hfJ
  refine transfinite_induction hX hwo.wf (P := fun x ↦ x ∈ I → ¬OrdLT X (f x) x)
    (fun x ih hx hlt ↦ ?_) x (by rm_definability) (by rm_definability) hx hlt
  exact ih (f x) hlt (hIs.2 x hx _ hlt) (hmono _ (hIs.2 x hx _ hlt) _ hx hlt)

end RCA₀

/-! ### `ω^X` is a weak well-ordering if `X` is a well-ordering -/

section OmegaPow

variable {𝔐 : Model.{u}} {X : Set 𝔐.N} {π γ z y q : 𝔐.N}

section

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A sequence `γ` strictly between `π` and `π⌢z` is a proper extension of `π`, and its next entry
is `<_X z`. -/
private lemma entry_of_between (hX : LO X) (hπ : Seq π) (hlt : SeqLT (OrdLT X) π γ)
    (hlt' : SeqLT (OrdLT X) γ (π ⁀' z)) :
    lh π < lh γ ∧ (∀ i < lh π, znth γ i = znth π i) ∧ OrdLT X (znth γ (lh π)) z := by
  have hlh : lh (π ⁀' z) = lh π + 1 := hπ.lh_seqCons z
  have htrans : ∀ x y z : 𝔐.N, OrdLT X x y → OrdLT X y z → OrdLT X x z :=
    fun _ _ _ ↦ hX.ordLT_trans
  -- `π` does not differ from `γ`, since `π⌢z` would be below `γ` otherwise
  obtain ⟨hl, hag⟩ | ⟨i, hi, hiγ, hag, h⟩ := hlt
  swap
  · refine absurd (SeqLT.trans htrans hlt' (.inr ⟨i, hlh ▸ hi.trans (lt_add_one _), hiγ,
      fun j hj ↦ ?_, ?_⟩)) (SeqLT.irrefl (fun _ h ↦ h.ne rfl) γ)
    · rw [hπ.znth_seqCons_of_lt (hj.trans hi), hag j hj]
    · rwa [hπ.znth_seqCons_of_lt hi]
  refine ⟨hl, fun i hi ↦ (hag i hi).symm, ?_⟩
  obtain ⟨hl', -⟩ | ⟨i, hi, hiz, hag', h⟩ := hlt'
  · rw [hlh] at hl'
    exact absurd (lt_succ_iff_le.1 hl') (not_le.2 hl)
  · rw [hlh] at hiz
    rcases (lt_succ_iff_le.1 hiz).lt_or_eq with hi | rfl
    · rw [hπ.znth_seqCons_of_lt hi, hag i hi] at h
      exact absurd rfl h.ne
    · rwa [hπ.znth_seqCons_lh] at h

/-- `q` is the sequence `π⌢y⌢⋯⌢y`, that is, `π` followed by `a` copies of `y`. -/
private def IsPad (π y a q : 𝔐.N) : Prop :=
  Seq q ∧ lh q = lh π + a ∧ (∀ i < lh π, znth q i = znth π i) ∧
    ∀ i < lh q, lh π ≤ i → znth q i = y

/-- `π⌢y⌢⋯⌢y` is an element of `ω^X` below `π⌢z`, if `y <_X z`. -/
private lemma IsPad.ordLT {a : 𝔐.N} (hq : IsPad π y a q) (hX : LO X) (hπ : Seq π)
    (hπz : IsCantorSeq X (π ⁀' z)) (hy : OrdLT X y z) : OrdLT (omegaPow X) q (π ⁀' z) := by
  obtain ⟨hqs, hql, hqπ, hqy⟩ := hq
  have hlh : lh (π ⁀' z) = lh π + 1 := hπ.lh_seqCons z
  have hπi {i : 𝔐.N} (hi : i < lh π) : znth (π ⁀' z) i = znth q i := by
    rw [hπ.znth_seqCons_of_lt hi, hqπ i hi]
  have hπl {i : 𝔐.N} (hi : i < lh π) : i < lh (π ⁀' z) := hlh ▸ hi.trans (lt_add_one _)
  have hzl : lh π < lh (π ⁀' z) := hlh ▸ lt_add_one _
  refine ordLT_omegaPow.2 ⟨⟨hqs, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩, hπz, ?_⟩
  · rcases lt_or_ge i (lh π) with h | h
    · rw [← hπi h]
      exact hπz.mem_field i (hπl h)
    · rw [hqy i hi h]
      exact hX.ordLT_left_mem_field hy
  · rcases lt_or_ge i (lh π) with h | h
    · rw [← hπi h, ← hπi (hj.trans h)]
      exact hπz.antitone i (hπl h) j hj
    · rw [hqy i hi h]
      rcases lt_or_ge j (lh π) with h' | h'
      · have hzj := hπz.antitone (lh π) hzl j h'
        rw [hπ.znth_seqCons_lh, hπi h'] at hzj
        exact hX.trans hy.mem hzj
      · rw [hqy j (hj.trans hi) h']
        exact hX.ordLT_left_mem_field hy
  · rcases eq_or_ne a 0 with rfl | ha
    · refine .inl ⟨by simp [hql, hlh], fun i hi ↦ ?_⟩
      exact (hπi (by simpa [hql] using hi)).symm
    · have hl : lh π < lh q := hql ▸ lt_add_of_pos_right _ (pos_iff_ne_zero.2 ha)
      refine .inr ⟨lh π, hl, hzl, fun j hj ↦ (hπi hj).symm, ?_⟩
      rwa [hqy _ hl le_rfl, hπ.znth_seqCons_lh]

/-- If `γ ∈ ω^X` is a proper extension of `π` and its next entry is `y`, then `γ` is below `π`
followed by `a` copies of `y`, if this sequence is longer than `γ`. The entries of `γ` after `π` are
`≤_X y`, since `γ` does not increase. -/
private lemma IsPad.seqLT {a : 𝔐.N} (hγ : IsCantorSeq X γ)
    (hag : ∀ i < lh π, znth γ i = znth π i) (hq : IsPad π (znth γ (lh π)) a q)
    (ha : lh γ < lh π + a) : SeqLT (OrdLT X) γ q := by
  obtain ⟨hqs, hql, hqπ, hqy⟩ := hq
  rw [← hql] at ha
  rcases seq_compare hγ.seq hqs with h | h | h | ⟨i, hi, hiq, hag', hne⟩
  · exact absurd (congrArg lh h) ha.ne
  · exact .inl h
  · exact absurd h.1 ha.asymm
  · have hiπ : lh π ≤ i := not_lt.1 fun h ↦ hne ((hag i h).trans (hqπ i h).symm)
    refine .inr ⟨i, hi, hiq, hag', ?_, hne⟩
    rw [hqy i hiq hiπ]
    rcases hiπ.lt_or_eq with h | rfl
    · exact hγ.antitone i hi _ h
    · exact hγ.mem_field _ hi

end

variable [RCA₀ 𝔐] {I : Set 𝔐.N} {f : 𝔐.N → 𝔐.N}

/-- The sequence `π⌢y⌢⋯⌢y` with `a` copies of `y` exists. -/
private lemma exists_isPad (π y a : 𝔐.N) : ∃ q, IsPad π y a q := by
  classical
  obtain ⟨q, hq, hl, h⟩ := RCA₀.exists_seq (f := fun i ↦ if i < lh π then znth π i else y)
    (lh π + a)
  refine ⟨q, hq, hl, fun i hi ↦ ?_, fun i hi hiπ ↦ ?_⟩
  · rw [h i (hi.trans_le (le_add_right le_rfl))]
    simp [hi]
  · rw [h i (hl ▸ hi)]
    simp [not_lt.2 hiπ]

/-- `z` is the last entry of a sequence `π⌢z ∈ I` such that `f` moves `π⌢z` down, but not `π`. -/
private def Drops (X I : Set 𝔐.N) (f : 𝔐.N → 𝔐.N) (z : 𝔐.N) : Prop :=
  ∃ π, Seq π ∧ π ⁀' z ∈ I ∧ OrdLT (omegaPow X) (f (π ⁀' z)) (π ⁀' z) ∧
    ¬OrdLT (omegaPow X) (f π) π

/-- If `f` moves some `σ ∈ I` down, then `Drops X I f z` for some `z`: the last entry of a shortest
such sequence. -/
private lemma exists_drops (hX : X ∈ 𝔐.sets) (hI : I ∈ 𝔐.sets) (hIs : IsInitSeg (omegaPow X) I)
    (hf : f ∈ 𝔐.funs) {σ : 𝔐.N} (hσ : σ ∈ I) (hlt : OrdLT (omegaPow X) (f σ) σ) :
    ∃ z, Drops X I f z := by
  have hW : omegaPow X ∈ 𝔐.sets := RCA₀.omegaPow_mem hX
  have := Model.DefinableFn.of_mem_funs hf
  obtain ⟨n, ⟨σ, hσ, rfl, hlt⟩, hmin⟩ := RCA₀.least_number
    (P := fun n ↦ ∃ σ, σ ∈ I ∧ lh σ = n ∧ OrdLT (omegaPow X) (f σ) σ) ⟨σ, hσ, rfl, hlt⟩
  have hcantor : IsCantorSeq X σ := mem_field_omegaPow.1 (hIs.1 hσ)
  rcases Seq.cases_iff.1 hcantor.seq with rfl | ⟨z, π, hπ, rfl⟩
  · -- nothing is below the empty sequence
    obtain ⟨-, -, ⟨h, -⟩ | ⟨i, -, h, -⟩⟩ := ordLT_omegaPow.1 hlt <;> simp at h
  · refine ⟨z, π, hπ, hσ, hlt, fun h ↦ hmin (lh π) (by simp [hπ.lh_seqCons]) ⟨π, ?_, rfl, h⟩⟩
    exact hIs.2 _ hσ _ (hcantor.ordLT_of_seqCons hπ)

/-- **The step of the descent**: if `Drops X I f z`, then `Drops X I f y` for some `y <_X z`.

Proof: let `f` move `π⌢z` down, but not `π`. Then `f (π⌢z)` is a proper extension of `π`, with a
next entry `y <_X z` (`entry_of_between`). If `τ` is `π` followed by a large number of copies of
`y`, then `f τ < f (π⌢z) < τ`. The smallest number of copies for which `f` moves the sequence down
is not `0`, so the last of these copies is the required entry. -/
private lemma Drops.exists_ordLT (hX : X ∈ 𝔐.sets) (hlo : LO X)
    (hIs : IsInitSeg (omegaPow X) I) (hf : f ∈ 𝔐.funs) (hfW : ∀ σ ∈ I, f σ ∈ field (omegaPow X))
    (hmono : ∀ σ ∈ I, ∀ τ ∈ I, OrdLT (omegaPow X) σ τ → OrdLT (omegaPow X) (f σ) (f τ))
    (h : Drops X I f z) : ∃ y, OrdLT X y z ∧ Drops X I f y := by
  have hW : omegaPow X ∈ 𝔐.sets := RCA₀.omegaPow_mem hX
  have hlo' : LO (omegaPow X) := hlo.omegaPow
  have := Model.DefinableFn.of_mem_funs hf
  obtain ⟨π, hπ, hπz, hlt, hnlt⟩ := h
  have hcantor : IsCantorSeq X (π ⁀' z) := mem_field_omegaPow.1 (hIs.1 hπz)
  have hππ : OrdLT (omegaPow X) π (π ⁀' z) := hcantor.ordLT_of_seqCons hπ
  have hπI : π ∈ I := hIs.2 _ hπz _ hππ
  -- `π ≤ f π < f (π⌢z) < π⌢z`, so `f (π⌢z)` extends `π` by some `y <_X z`
  have hle : ⟪π, f π⟫ ∈ omegaPow X :=
    (hlo'.not_ordLT_iff (hIs.1 hπI) (hfW π hπI)).1 hnlt
  have hlt' : OrdLT (omegaPow X) π (f (π ⁀' z)) :=
    hlo'.ordLT_of_mem_of_ordLT hle (hmono _ hπI _ hπz hππ)
  obtain ⟨hl, hag, hy⟩ := entry_of_between hlo hπ (ordLT_omegaPow.1 hlt').2.2
    (ordLT_omegaPow.1 hlt).2.2
  have hγ : IsCantorSeq X (f (π ⁀' z)) := mem_field_omegaPow.1 (hfW _ hπz)
  set γ := f (π ⁀' z) with hγdef
  set y := znth γ (lh π) with hydef
  have hpad {a q : 𝔐.N} (hq : IsPad π y a q) : OrdLT (omegaPow X) q (π ⁀' z) :=
    hq.ordLT hlo hπ hcantor hy
  -- `f` moves `π⌢y⌢⋯⌢y` down for a large number of copies of `y`; take the least such number
  obtain ⟨a, ⟨q, hq, hqlt⟩, hmin⟩ := RCA₀.least_number (a := lh γ + 1)
    (P := fun a ↦ ∃ q, IsPad π y a q ∧ OrdLT (omegaPow X) (f q) q) (by
      obtain ⟨q, hq⟩ := exists_isPad π y (lh γ + 1)
      refine ⟨q, hq, hlo'.ordLT_trans (hmono q (hIs.2 _ hπz _ (hpad hq)) _ hπz (hpad hq)) ?_⟩
      refine ordLT_omegaPow.2 ⟨hγ, (ordLT_omegaPow.1 (hpad hq)).1, hq.seqLT hγ hag ?_⟩
      exact (lt_add_one _).trans_le (le_add_left le_rfl)) (by unfold IsPad; rm_definability)
  rcases Seq.cases_iff.1 hq.1 with rfl | ⟨x, ρ, hρ, rfl⟩
  · obtain ⟨-, -, ⟨h, -⟩ | ⟨i, -, h, -⟩⟩ := ordLT_omegaPow.1 hqlt <;> simp at h
  have hqI : ρ ⁀' x ∈ I := hIs.2 _ hπz _ (hpad hq)
  obtain ⟨-, hql, hqπ, hqy⟩ := hq
  rw [hρ.lh_seqCons] at hql hqy
  rcases eq_or_ne a 0 with rfl | ha
  · -- no copy of `y`: then `f` would move `π` down
    have hρπ : ρ ⁀' x = π := (hρ.seqCons x).ext_znth hπ (by rw [hρ.lh_seqCons, hql, add_zero])
      fun i hi ↦ hqπ i (by rwa [hρ.lh_seqCons, hql, add_zero] at hi)
    rw [hρπ] at hqlt
    exact absurd hqlt hnlt
  obtain ⟨b, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.2 ha)
  have hl' : lh ρ = lh π + b := by
    rw [← add_assoc] at hql
    exact add_right_cancel hql
  have hπρ : lh π ≤ lh ρ := hl' ▸ le_add_right le_rfl
  have hxy : x = y := by
    rw [← hqy (lh ρ) (lt_add_one _) hπρ, hρ.znth_seqCons_lh]
  have hρpad : IsPad π y b ρ := by
    refine ⟨hρ, hl', fun i hi ↦ ?_, fun i hi hπi ↦ ?_⟩
    · rw [← hqπ i hi, hρ.znth_seqCons_of_lt (hi.trans_le hπρ)]
    · rw [← hqy i (hi.trans (lt_add_one _)) hπi, hρ.znth_seqCons_of_lt hi]
  rw [hxy] at hqI hqlt
  exact ⟨y, hy, ρ, hρ, hqI, hqlt, fun h ↦ hmin b (lt_add_one b) ⟨ρ, hρpad, h⟩⟩

namespace RCA₀

/-- **If `X` is a well-ordering, then `RCA₀` proves that `ω^X` is a weak well-ordering**
([FreundManca2025], Theorem 3.1). If `f` embeds an initial segment in a proper one, then there is an
`X`-minimal `z` with `Drops X I f z`, which contradicts `Drops.exists_ordLT`. -/
theorem weakWO_omegaPow (hX : X ∈ 𝔐.sets) (hwo : WO X) : WeakWO (omegaPow X) := by
  have hW : omegaPow X ∈ 𝔐.sets := omegaPow_mem hX
  refine ⟨hwo.lo.omegaPow, fun I hI J hJ hIs hJs hJI ⟨f, hf, hfJ, hmono⟩ ↦ ?_⟩
  have := Model.DefinableFn.of_mem_funs hf
  obtain ⟨σ, hσ, hlt⟩ := hwo.lo.omegaPow.exists_ordLT_of_embeds hIs hJs hJI hfJ
  obtain ⟨z, hz, hmin⟩ := exists_minimal_of_sigma01 hX hwo.wf
    (exists_drops hX hI hIs hf hσ hlt) (by unfold Drops; rm_definability)
  obtain ⟨y, hyz, hy⟩ := hz.exists_ordLT hX hwo.lo hIs hf (fun σ hσ ↦ hJs.1 (hfJ σ hσ)) hmono
  exact hmin y hy hyz

/-! ### `ω^X` is not a weak well-ordering if `X` is not a well-ordering -/

open Classical in
/-- The entry number `i` of the sequence for `n` is `x (digitIndex L n i)`, where `x` is a
descending sequence in `X`. The index is `3i + 1` if `i <_L n`, it is `3i + 3` if `n <_L i`, and it
is `3i + 2` otherwise, in particular if `i = n`. -/
private noncomputable def digitIndex (L : Set 𝔐.N) (n i : 𝔐.N) : 𝔐.N :=
  if OrdLT L i n then 3 * i + 1 else if OrdLT L n i then 3 * i + 3 else 3 * i + 2

section

variable {L : Set 𝔐.N} {m n i j : 𝔐.N}

/-- `2 ≤ 3` in the model. -/
private lemma two_le_three : (2 : 𝔐.N) ≤ 3 := by
  rw [← two_add_one_eq_three]
  exact (lt_add_one 2).le

/-- The index of the entry number `i` is greater than `3i`. -/
private lemma lt_digitIndex (L : Set 𝔐.N) (n i : 𝔐.N) : 3 * i < digitIndex L n i := by
  unfold digitIndex
  split_ifs <;> simp

/-- The index of the entry number `i` is at most `3i + 3`. -/
private lemma digitIndex_le (L : Set 𝔐.N) (n i : 𝔐.N) : digitIndex L n i ≤ 3 * i + 3 := by
  unfold digitIndex
  split_ifs <;> gcongr
  · exact one_lt_two.le.trans two_le_three
  · exact two_le_three

/-- The indices increase with the number of the entry. -/
private lemma digitIndex_strictMono (L : Set 𝔐.N) (n : 𝔐.N) (hij : i < j) :
    digitIndex L n i < digitIndex L n j := by
  have hle : 3 * i + 3 ≤ 3 * j := by
    calc 3 * i + 3 = 3 * (i + 1) := by rw [mul_add, mul_one]
      _ ≤ 3 * j := by gcongr; exact succ_le_iff_lt.2 hij
  exact ((digitIndex_le L n i).trans hle).trans_lt (lt_digitIndex L n j)

/-- If `m <_L n`, then the indices for `n` are at most those for `m`. -/
private lemma digitIndex_antitone (hL : LO L) (hmn : OrdLT L m n) (i : 𝔐.N) :
    digitIndex L n i ≤ digitIndex L m i := by
  unfold digitIndex
  by_cases h₁ : OrdLT L i m
  · simp [h₁, hL.ordLT_trans h₁ hmn]
  by_cases h₂ : OrdLT L n i
  · have h₃ : ¬OrdLT L i n := fun h ↦ (hL.ordLT_trans h h₂).ne rfl
    simp [h₁, h₂, h₃, hL.ordLT_trans hmn h₂]
  by_cases h₃ : OrdLT L i n <;> by_cases h₄ : OrdLT L m i <;>
    simp [h₁, h₂, h₃, h₄, two_le_three]

/-- If `m <_L n`, then the indices for `m` and `n` differ at the place `m`. -/
private lemma digitIndex_ne_left (hmn : OrdLT L m n) :
    digitIndex L m m ≠ digitIndex L n m := by
  have h : ¬OrdLT L m m := fun h ↦ h.ne rfl
  simp [digitIndex, h, hmn]

/-- If `m <_L n`, then the indices for `m` and `n` differ at the place `n`. -/
private lemma digitIndex_ne_right (hL : LO L) (hmn : OrdLT L m n) :
    digitIndex L m n ≠ digitIndex L n n := by
  have h : ¬OrdLT L n n := fun h ↦ h.ne rfl
  have h' : ¬OrdLT L n m := fun h' ↦ h (hL.ordLT_trans h' hmn)
  simp [digitIndex, h, h', hmn]

/-- `digitIndex L` is a definable function. -/
private lemma definableFn_digitIndex (hL : L ∈ 𝔐.sets) :
    Model.DefinableFn (k := 2) fun v ↦ digitIndex L (v 0) (v 1) := by
  have h : 𝔐.Definable (𝚺⁰ 1) fun v : Fin 3 → 𝔐.N ↦
      (OrdLT L (v 2) (v 1) ∧ v 0 = 3 * v 2 + 1) ∨
      (¬OrdLT L (v 2) (v 1) ∧ OrdLT L (v 1) (v 2) ∧ v 0 = 3 * v 2 + 3) ∨
      (¬OrdLT L (v 2) (v 1) ∧ ¬OrdLT L (v 1) (v 2) ∧ v 0 = 3 * v 2 + 2) := by
    unfold OrdLT
    rm_definability
  refine h.of_iff fun v ↦ ?_
  change _ ↔ v 0 = digitIndex L (v 1) (v 2)
  by_cases h₁ : OrdLT L (v 2) (v 1) <;> by_cases h₂ : OrdLT L (v 1) (v 2) <;>
    simp [digitIndex, h₁, h₂]

end

/-- **Every linear ordering `L` embeds in `ω^X` below `u = ⟨x 0⟩`** if `x` is a descending sequence
in `X`. The embedding sends `n` to the sequence of the entries `x (digitIndex L n i)`, `i ≤ n`. -/
private lemma exists_embedding_of_descending {L : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (hlo : LO X)
    (hL : L ∈ 𝔐.sets) (hLlo : LO L) {x : 𝔐.N → 𝔐.N} (hx : x ∈ 𝔐.funs)
    (hdesc : ∀ n, OrdLT X (x (n + 1)) (x n)) {u : 𝔐.N} (hu : Seq u ∧ lh u = 1 ∧ znth u 0 = x 0) :
    ∃ f ∈ 𝔐.funs, (∀ n, OrdLT (omegaPow X) (f n) u) ∧
      ∀ m n, OrdLT L m n → OrdLT (omegaPow X) (f m) (f n) := by
  have := Model.DefinableFn.of_mem_funs hx
  have hd := definableFn_digitIndex hL
  obtain ⟨f, hf, hspec⟩ := exists_seq_fun (l := fun n ↦ n + 1) (g := fun n i ↦ x (digitIndex L n i))
  have hseq (n : 𝔐.N) : Seq (f n) := (hspec n).1
  have hlh (n : 𝔐.N) : lh (f n) = n + 1 := (hspec n).2.1
  have hval {n i : 𝔐.N} (hi : i < lh (f n)) : znth (f n) i = x (digitIndex L n i) :=
    (hspec n).2.2 i (hlh n ▸ hi)
  have hlt {a b : 𝔐.N} (h : a < b) : OrdLT X (x b) (x a) :=
    ordLT_of_lt_of_descending hX hlo hx hdesc h
  have hcantor (n : 𝔐.N) : IsCantorSeq X (f n) := by
    refine ⟨hseq n, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
    · rw [hval hi]
      exact hlo.ordLT_right_mem_field (hdesc _)
    · rw [hval hi, hval (hj.trans hi)]
      exact (hlt (digitIndex_strictMono L n hj)).mem
  have hu' : IsCantorSeq X u := by
    obtain ⟨hus, hul, hu0⟩ := hu
    refine ⟨hus, fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩ <;>
      obtain rfl : i = 0 := by simpa [hul] using hi
    · rw [hu0]
      exact hlo.ordLT_right_mem_field (hdesc _)
    · exact absurd hj (by simp)
  refine ⟨f, hf, fun n ↦ ordLT_omegaPow.2 ⟨hcantor n, hu', .inr ⟨0, ?_, ?_, ?_, ?_⟩⟩,
    fun m n hmn ↦ ordLT_omegaPow.2 ⟨hcantor m, hcantor n, ?_⟩⟩
  · simp [hlh]
  · simp [hu.2.1]
  · exact fun j hj ↦ absurd hj (by simp)
  · rw [hval (by simp [hlh]), hu.2.2]
    exact hlt (by simpa using lt_digitIndex L n 0)
  -- the entries of `f m` and `f n` at the place `min m n` are different
  have hdiff : ∃ i, i < lh (f m) ∧ i < lh (f n) ∧ znth (f m) i ≠ znth (f n) i := by
    have hne {a b : 𝔐.N} (h : a ≠ b) : x a ≠ x b := fun he ↦
      (lt_or_gt_of_ne h).elim (fun h ↦ (hlt h).ne he.symm) fun h ↦ (hlt h).ne he
    rcases le_total m n with h | h
    · have hm : m < lh (f m) := hlh m ▸ lt_add_one m
      have hn : m < lh (f n) := hlh n ▸ lt_succ_iff_le.2 h
      exact ⟨m, hm, hn, by rw [hval hm, hval hn]; exact hne (digitIndex_ne_left hmn)⟩
    · have hm : n < lh (f m) := hlh m ▸ lt_succ_iff_le.2 h
      have hn : n < lh (f n) := hlh n ▸ lt_add_one n
      exact ⟨n, hm, hn, by rw [hval hm, hval hn]; exact hne (digitIndex_ne_right hLlo hmn)⟩
  obtain ⟨k, hkm, hkn, hk⟩ := hdiff
  rcases seq_compare (hseq m) (hseq n) with h | ⟨-, h⟩ | ⟨-, h⟩ | ⟨i, hi, hi', hag, hne⟩
  · exact absurd (by rw [h]) hk
  · exact absurd (h k hkm) hk
  · exact absurd (h k hkn) hk
  · refine .inr ⟨i, hi, hi', hag, ?_⟩
    rw [hval hi, hval hi'] at hne ⊢
    exact hlt ((digitIndex_antitone hLlo hmn i).lt_of_ne fun h ↦ hne (by rw [h]))

/-- If `ω^X` is a weak well-ordering, then `X` is a well-ordering ([FreundManca2025], Theorem 3.1).
If `x` is a descending sequence in `X`, then `ω^X` embeds in its proper initial segment of the
elements below `⟨x 0⟩` (`exists_embedding_of_descending`). -/
theorem wo_of_weakWO_omegaPow (hX : X ∈ 𝔐.sets) (hlo : LO X) (h : WeakWO (omegaPow X)) :
    WO X := by
  refine ⟨hlo, fun ⟨x, hx, hdesc⟩ ↦ ?_⟩
  have hW : omegaPow X ∈ 𝔐.sets := omegaPow_mem hX
  obtain ⟨u, hu, hul, hux⟩ := exists_seq (f := x) 1 (Model.DefinableFn.of_mem_funs hx)
  obtain ⟨f, hf, hfu, hmono⟩ := exists_embedding_of_descending hX hlo hW hlo.omegaPow hx hdesc
    ⟨hu, hul, hux 0 (by simp)⟩
  have huW : u ∈ field (omegaPow X) := hlo.omegaPow.ordLT_right_mem_field (hfu 0)
  refine h.not_embeds _ (setOf_mem (P := fun i ↦ ⟪i, i⟫ ∈ omegaPow X)) {i | OrdLT (omegaPow X) i u}
    (setOf_mem (by unfold OrdLT; rm_definability) (by unfold OrdLT; rm_definability))
    hlo.omegaPow.isInitSeg_field
    (hlo.omegaPow.isInitSeg_setOf_ordLT u) ?_ ⟨f, hf, fun i _ ↦ hfu i, fun i _ j _ ↦ hmono i j⟩
  exact ⟨fun i hi ↦ hlo.omegaPow.ordLT_left_mem_field hi, fun hsub ↦ (hsub huW).ne rfl⟩

/-- **`X` is a well-ordering iff `ω^X` is a weak well-ordering**, over `RCA₀`
([FreundManca2025], Theorem 3.1). -/
theorem weakWO_omegaPow_iff (hX : X ∈ 𝔐.sets) (hlo : LO X) : WeakWO (omegaPow X) ↔ WO X :=
  ⟨wo_of_weakWO_omegaPow hX hlo, weakWO_omegaPow hX⟩

/-- `RCA₀` proves that `ω^ω` is a weak well-ordering ([FreundManca2025], Corollary 3.2). Here `ω` is
the usual ordering `leSet` of the numbers of the model. -/
theorem weakWO_omegaPow_leSet : WeakWO (omegaPow (leSet : Set 𝔐.N)) :=
  weakWO_omegaPow leSet_mem wo_leSet

end RCA₀

/-- The statement that every weak well-ordering of the model is a well-ordering. -/
def WeakWOImpWO (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop := ∀ X ∈ 𝔐.sets, WeakWO X → WO X

/-- Over `RCA₀`, `ACA` follows from the statement that every weak well-ordering is a well-ordering
([FreundManca2025], Corollary 3.3). For a well-ordering `X`, `ω^X` is a weak well-ordering, hence a
well-ordering, and this implies `ACA`
([`RCA₀.aca_of_omegaPowWO`](##ReverseMath.RCA₀.aca_of_omegaPowWO)). -/
theorem RCA₀.aca_of_weakWOImpWO (h : WeakWOImpWO 𝔐) : ACA 𝔐 :=
  aca_of_omegaPowWO fun _ hX hwo ↦ h _ (omegaPow_mem hX) (weakWO_omegaPow hX hwo)

end OmegaPow

/-- `RCA₀` plus the statement that every weak well-ordering is a well-ordering proves `ACA₀`
([`RCA₀.aca_of_weakWOImpWO`](##ReverseMath.RCA₀.aca_of_weakWOImpWO)). -/
theorem weakWOImpWO_entails_aca₀ : (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, WeakWOImpWO 𝔐) ⊨ₛ ACA₀ :=
  fun 𝔐 ⟨h, hw⟩ ↦ (aca₀_iff 𝔐).2 ⟨h, RCA₀.aca_of_weakWOImpWO hw⟩

end ReverseMath
