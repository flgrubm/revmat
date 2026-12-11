module

public import ReverseMath.Principles.EffectiveRecursion

/-!
# Effective transfinite recursion by finite approximations

[`ACA₀`](##ReverseMath.ACA₀) proves effective transfinite recursion
([`ETR`](##ReverseMath.ETR)): a recursion along a well-ordering `X` defines a set `Y` if each column
of `Y` is `Δ⁰₁` in the earlier columns. This file formalizes the proof of [Freund2020], Theorem 5,
which builds `Y` from finite approximations. It also yields an explicit description of `Y`. Another
proof of the same scheme, by the recursion theorem, is in
[`Principles.EffectiveRecursion`](##ReverseMath.Principles.EffectiveRecursion).

## Main definitions

A finite approximation is a finite set `f` of *entries*, coded by a number. The entry `⟪p, 1⟫` says
`p ∈ Y`, and the entry `⟪p, 0⟫` says `p ∉ Y`. Here `p = ⟪i, n⟫`, where `i` is the index of a column.

* `Model.IsPartOf f Z`: everything that `f` says is true of `Z`.
* `Model.IsFiniteForm Θ T`: a step `Θ Z j n` holds iff `T f ⟪j, n⟫` holds for some finite part `f`
  of `Z`.
* `Model.IsExtension X i f h`: `h` has the same entries as `f` in the columns below `i`, and only
  entries `⟪p, 0⟫` in the others.
* `Model.IsJustified X T S f q`: the entry `q` of a column `i` follows from the entries of `f` in
  the columns below `i`, by the finite forms `T` and `S` of the step and of its complement.
* `Model.IsApproximation X T S j f`: the `j`-approximations: `f` justifies each of its entries in
  the columns below `j`, and has only entries `⟪p, 0⟫` in the others.
* `Model.approximatedSet X T S`: the set of all `⟪j, n⟫` with `j` in the field of `X` and
  `T f ⟪j, n⟫` for some `j`-approximation `f`.

## Main results

* `Model.exists_isFiniteForm`: every `Σ⁰₁` step has a finite form.
* `ACA₀.isTransfiniteRec_approximatedSet`: for an effective step along a well-ordering, the
  approximated set is defined by the recursion.
* `ACA₀.etr_of_approximations`: hence `ACA₀` proves effective transfinite recursion.

## Implementation notes

**Example.** Consider the recursion along `0 < 1 < 2 < ⋯` whose column `0` is the set of even
numbers, and whose column `j + 1` is the complement of the column `j`. For `j + 1`, the step and its
complement have the finite forms "`f` contains `⟪⟪j, n⟫, 0⟫`" and "`f` contains `⟪⟪j, n⟫, 1⟫`". The
set `f = {⟪⟪0, 4⟫, 1⟫, ⟪⟪1, 4⟫, 0⟫}` says that `4` is in the column `0` and not in the column `1`.
It is a `2`-approximation: its first entry is justified because `4` is even, which needs no earlier
column, and its second entry is justified by the first. The second entry alone is not a
`2`-approximation, although it is true of `Y`, because nothing justifies it.

**Why the approximations describe `Y`.** This is shown for an effective step along a well-ordering,
by transfinite induction on `j`. If the columns of `Y` below `j` are correct, the `j`-approximations
agree with the part `Yʲ` of `Y` below `j`: each of them is a part of `Yʲ`, and each finite part of
`Yʲ` is contained in one of them. So what they justify about the column `j` is what the step and its
complement say about `Yʲ`. Since the step is effective, exactly one of the two holds for each `n`.
Hence the approximations are *consistent* (they never justify both `⟪j, n⟫ ∈ Y` and `⟪j, n⟫ ∉ Y`)
and *total* (they always justify one of the two). These are the statements (I) and (II) of the
paper.

**Differences from the paper.** The paper's approximations are finite partial functions to `{0, 1}`.
Here nothing forbids that `f` contains both `⟪p, 1⟫` and `⟪p, 0⟫`. For an effective step along a
well-ordering it never does, because every `j`-approximation is a part of `Yʲ`. Without this
condition in the definition, the union of two `j`-approximations is always a `j`-approximation. The
paper states (II) for extensions of a given approximation, and extends it by one value after the
other, in the order of the columns. Here (II) asks only for some approximation; the stronger
statement follows by taking unions.

## See also

* [`Principles.EffectiveRecursion`](##ReverseMath.Principles.EffectiveRecursion): the scheme `ETR`,
  its proof by the recursion theorem, uniqueness, and an example.

## References

* [Freund2020]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Finite approximations -/

namespace Model

section Definitions

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The finite set `f` is a part of the characteristic function of `Z`: each of its entries is
`⟪p, 1⟫` with `p ∈ Z`, or `⟪p, 0⟫` with `p ∉ Z`. This is the relation `f ⪯ Z` of [Freund2020]. -/
def IsPartOf (f : 𝔐.N) (Z : Set 𝔐.N) : Prop :=
  ∀ q ∈ f, π₂ q = 1 ∧ π₁ q ∈ Z ∨ π₂ q = 0 ∧ π₁ q ∉ Z

/-- `T` is a *finite form* of the step `Θ`: a `Σ⁰₁` relation that confirms from a finite part `f` of
`Z` that `Θ` holds for the whole set `Z`. The step `Θ Z j n` holds iff `T f ⟪j, n⟫` holds for some
finite part `f` of `Z`, and `T f p` persists when `f` is enlarged. For example, the step
`⟪0, n⟫ ∉ Z` has the finite form "`f` contains `⟪⟪0, n⟫, 0⟫`". This is the normal form (7) of
[Freund2020], where the relation is even bounded (`Δ⁰₀`). -/
structure IsFiniteForm (Θ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop) (T : 𝔐.N → 𝔐.N → Prop) : Prop where
  /-- `T` is `Σ⁰₁`. -/
  definable : 𝔐.DefinableRel (𝚺⁰ 1) T
  /-- `T` persists when the finite part is enlarged. -/
  mono {f g p : 𝔐.N} : f ⊆ g → T f p → T g p
  /-- `Θ` holds iff some finite part of the set witnesses it. -/
  iff : ∀ Z ∈ 𝔐.sets, ∀ j n, Θ Z j n ↔ ∃ f, IsPartOf f Z ∧ T f ⟪j, n⟫

/-- `h` has the same entries as `f` in the columns below `i`, and only entries `⟪p, 0⟫` in the other
columns. In the terms of [Freund2020], `h` is an `i`-extension of `f↾i`, the part of `f` in the
columns below `i`.

The additional entries are harmless: they are true of the part `Yⁱ` of any set `Y`, which has no
elements in these columns. They are allowed because the step for the column `i` is applied to `Yⁱ`
and may ask about any number. -/
def IsExtension (X : Set 𝔐.N) (i f h : 𝔐.N) : Prop :=
  ∀ q, (OrdLT X (π₁ (π₁ q)) i → (q ∈ h ↔ q ∈ f)) ∧
    (¬OrdLT X (π₁ (π₁ q)) i → q ∈ h → π₂ q = 0)

/-- The entry `q = ⟪⟪i, n⟫, b⟫` is justified by `f`: it follows from the entries of `f` in the
columns below `i`. That is, for some `i`-extension `h` of `f↾i`, the finite form `T` of the step
holds at `⟪i, n⟫` if `b = 1`, and the finite form `S` of its complement if `b = 0`. -/
def IsJustified (X : Set 𝔐.N) (T S : 𝔐.N → 𝔐.N → Prop) (f q : 𝔐.N) : Prop :=
  ∃ h, IsExtension X (π₁ (π₁ q)) f h ∧ (π₂ q = 1 ∧ T h (π₁ q) ∨ π₂ q = 0 ∧ S h (π₁ q))

/-- `f` is a *`j`-approximation* ([Freund2020], proof of Theorem 5): every entry of `f` in a column
below `j` is justified by `f`, and every entry in another column is `⟪p, 0⟫`. Here `T` and `S` are
finite forms of the step and of its complement. Unlike in the paper, `f` may contain both `⟪p, 1⟫`
and `⟪p, 0⟫`. -/
def IsApproximation (X : Set 𝔐.N) (T S : 𝔐.N → 𝔐.N → Prop) (j f : 𝔐.N) : Prop :=
  ∀ q ∈ f, (¬OrdLT X (π₁ (π₁ q)) j → π₂ q = 0) ∧
    (OrdLT X (π₁ (π₁ q)) j → IsJustified X T S f q)

/-- The set `Y` described by the approximations ([Freund2020], (14)): for `j` in the field of `X`,
its column `j` consists of the `n` such that `T f ⟪j, n⟫` holds for some `j`-approximation `f`. All
other columns are empty. -/
def approximatedSet (X : Set 𝔐.N) (T S : 𝔐.N → 𝔐.N → Prop) : Set 𝔐.N :=
  {p | π₁ p ∈ field X ∧ ∃ f, IsApproximation X T S (π₁ p) f ∧ T f p}

/-- The approximations are *consistent* in the column `i`: there are no `i`-approximations `f` and
`g` such that `f` justifies `⟪i, n⟫ ∈ Y` (that is, `T f ⟪i, n⟫`) and `g` justifies `⟪i, n⟫ ∉ Y`
(that is, `S g ⟪i, n⟫`). This is statement (I) of [Freund2020], proof of Theorem 5. -/
private def IsConsistentAt (X : Set 𝔐.N) (T S : 𝔐.N → 𝔐.N → Prop) (i : 𝔐.N) : Prop :=
  ∀ n f g, IsApproximation X T S i f → IsApproximation X T S i g → T f ⟪i, n⟫ → ¬S g ⟪i, n⟫

/-- The approximations are *total* in the column `i`: for every `n`, some `i`-approximation
justifies `⟪i, n⟫ ∈ Y` or `⟪i, n⟫ ∉ Y`. This is statement (II) of [Freund2020], proof of Theorem 5,
for the empty approximation: the paper asks for an `i`-approximation that contains a given one. -/
private def IsTotalAt (X : Set 𝔐.N) (T S : 𝔐.N → 𝔐.N → Prop) (i : 𝔐.N) : Prop :=
  ∀ n, ∃ f, IsApproximation X T S i f ∧ (T f ⟪i, n⟫ ∨ S f ⟪i, n⟫)

/-- The column `i` of `Y = approximatedSet X T S` is *correct*: it is the column that the step with
the finite form `T` computes from the part `Yⁱ`. -/
private def IsCorrectAt (X : Set 𝔐.N) (T S : 𝔐.N → 𝔐.N → Prop) (i : 𝔐.N) : Prop :=
  ∀ n, ⟪i, n⟫ ∈ approximatedSet X T S ↔
    ∃ f, IsPartOf f (colsBelow (OrdLT X) (approximatedSet X T S) i) ∧ T f ⟪i, n⟫

end Definitions

/-! ## Finite forms of `Σ⁰₁` steps -/

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X : Set 𝔐.N} {Θ Ψ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop}
  {T S : 𝔐.N → 𝔐.N → Prop} {f g h i j q : 𝔐.N}

/-- The elements of a finite set `f` that have a `Σ⁰₁` property form a finite set. -/
private lemma exists_filter (f : 𝔐.N) (φ : 𝔐.N → Prop)
    (hφ : 𝔐.DefinablePred (𝚺⁰ 1) φ := by rm_definability) :
    ∃ g : 𝔐.N, ∀ q, q ∈ g ↔ q ∈ f ∧ φ q := by
  obtain ⟨g, hg⟩ := RCA₀.exists_code_of_sigma01 (φ := fun q ↦ q ∈ f ∧ φ q) f
  exact ⟨g, fun q ↦ (hg q).trans (and_iff_right_of_imp fun h ↦ lt_of_mem h.1)⟩

/-- **Finite forms** (a version of the normal form theorem, [Simpson2009], Theorem II.2.7): every
`Σ⁰₁` step has a finite form.

Proof: by the universal formula, `Θ Z j n` is a `Σ⁰₁` property of some finite initial segment of
`A ⊕ Z`, where the set `A` codes the set parameters of `Θ`. The finite form `T f ⟪j, n⟫` says that
this property holds for some binary sequence whose entries are confirmed by `A` and `f`. If `f` is a
part of `Z`, such a sequence is an initial segment of `A ⊕ Z`. Conversely, every initial segment of
`A ⊕ Z` is confirmed by `A` and some finite part `f` of `Z`. -/
theorem exists_isFiniteForm
    (hΘ : 𝔐.UDefinable (𝚺⁰ 1) (k := 2) fun Z v ↦ Θ Z (v 0) (v 1) := by rm_definability) :
    ∃ T, IsFiniteForm Θ T := by
  obtain ⟨A, hA, c, hc⟩ := RCA₀.exists_index_join (𝔐 := 𝔐)
    (Θ := fun Z p ↦ Θ Z (π₁ p) (π₂ p)) (by rm_definability)
  have hc (Z) (hZ : Z ∈ 𝔐.sets) (j n) := hc Z hZ ⟪j, n⟫
  simp only [pi₁_pair, pi₂_pair] at hc
  -- `P f` and `Q f` confirm elements and non-elements of `A ⊕ Z`
  let P (f i : 𝔐.N) : Prop := ∃ p ≤ i, i = p + p ∧ p ∈ A ∨ i = p + p + 1 ∧ ⟪p, 1⟫ ∈ f
  let Q (f i : 𝔐.N) : Prop := ∃ p ≤ i, i = p + p ∧ p ∉ A ∨ i = p + p + 1 ∧ ⟪p, 0⟫ ∈ f
  refine ⟨fun f n ↦ SatisfiedFrom (P f) (Q f) c n, ?_, fun hfg ↦ .mono ?_ ?_,
    fun Z hZ j n ↦ (hc Z hZ j n).trans ⟨?_, ?_⟩⟩
  · have hcons := adjoin_definableFn (𝔐 := 𝔐)
    have hprenex := prenexSatisfied_definable (𝔐 := 𝔐)
    unfold SatisfiedFrom P Q
    rm_definability
  · exact fun i ⟨p, hp, h⟩ ↦ ⟨p, hp, h.imp_right (And.imp_right (hfg ·))⟩
  · exact fun i ⟨p, hp, h⟩ ↦ ⟨p, hp, h.imp_right (And.imp_right (hfg ·))⟩
  · rintro ⟨a, ⟨ha, haZ⟩, hn⟩
    -- `f` contains the values of the characteristic function of `Z` below the length of `a`
    obtain ⟨f, hf⟩ := RCA₀.exists_code_of_sigma01
      (φ := fun q ↦ π₂ q = 1 ∧ π₁ q ∈ Z ∨ π₂ q = 0 ∧ π₁ q ∉ Z) ⟪lh a, 1 + 1⟫
    refine ⟨f, fun q hq ↦ ((hf q).1 hq).2, a, ⟨ha.1, fun i hi ↦ ?_⟩, hn⟩
    have hiff := haZ i hi
    obtain ⟨p, hpi, hp⟩ := exists_eq_double i
    have hlt {b : 𝔐.N} (hb : b ≤ 1) : ⟪p, b⟫ < ⟪lh a, 1 + 1⟫ :=
      pair_lt_pair (hpi.trans_lt hi) (lt_succ_iff_le.2 hb)
    by_cases h1 : znth a i = 1
    · refine .inl ⟨h1, p, hpi, ?_⟩
      have := hiff.1 h1
      rcases hp with rfl | rfl
      · exact .inl ⟨rfl, by simpa using this⟩
      · exact .inr ⟨rfl, (hf _).2 ⟨hlt le_rfl, .inl (by simpa using this)⟩⟩
    · refine .inr ⟨(ha.2 i hi).resolve_right h1, p, hpi, ?_⟩
      have := mt hiff.2 h1
      rcases hp with rfl | rfl
      · exact .inl ⟨rfl, by simpa using this⟩
      · exact .inr ⟨rfl, (hf _).2 ⟨hlt zero_le, .inr (by simpa using this)⟩⟩
  · rintro ⟨f, hf, hn⟩
    refine (satisfiedFrom_iff (fun _ ↦ Iff.rfl) fun _ ↦ Iff.rfl).1 (hn.mono ?_ ?_)
    · rintro i ⟨p, -, ⟨rfl, hp⟩ | ⟨rfl, hp⟩⟩
      · simpa using hp
      · simpa using hf _ hp
    · rintro i ⟨p, -, ⟨rfl, hp⟩ | ⟨rfl, hp⟩⟩
      · simpa using hp
      · simpa using hf _ hp

/-! ## Enlarging and combining approximations

A justification is not lost when more entries are added. So approximations can be united, and the
entries that are needed can be collected one at a time. -/

/-- An entry that is justified by `f` is also justified by every larger `g`. Proof: let `h` be the
`i`-extension of `f↾i` that justifies the entry of the column `i`. Adding to `h` the entries of `g`
in the columns below `i` gives an `i`-extension of `g↾i`, and the finite forms persist. -/
private lemma IsJustified.mono (hT : IsFiniteForm Θ T) (hS : IsFiniteForm Ψ S) (hX : X ∈ 𝔐.sets)
    (hfg : f ⊆ g) (h : IsJustified X T S f q) : IsJustified X T S g q := by
  obtain ⟨u, hu, hq⟩ := h
  obtain ⟨g', hg'⟩ := exists_filter g fun r ↦ OrdLT X (π₁ (π₁ r)) (π₁ (π₁ q))
  have hsub : u ⊆ u ∪ g' := by simp
  refine ⟨u ∪ g', fun r ↦ ⟨fun hr ↦ ?_, fun hr hmem ↦ ?_⟩,
    hq.imp (And.imp_right (hT.mono hsub)) (And.imp_right (hS.mono hsub))⟩
  · rw [mem_cup_iff, hg', (hu r).1 hr]
    exact ⟨fun h ↦ h.elim (hfg ·) And.left, fun h ↦ .inr ⟨h, hr⟩⟩
  · exact (mem_cup_iff.1 hmem).elim ((hu r).2 hr) fun h ↦ absurd ((hg' r).1 h).2 hr

/-- The union of two `j`-approximations is a `j`-approximation, because each entry stays justified.
-/
private lemma IsApproximation.union (hT : IsFiniteForm Θ T) (hS : IsFiniteForm Ψ S)
    (hX : X ∈ 𝔐.sets) (hf : IsApproximation X T S j f)
    (hg : IsApproximation X T S j g) : IsApproximation X T S j (f ∪ g) := by
  intro q hq
  rcases mem_cup_iff.1 hq with hq | hq
  · exact ⟨(hf q hq).1, fun hj ↦ ((hf q hq).2 hj).mono hT hS hX (by simp)⟩
  · exact ⟨(hg q hq).1, fun hj ↦ ((hg q hq).2 hj).mono hT hS hX (by simp)⟩

/-- If `f` is a `j`-approximation and `i ≤_X j`, then every `i`-extension of `f↾i` is an
`i`-approximation: its entries in the columns below `i` are those of `f`, with the same
justifications. -/
private lemma IsApproximation.of_isExtension (hlo : LO X) (hf : IsApproximation X T S j f)
    (hij : ⟪i, j⟫ ∈ X) (hh : IsExtension X i f h) : IsApproximation X T S i h := by
  intro q hq
  refine ⟨fun hi ↦ (hh q).2 hi hq, fun hi ↦ ?_⟩
  obtain ⟨u, hu, hq⟩ := (hf q (((hh q).1 hi).1 hq)).2 (hlo.ordLT_of_ordLT_of_mem hi hij)
  exact ⟨u, fun r ↦ ⟨fun hr ↦ ((hu r).1 hr).trans ((hh r).1 (hlo.ordLT_trans hr hi)).symm,
    (hu r).2⟩, hq⟩

/-- If the approximations are consistent in the columns below `j`, then every `j`-approximation `f`
is a part of `Yʲ`, for `Y = approximatedSet X T S`.

Proof: let `p = ⟪i, n⟫` with `i <_X j`. An entry `⟪p, 1⟫` of `f` is justified by an
`i`-approximation `h` with `T h p`, so `p ∈ Y` by definition. An entry `⟪p, 0⟫` is justified by one
with `S h p`, so `p ∉ Y` by consistency. The entries in other columns are `⟪p, 0⟫`, and `Yʲ` has no
elements there. -/
private lemma IsApproximation.isPartOf (hlo : LO X)
    (hI : ∀ i, OrdLT X i j → IsConsistentAt X T S i) (hf : IsApproximation X T S j f) :
    IsPartOf f (colsBelow (OrdLT X) (approximatedSet X T S) j) := by
  intro q hq
  by_cases hj : OrdLT X (π₁ (π₁ q)) j
  · obtain ⟨h, hh, hq⟩ := (hf q hq).2 hj
    have happ := hf.of_isExtension hlo hj.mem hh
    refine hq.imp (And.imp_right fun hT ↦ ?_) (And.imp_right fun hS ↦ ?_)
    · exact ⟨hj, hlo.ordLT_left_mem_field hj, h, happ, hT⟩
    · rintro ⟨-, -, g, hg, hT⟩
      exact hI _ hj (π₂ (π₁ q)) g h hg happ (by simpa using hT) (by simpa using hS)
  · exact .inr ⟨(hf q hq).1 hj, fun h ↦ hj h.1⟩

/-- If the approximations are consistent and total in the columns below `j`, then every entry `q`
that is true of `Yʲ` belongs to some `j`-approximation.

Proof: let `q = ⟪⟪i, n⟫, b⟫`. If `i <_X j`, some `i`-approximation `v` justifies `⟪i, n⟫ ∈ Y` or
`⟪i, n⟫ ∉ Y`, by totality. By consistency it justifies the true one, which is `q`. So `q` together
with the entries of `v` in the columns below `i` is a `j`-approximation. If not `i <_X j`, then
`b = 0`, and `q` alone is a `j`-approximation. -/
private lemma exists_isApproximation_mem (hT : IsFiniteForm Θ T) (hS : IsFiniteForm Ψ S)
    (hX : X ∈ 𝔐.sets) (hlo : LO X)
    (hI : ∀ i, OrdLT X i j → IsConsistentAt X T S i) (hII : ∀ i, OrdLT X i j → IsTotalAt X T S i)
    (hq : π₂ q = 1 ∧ π₁ q ∈ colsBelow (OrdLT X) (approximatedSet X T S) j ∨
      π₂ q = 0 ∧ π₁ q ∉ colsBelow (OrdLT X) (approximatedSet X T S) j) :
    ∃ f, IsApproximation X T S j f ∧ q ∈ f := by
  by_cases hj : OrdLT X (π₁ (π₁ q)) j
  swap
  · refine ⟨insert q ∅, fun r hr ↦ ?_, by simp⟩
    obtain rfl : r = q := by simpa using hr
    exact ⟨fun _ ↦ hq.elim (fun h ↦ absurd h.2.1 hj) And.left, fun h ↦ absurd h hj⟩
  have hi := hlo.ordLT_left_mem_field hj
  obtain ⟨v, hv, hTS⟩ := hII _ hj (π₂ (π₁ q))
  rw [pair_unpair] at hTS
  obtain ⟨w, hw⟩ := exists_filter v fun r ↦ OrdLT X (π₁ (π₁ r)) (π₁ (π₁ q))
  have hwa : IsApproximation X T S (π₁ (π₁ q)) w := hv.of_isExtension hlo hi fun r ↦
    ⟨fun hr ↦ (hw r).trans (and_iff_left hr), fun hr h ↦ absurd ((hw r).1 h).2 hr⟩
  refine ⟨insert q w, fun r hr ↦ ?_, by simp⟩
  rcases mem_bitInsert_iff.1 hr with rfl | hr
  · refine ⟨fun h ↦ absurd hj h, fun _ ↦
      ⟨v, fun r' ↦ ⟨fun hr' ↦ ?_, fun hr' h ↦ (hv r' h).1 hr'⟩, ?_⟩⟩
    · have : r' ≠ r := fun h ↦ hr'.ne (by rw [h])
      simp [this, hw, hr']
    · rcases hq with ⟨h1, -, -, g, hg, hgT⟩ | ⟨h0, hq⟩
      · exact .inl ⟨h1, hTS.resolve_right
          fun h ↦ hI _ hj (π₂ (π₁ r)) g v hg hv (by simpa using hgT) (by simpa using h)⟩
      · exact .inr ⟨h0, hTS.resolve_left fun h ↦ hq ⟨hj, hi, v, hv, h⟩⟩
  · have hri := ((hw r).1 hr).2
    exact ⟨fun h ↦ absurd (hlo.ordLT_trans hri hj) h,
      fun _ ↦ ((hwa r hr).2 hri).mono hT hS hX (by simp)⟩

end Model

/-! ## The recursion in `ACA₀` -/

namespace ACA₀

open Model

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {X : Set 𝔐.N} {Θ Ψ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop}
  {T S : 𝔐.N → 𝔐.N → Prop} {g j : 𝔐.N}

/-- The relation "`f` is a `j`-approximation" is arithmetical. -/
private lemma isApproximation_definable (hT : IsFiniteForm Θ T) (hS : IsFiniteForm Ψ S)
    (hX : X ∈ 𝔐.sets) : 𝔐.DefinableRel .arith (IsApproximation X T S) := by
  have := hT.definable
  have := hS.definable
  unfold IsApproximation IsJustified IsExtension
  rm_definability

/-- The set described by the approximations is a set of the model, by arithmetical comprehension. -/
lemma approximatedSet_mem (hT : IsFiniteForm Θ T) (hS : IsFiniteForm Ψ S) (hX : X ∈ 𝔐.sets) :
    approximatedSet X T S ∈ 𝔐.sets := by
  have := hT.definable
  have := isApproximation_definable hT hS hX
  unfold approximatedSet
  exact setOf_mem

/-- If the approximations are consistent and total in the columns below `j`, then every finite part
`g` of `Yʲ` is contained in a `j`-approximation.

Proof: each entry of `g` belongs to a `j`-approximation, and the union of these is a
`j`-approximation that contains `g`. The union is formed by induction on a bound `m` for the
entries. -/
private lemma exists_isApproximation_superset (hT : IsFiniteForm Θ T) (hS : IsFiniteForm Ψ S)
    (hX : X ∈ 𝔐.sets) (hlo : LO X)
    (hI : ∀ i, OrdLT X i j → IsConsistentAt X T S i) (hII : ∀ i, OrdLT X i j → IsTotalAt X T S i)
    (hg : IsPartOf g (colsBelow (OrdLT X) (approximatedSet X T S) j)) :
    ∃ f, IsApproximation X T S j f ∧ g ⊆ f := by
  have hd := isApproximation_definable hT hS hX
  have key (m : 𝔐.N) : ∃ f, IsApproximation X T S j f ∧ ∀ q ∈ g, q < m → q ∈ f := by
    refine induction (P := fun m ↦ ∃ f, IsApproximation X T S j f ∧ ∀ q ∈ g, q < m → q ∈ f)
      ⟨∅, fun q hq ↦ absurd hq (by simp), fun q _ hq ↦ absurd hq (by simp)⟩ ?_ m
    rintro m ⟨f, hf, hfg⟩
    by_cases hm : m ∈ g
    · obtain ⟨f', hf', hmf'⟩ := exists_isApproximation_mem hT hS hX hlo hI hII (hg m hm)
      refine ⟨f ∪ f', hf.union hT hS hX hf', fun q hq hqm ↦ mem_cup_iff.2 ?_⟩
      rcases (lt_succ_iff_le.1 hqm).lt_or_eq with h | rfl
      · exact .inl (hfg q hq h)
      · exact .inr hmf'
    · refine ⟨f, hf, fun q hq hqm ↦ hfg q hq ((lt_succ_iff_le.1 hqm).lt_of_ne ?_)⟩
      rintro rfl
      exact hm hq
  obtain ⟨f, hf, hfg⟩ := key g
  exact ⟨f, hf, fun q hq ↦ hfg q hq (lt_of_mem hq)⟩

/-- **The induction step**: for an effective step, if the approximations are consistent, total and
correct in all columns below `j`, then also in the column `j`.

Proof: as the columns below `j` are correct, `Yʲ` is the result of the recursion below `j`. Since
the step is effective, exactly one of `Θ Yʲ j n` and `Ψ Yʲ j n` holds. By consistency and totality
below `j`, every `j`-approximation is a part of `Yʲ`, and every finite part of `Yʲ` is contained in
a `j`-approximation.
* *Consistent*: if `T f ⟪j, n⟫` and `S g ⟪j, n⟫` hold for `j`-approximations `f` and `g`, these are
  parts of `Yʲ`. So both `Θ Yʲ j n` and `Ψ Yʲ j n` hold, a contradiction.
* *Total*: `Θ Yʲ j n` or `Ψ Yʲ j n` holds. So `T g ⟪j, n⟫` or `S g ⟪j, n⟫` holds for a finite part
  `g` of `Yʲ`, and also for a `j`-approximation that contains `g`.
* *Correct*: `T f ⟪j, n⟫` holds for some `j`-approximation `f` iff it holds for some finite part `f`
  of `Yʲ`, for the same two reasons. -/
private lemma approximation_step (hT : IsFiniteForm Θ T) (hS : IsFiniteForm Ψ S) (hX : X ∈ 𝔐.sets)
    (hlo : LO X) (h : IsEffectiveStep Θ Ψ X) (hj : j ∈ field X)
    (ih : ∀ i, OrdLT X i j → IsConsistentAt X T S i ∧ IsTotalAt X T S i ∧ IsCorrectAt X T S i) :
    IsConsistentAt X T S j ∧ IsTotalAt X T S j ∧ IsCorrectAt X T S j := by
  have hY := approximatedSet_mem hT hS hX
  have hYj := RCA₀.colsBelow_mem hX hY j
  have hpart {f : 𝔐.N} (hf : IsApproximation X T S j f) := hf.isPartOf hlo fun i hi ↦ (ih i hi).1
  have hsup {g : 𝔐.N} := exists_isApproximation_superset (g := g) hT hS hX hlo
    (fun i hi ↦ (ih i hi).1) fun i hi ↦ (ih i hi).2.1
  have hbelow : IsTransfiniteRecBelow Θ X j (colsBelow (OrdLT X) (approximatedSet X T S) j) := by
    intro i n
    rw [pair_mem_colsBelow]
    refine and_congr_right fun hi ↦ ?_
    rw [colsBelow_colsBelow hlo hi.mem, (ih i hi).2.2 n, hT.iff _ (RCA₀.colsBelow_mem hX hY i)]
  have hcompl (n : 𝔐.N) := h j hj _ hYj hbelow n
  refine ⟨fun n f g hf hg hfT hgS ↦ ?_, fun n ↦ ?_, fun n ↦ ⟨?_, ?_⟩⟩
  · exact (hcompl n).1 ((hT.iff _ hYj j n).2 ⟨f, hpart hf, hfT⟩)
      ((hS.iff _ hYj j n).2 ⟨g, hpart hg, hgS⟩)
  · by_cases hn : Θ (colsBelow (OrdLT X) (approximatedSet X T S) j) j n
    · obtain ⟨g, hg, hgT⟩ := (hT.iff _ hYj j n).1 hn
      obtain ⟨f, hf, hgf⟩ := hsup hg
      exact ⟨f, hf, .inl (hT.mono hgf hgT)⟩
    · obtain ⟨g, hg, hgS⟩ := (hS.iff _ hYj j n).1 (not_not.1 (mt (hcompl n).2 hn))
      obtain ⟨f, hf, hgf⟩ := hsup hg
      exact ⟨f, hf, .inr (hS.mono hgf hgS)⟩
  · rintro ⟨-, f, hf, hfT⟩
    rw [pi₁_pair] at hf
    exact ⟨f, hpart hf, hfT⟩
  · rintro ⟨g, hg, hgT⟩
    obtain ⟨f, hf, hgf⟩ := hsup hg
    exact ⟨by rwa [pi₁_pair], f, by rwa [pi₁_pair], hT.mono hgf hgT⟩

/-- **The set described by the approximations is defined by the recursion** ([Freund2020], proof of
Theorem 5). Let `X` be a well-ordering and `Θ` an effective step along `X` with complement `Ψ`, and
let `T` and `S` be finite forms of `Θ` and `Ψ`. Let `Y` be the set of the pairs `⟪j, n⟫`, with `j`
in the field of `X`, such that `T f ⟪j, n⟫` holds for some `j`-approximation `f`. Then `Y` is
defined by transfinite recursion along `X` with the step `Θ`.

Proof: by arithmetical transfinite induction on `j`, the approximations are consistent, total and
correct in every column (`approximation_step`). That all columns are correct is the claim. -/
theorem isTransfiniteRec_approximatedSet (hX : X ∈ 𝔐.sets) (hwo : WO X)
    (h : IsEffectiveStep Θ Ψ X) (hT : IsFiniteForm Θ T) (hS : IsFiniteForm Ψ S) :
    IsTransfiniteRec Θ X (approximatedSet X T S) := by
  have hY := approximatedSet_mem hT hS hX
  have key (j : 𝔐.N) : j ∈ field X →
      IsConsistentAt X T S j ∧ IsTotalAt X T S j ∧ IsCorrectAt X T S j := by
    refine transfinite_induction hX hwo.wf (P := fun j ↦ j ∈ field X →
        IsConsistentAt X T S j ∧ IsTotalAt X T S j ∧ IsCorrectAt X T S j)
      (fun j ih hj ↦ approximation_step hT hS hX hwo.lo h hj
        fun i hi ↦ ih i hi (hwo.lo.ordLT_left_mem_field hi)) j ?_
    have := hT.definable
    have := hS.definable
    have := isApproximation_definable hT hS hX
    unfold IsConsistentAt IsTotalAt IsCorrectAt IsPartOf colsBelow
    rm_definability
  intro j n
  rw [hT.iff _ (RCA₀.colsBelow_mem hX hY j)]
  refine ⟨fun hn ↦ ?_, fun ⟨hj, hn⟩ ↦ ((key j hj).2.2 n).2 hn⟩
  have hj : j ∈ field X := by simpa using hn.1
  exact ⟨hj, ((key j hj).2.2 n).1 hn⟩

/-- **`ACA₀` proves effective transfinite recursion**, by finite approximations ([Freund2020],
Theorem 5). [`ACA₀.etr`](##ReverseMath.ACA₀.etr) proves the same scheme by the recursion theorem.

Proof: the steps `Θ` and `Ψ` have finite forms (`exists_isFiniteForm`), and the set described by the
approximations is defined by the recursion (`isTransfiniteRec_approximatedSet`). -/
theorem etr_of_approximations : ETR 𝔐 := by
  intro Θ Ψ hΘ hΨ X hX hwo h
  obtain ⟨T, hT⟩ := exists_isFiniteForm hΘ
  obtain ⟨S, hS⟩ := exists_isFiniteForm hΨ
  exact ⟨_, approximatedSet_mem hT hS hX, isTransfiniteRec_approximatedSet hX hwo h hT hS⟩

end ACA₀

end ReverseMath
