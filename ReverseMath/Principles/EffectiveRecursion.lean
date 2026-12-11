module

public import ReverseMath.Principles.ATR
public import ReverseMath.Principles.UniversalFormula

/-!
# Effective transfinite recursion

A transfinite recursion along a well-ordering `X` builds a sequence of sets, each from the earlier
ones. The sequence is coded as one set `Y`, whose column `j` is `{n | ⟪j, n⟫ ∈ Y}`. The *step* of
the recursion is the rule that says which `n` belong to the column `j`, given the columns `i <_X j`.
These form the part `Yʲ` of `Y`, in the notation of [Simpson2009]. How strong a system has to be to
prove that `Y` exists depends on the step. For arbitrary arithmetical steps, this takes
[`ATR₀`](##ReverseMath.ATR₀). If the step is *effective*, that is, `Δ⁰₁` in the earlier columns,
then [`ACA₀`](##ReverseMath.ACA₀) is enough. This file proves the second statement, in the general
form of [Freund2020].

## Main definitions

* `Model.IsTransfiniteRec Θ X Y`: `Y` is defined by recursion along `X` with the step `Θ`: its
  column `j` is `{n | Θ Yʲ j n}`. `Model.IsTransfiniteRecBelow Θ X j Z`: the same below `j`.
* `Model.IsEffectiveStep Θ Ψ X`: `Ψ Z j n` is the negation of `Θ Z j n` whenever `Z` is defined by
  the recursion below `j`.
* `ETR`: the scheme of effective transfinite recursion. If `X` is a well-ordering, `Θ` and `Ψ` are
  `Σ⁰₁`, and `Θ` is an effective step with complement `Ψ` along `X`, then the recursion defines a
  set.

## Main results

* `ACA₀.exists_isTransfiniteRec`, `ACA₀.etr`: `ACA₀` proves effective transfinite recursion
  ([Freund2020], Theorem 5).
* `ACA₀.isEffectiveStep_iff_not`, `ACA₀.exists_isTransfiniteRec_not`: the same for the recursion
  with the `Π⁰₁` step `¬Ψ`, where the condition on `Θ` and `Ψ` refers to this recursion
  ([Freund2020], Remark 4).
* `ACA₀.isTransfiniteRec_unique`: a recursion defines at most one set, for any step.
* `RCA₀.atr_iff_exists_isTransfiniteRec`: for arithmetical steps, the same scheme is equivalent to
  `ATR` over `RCA₀`.
* `ACA₀.exists_fastGrowing`: an example, the fast-growing hierarchy of functions over any function
  of the model.

## Implementation notes

**When is a step effective?** A step is `Δ⁰₁` if a `Σ⁰₁` formula `φ(n, j, Z)` defines it and another
one, `ψ(n, j, Z)`, defines its complement. The obvious definition asks that `φ` and `ψ` are
complementary for all sets `Z`. [Freund2020] points out that this is too strict. In the fast-growing
hierarchy, the column `k + 1` is computed from the iterates of the function `F k`, whose graph is
the column `k`. Here `φ` says "some sequence of iterates ends in `m`", and `ψ` says "some sequence
of iterates ends in a number other than `m`". They are complementary if the column `k` is the graph
of a total function. But if the column `k` is empty, no sequence of iterates has a second entry, so
for `n > 0` both `φ` and `ψ` fail. So the condition is asked only for the sets `Z` that the
recursion itself produces below `j` ([Freund2020], Definition 2). By uniqueness there is at most one
such `Z`: the actual earlier columns.

**The scheme.** The paper states a scheme with one instance for each pair of formulas `φ`, `ψ`.
Here, as for [`ATR`](##ReverseMath.ATR), the formulas are Lean predicates `Θ Z j n` and `Ψ Z j n`.
A hypothesis says that each is defined by a `Σ⁰₁` formula with parameters, the same one for all `Z`
([`Model.UDefinable`](##ReverseMath.Model.UDefinable)). `rm_definability` proves this hypothesis.

**The proof** uses the recursion theorem
([`RCA₀.exists_fixedPoint_index`](##ReverseMath.RCA₀.exists_fixedPoint_index)), which the paper
mentions as another possibility. The paper's own proof, with finite approximations to `Y`, is in
[`Principles.RecursionApproximations`](##ReverseMath.Principles.RecursionApproximations). By the
recursion theorem, a `Σ⁰₁` predicate may be defined in terms of itself. This gives `Σ⁰₁` predicates
`P` and `N` that enumerate the elements and the non-elements of the column `j`, defined from their
own values in the columns below `j`. A transfinite induction shows that `N` is the complement of
`P`. `ACA₀` is used twice: the set enumerated by `P` exists by arithmetical comprehension, and the
statement of the induction is arithmetical. [Freund2020] leaves open whether `RCA₀` proves the
scheme.

## See also

* [`Principles.ATR`](##ReverseMath.Principles.ATR): arithmetical transfinite recursion.
* [`Principles.RecursionApproximations`](##ReverseMath.Principles.RecursionApproximations): another
  proof of `ETR` in `ACA₀`, by finite approximations.
* [`Principles.UniversalFormula`](##ReverseMath.Principles.UniversalFormula): the universal `Σ⁰₁`
  formula and the recursion theorem.

## References

* [Freund2020]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## Recursions along an ordering, and effective steps -/

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {Θ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop}
  {X Y Z : Set 𝔐.N} {j : 𝔐.N}

/-- `Y` is defined by transfinite recursion along `X` with the step `Θ`. Here `Θ Z j n` says that
`n` belongs to the column `j` if `Z` consists of the columns before it. So the column `j` of `Y` is
`{n | Θ Yʲ j n}` for `j` in the field of `X`, where `Yʲ` is the part of `Y` below `j`, and all other
columns are empty. This is the formula `H_φ(X, Y)` of [Freund2020], (1), with `Θ Z j n` for
`φ(n, j, Z)`. -/
def IsTransfiniteRec (Θ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop) (X Y : Set 𝔐.N) : Prop :=
  ∀ j n, ⟪j, n⟫ ∈ Y ↔ j ∈ field X ∧ Θ (colsBelow (OrdLT X) Y j) j n

/-- `Z` is defined by transfinite recursion with the step `Θ` along the part of `X` below `j`: its
column `i` is `{n | Θ Zⁱ i n}` for `i <_X j`, and all other columns are empty. This is `H_φ(X↾j, Z)`
of [Freund2020], where `X↾j` is the set of all `i <_X j`. -/
def IsTransfiniteRecBelow (Θ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop) (X : Set 𝔐.N) (j : 𝔐.N)
    (Z : Set 𝔐.N) : Prop :=
  ∀ i n, ⟪i, n⟫ ∈ Z ↔ OrdLT X i j ∧ Θ (colsBelow (OrdLT X) Z i) i n

/-- The step `Θ` is *effective* along `X`, with complement `Ψ`: if `Z` is the result of the
recursion below some `j` in the field of `X`, then `Ψ Z j n` is the negation of `Θ Z j n`, for all
`n`. If `Θ` and `Ψ` are both `Σ⁰₁`, this says that the column `j` is `Δ⁰₁` in the earlier columns.

This is condition (4) of [Freund2020], Definition 2. It asks nothing for other sets `Z`, which the
recursion never meets. So a proof of it may use what is known about the earlier columns, for example
that they are graphs of total functions. -/
def IsEffectiveStep (Θ Ψ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop) (X : Set 𝔐.N) : Prop :=
  ∀ j ∈ field X, ∀ Z ∈ 𝔐.sets, IsTransfiniteRecBelow Θ X j Z → ∀ n, Θ Z j n ↔ ¬Ψ Z j n

/-- If `Y` is defined by transfinite recursion along `X`, then its part below `j` is defined by the
same recursion below `j`. -/
lemma IsTransfiniteRec.colsBelow (hlo : LO X) (h : IsTransfiniteRec Θ X Y) (j : 𝔐.N) :
    IsTransfiniteRecBelow Θ X j (colsBelow (OrdLT X) Y j) := by
  intro i n
  rw [pair_mem_colsBelow, h]
  refine and_congr_right fun hi ↦ ?_
  rw [colsBelow_colsBelow hlo hi.mem, and_iff_right (hlo.ordLT_left_mem_field hi)]

end Model

open Model

/-- **Effective transfinite recursion** ([Freund2020], Definition 2), as a property of the model
`𝔐`: every recursion along a well-ordering with an effective `Σ⁰₁` step defines a set.

In detail, let `X` be a well-ordering of the model, and let `Θ Z j n` and `Ψ Z j n` be defined by
`Σ⁰₁` formulas with parameters. If the step `Θ` is effective along `X` with complement `Ψ`, then the
model has a set `Y` defined by transfinite recursion along `X` with the step `Θ`: its column `j` is
`{n | Θ Yʲ j n}` for every `j` in the field of `X`. -/
def ETR (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ Θ Ψ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop,
    𝔐.UDefinable (𝚺⁰ 1) (k := 2) (fun Z v ↦ Θ Z (v 0) (v 1)) →
    𝔐.UDefinable (𝚺⁰ 1) (k := 2) (fun Z v ↦ Ψ Z (v 0) (v 1)) →
    ∀ X ∈ 𝔐.sets, WO X → IsEffectiveStep Θ Ψ X → ∃ Y ∈ 𝔐.sets, IsTransfiniteRec Θ X Y

/-! ## Enumerating the columns and their complements

A `Σ⁰₁` step may ask which numbers are in the earlier columns and also which are not. An enumeration
of the elements answers only the first question. So the recursion theorem is used to define two
`Σ⁰₁` predicates of pairs `⟪j, n⟫` together: `P` enumerates the elements of the columns, and `N` the
non-elements. Their values at `j` are defined from the values of both below `j`. No well-foundedness
is needed here: it enters only when `N` is shown to be the complement of `P`. -/

namespace Model

section Enumerations

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- The universal `Σ⁰₁` formula relative to a set `S` that is given only by two enumerations: `P i`
says that `i ∈ S` has been enumerated, and `Q i` that `i ∉ S` has been enumerated. Where
`Sigma01Satisfied` asks for an initial segment of `S`, this formula asks for a binary sequence `a`
whose entries are all confirmed: an entry `1` at `i` by `P i`, and an entry `0` by `Q i`. -/
def SatisfiedFrom (P Q : 𝔐.N → Prop) (e n : 𝔐.N) : Prop :=
  ∃ a, (Seq a ∧ ∀ i < lh a, znth a i = 1 ∧ P i ∨ znth a i = 0 ∧ Q i) ∧
    PrenexSatisfied 𝚺 1 (n ∷ a ∷ π₂ e) (π₁ e)

/-- `SatisfiedFrom P Q e n` persists when `P` and `Q` are replaced by enumerations `P'` and `Q'` of
more numbers, because the sequence `a` stays confirmed. -/
lemma SatisfiedFrom.mono {P Q P' Q' : 𝔐.N → Prop} {e n : 𝔐.N} (hP : ∀ i, P i → P' i)
    (hQ : ∀ i, Q i → Q' i) : SatisfiedFrom P Q e n → SatisfiedFrom P' Q' e n := by
  rintro ⟨a, ⟨ha, h⟩, hn⟩
  exact ⟨a, ⟨ha, fun i hi ↦ (h i hi).imp (And.imp_right (hP i)) (And.imp_right (hQ i))⟩, hn⟩

/-- If `P` and `Q` enumerate exactly the elements and the non-elements of `S`, then `SatisfiedFrom`
is the universal formula for `S`, because the confirmed sequences are the initial segments of
`S`. -/
lemma satisfiedFrom_iff {P Q : 𝔐.N → Prop} {S : Set 𝔐.N} {e n : 𝔐.N}
    (hP : ∀ i, P i ↔ i ∈ S) (hQ : ∀ i, Q i ↔ i ∉ S) :
    SatisfiedFrom P Q e n ↔ Sigma01Satisfied S e n := by
  refine exists_congr fun a ↦ and_congr_left fun _ ↦ ?_
  rw [IsInitialSegment, IsBinarySeq, AgreesWith, and_assoc, ← forall₂_and]
  refine and_congr_right fun _ ↦ forall₂_congr fun i _ ↦ ?_
  rw [hP, hQ]
  by_cases hi : i ∈ S
  · simp only [hi, and_true, not_true, and_false, or_false, iff_true]
    exact ⟨fun h ↦ ⟨.inr h, h⟩, fun h ↦ h.2⟩
  · simp only [hi, and_true, not_false_eq_true, and_false, false_or, iff_false]
    exact ⟨fun h ↦ ⟨.inl h, by simp [h]⟩, fun h ↦ h.1.resolve_right h.2⟩

/-- `i` is enumerated as an element of `A ⊕ Yʲ`. The enumeration uses the set `C = A ⊕ X` and the
index `e`, for which the universal formula at `⟪1, p⟫` stands for `p ∈ Y`. An even number `2p` is
enumerated if `p ∈ A`. An odd number `2p + 1` with `p = ⟪i', n⟫` is enumerated if `i' <_X j` and the
universal formula with the index `e` holds at `⟪1, p⟫`. -/
private def MemBelow (C : Set 𝔐.N) (e j i : 𝔐.N) : Prop :=
  ∃ p ≤ i, i = p + p ∧ p + p ∈ C ∨ i = p + p + 1 ∧
    (⟪π₁ p, j⟫ + ⟪π₁ p, j⟫ + 1 ∈ C ∧ π₁ p ≠ j) ∧ Sigma01Satisfied C e ⟪1, p⟫

/-- `i` is enumerated as a non-element of `A ⊕ Yʲ`, for `C = A ⊕ X` and an index `e` for which the
universal formula at `⟪0, p⟫` stands for `p ∉ Y`. An even number `2p` is enumerated if `p ∉ A`. An
odd number `2p + 1` with `p = ⟪i', n⟫` is enumerated if `i' <_X j` fails or the universal formula
with the index `e` holds at `⟪0, p⟫`. -/
private def NotMemBelow (C : Set 𝔐.N) (e j i : 𝔐.N) : Prop :=
  ∃ p ≤ i, i = p + p ∧ p + p ∉ C ∨ i = p + p + 1 ∧
    (¬(⟪π₁ p, j⟫ + ⟪π₁ p, j⟫ + 1 ∈ C ∧ π₁ p ≠ j) ∨ Sigma01Satisfied C e ⟪0, p⟫)

/-- The property to which the recursion theorem is applied, in the proof of `exists_enumerations`,
is defined by a `Σ⁰₁` formula without set parameters. Here `v 0` is the index `e`, and `v 1` is the
number `⟪b, ⟪j, n⟫⟫`. -/
private lemma satisfiedFrom_definable (c : 𝔐.N) :
    (𝔐.withSets ∅).UDefinable (k := 2) (𝚺⁰ 1) fun C v ↦
      SatisfiedFrom (MemBelow (𝔐 := 𝔐) C (v 0) (π₁ (π₂ (v 1))))
        (NotMemBelow (𝔐 := 𝔐) C (v 0) (π₁ (π₂ (v 1)))) c (v 1) := by
  have hU : (𝔐.withSets ∅).DefinableFamily (m := 1) (k := 2) (𝚺⁰ 1) fun V v ↦
      Sigma01Satisfied (𝔐 := 𝔐) (V 0) (v 0) (v 1) :=
    sigma01Satisfied_definableFamily (𝔐 := 𝔐.withSets ∅)
  have hcons : DefinableFn (𝔐 := 𝔐.withSets ∅) fun v : Fin 2 → 𝔐.N ↦ v 0 ∷ v 1 :=
    adjoin_definableFn (𝔐 := 𝔐.withSets ∅)
  have hprenex := prenexSatisfied_definable (𝔐 := 𝔐.withSets ∅)
  unfold SatisfiedFrom MemBelow NotMemBelow
  rm_definability

/-- Every number is even or odd. -/
lemma exists_eq_double (i : 𝔐.N) : ∃ p ≤ i, i = p + p ∨ i = p + p + 1 := by
  obtain ⟨p, rfl | rfl⟩ := even_or_odd i
  · exact ⟨p, by simp [two_mul], .inl (two_mul p)⟩
  · exact ⟨p, by simp [two_mul, add_assoc], .inr (by rw [two_mul])⟩

/-- Suppose that `Z` consists of the pairs `p = ⟪i', n⟫` such that `i' <_X j` and the universal
formula with the index `e` holds at `⟪1, p⟫`. Then `MemBelow` enumerates the elements of
`A ⊕ Z`. -/
private lemma memBelow_iff {A X Z : Set 𝔐.N} {e j : 𝔐.N}
    (h : ∀ p, OrdLT X (π₁ p) j ∧ Sigma01Satisfied (RCA₀.join A X) e ⟪1, p⟫ ↔ p ∈ Z) (i : 𝔐.N) :
    MemBelow (RCA₀.join A X) e j i ↔ i ∈ RCA₀.join A Z := by
  constructor
  · rintro ⟨p, -, ⟨rfl, hp⟩ | ⟨rfl, hp⟩⟩
    · simpa using hp
    · simpa using (h p).1 (by simpa [OrdLT] using hp)
  · intro hi
    obtain ⟨p, hpi, rfl | rfl⟩ := exists_eq_double i
    · exact ⟨p, hpi, .inl ⟨rfl, by simpa using hi⟩⟩
    · exact ⟨p, hpi, .inr ⟨rfl, by simpa [OrdLT] using (h p).2 (by simpa using hi)⟩⟩

/-- Suppose that a pair `p = ⟪i', n⟫` is outside `Z` iff `i' <_X j` fails or the universal formula
with the index `e` holds at `⟪0, p⟫`. Then `NotMemBelow` enumerates the non-elements of `A ⊕ Z`. -/
private lemma notMemBelow_iff {A X Z : Set 𝔐.N} {e j : 𝔐.N}
    (h : ∀ p, ¬OrdLT X (π₁ p) j ∨ Sigma01Satisfied (RCA₀.join A X) e ⟪0, p⟫ ↔ p ∉ Z) (i : 𝔐.N) :
    NotMemBelow (RCA₀.join A X) e j i ↔ i ∉ RCA₀.join A Z := by
  constructor
  · rintro ⟨p, -, ⟨rfl, hp⟩ | ⟨rfl, hp⟩⟩
    · simpa using hp
    · simpa using (h p).1 (by simpa only [OrdLT, RCA₀.double_add_one_mem_join] using hp)
  · intro hi
    obtain ⟨p, hpi, rfl | rfl⟩ := exists_eq_double i
    · exact ⟨p, hpi, .inl ⟨rfl, by simpa using hi⟩⟩
    · exact ⟨p, hpi, .inr ⟨rfl, by
        simpa only [OrdLT, RCA₀.double_add_one_mem_join] using (h p).2 (by simpa using hi)⟩⟩

/-- **Enumerating a recursion.** For `Σ⁰₁` steps `Θ` and `Ψ`, there are `Σ⁰₁` predicates `P` and `N`
of pairs that follow these steps. Let `j` be a number and `Z` a set of the model that has elements
only in the columns below `j`. If, in these columns, `P` enumerates the elements of `Z` and `N` the
non-elements, then `P ⟪j, n⟫ ↔ Θ Z j n` and `N ⟪j, n⟫ ↔ Ψ Z j n` for all `n`.

Proof:
1. *One formula for both steps.* Let the set `A` code the set parameters of `Θ` and `Ψ`. There is an
   index `c` such that the universal formula for the set `A ⊕ Z` and the index `c` says `Θ Z j n` at
   `⟪1, ⟪j, n⟫⟫` and `Ψ Z j n` at `⟪0, ⟪j, n⟫⟫`.
2. *Enumerations instead of `Z`.* This formula holds iff it holds for some initial segment of
   `A ⊕ Z`. An initial segment can be recognized from enumerations of the elements and the
   non-elements of `A ⊕ Z` (`SatisfiedFrom`).
3. *The recursion theorem.* Take these enumerations from the property that is being defined: there
   is an index `e` for the property "the formula with the index `c` holds at `⟪b, ⟪j, n⟫⟫` for some
   sequence whose entries are confirmed by the enumerations with the index `e` below `j`"
   (`MemBelow`, `NotMemBelow`).
4. Let `P p` and `N p` say that `⟪1, p⟫` and `⟪0, p⟫` have this property. -/
private lemma exists_enumerations {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets)
    {Θ Ψ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hΘ : 𝔐.UDefinable (𝚺⁰ 1) (k := 2) fun Z v ↦ Θ Z (v 0) (v 1))
    (hΨ : 𝔐.UDefinable (𝚺⁰ 1) (k := 2) fun Z v ↦ Ψ Z (v 0) (v 1)) :
    ∃ P N : 𝔐.N → Prop, 𝔐.DefinablePred (𝚺⁰ 1) P ∧ 𝔐.DefinablePred (𝚺⁰ 1) N ∧
      ∀ j, ∀ Z ∈ 𝔐.sets, (∀ p, OrdLT X (π₁ p) j ∧ P p ↔ p ∈ Z) →
        (∀ p, ¬OrdLT X (π₁ p) j ∨ N p ↔ p ∉ Z) →
        ∀ n, (P ⟪j, n⟫ ↔ Θ Z j n) ∧ (N ⟪j, n⟫ ↔ Ψ Z j n) := by
  obtain ⟨A, hA, c, hc⟩ := RCA₀.exists_index_join (𝔐 := 𝔐) (Θ := fun Z q ↦
    π₁ q = 1 ∧ Θ Z (π₁ (π₂ q)) (π₂ (π₂ q)) ∨ π₁ q = 0 ∧ Ψ Z (π₁ (π₂ q)) (π₂ (π₂ q)))
    (by rm_definability)
  obtain ⟨e, he⟩ := RCA₀.exists_fixedPoint_index (𝔐 := 𝔐)
    (Φ := fun C e q ↦ SatisfiedFrom (MemBelow C e (π₁ (π₂ q))) (NotMemBelow C e (π₁ (π₂ q))) c q)
    (satisfiedFrom_definable c)
  have hC : RCA₀.join A X ∈ 𝔐.sets := RCA₀.join_mem hA hX
  have hU := sigma01Satisfied_definable hC
  refine ⟨fun p ↦ Sigma01Satisfied (RCA₀.join A X) e ⟪1, p⟫,
    fun p ↦ Sigma01Satisfied (RCA₀.join A X) e ⟪0, p⟫, by rm_definability, by rm_definability,
    fun j Z hZ hP hN n ↦ ?_⟩
  have key (b : 𝔐.N) := (he _ hC ⟪b, ⟪j, n⟫⟫).trans
    ((satisfiedFrom_iff (by simpa using memBelow_iff hP)
      (by simpa using notMemBelow_iff hN)).trans (hc Z hZ _).symm)
  exact ⟨(key 1).trans (by simp), (key 0).trans (by simp)⟩

end Enumerations

end Model

/-! ## The recursion in `ACA₀` -/

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {X Y Y' : Set 𝔐.N} {Θ Ψ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop}

/-- **Effective transfinite recursion in `ACA₀`** ([Freund2020], Theorem 5): let `X` be a
well-ordering, and let the step `Θ` be `Σ⁰₁` and effective along `X`, with a `Σ⁰₁` complement `Ψ`.
Then the model has a set `Y` defined by transfinite recursion along `X` with the step `Θ`.

Proof: take the `Σ⁰₁` predicates `P` and `N` of `exists_enumerations`. By arithmetical
comprehension, the pairs `⟪j, n⟫` with `j` in the field of `X` and `P ⟪j, n⟫` form a set `Y`.
1. *If `N` is the complement of `P` in all columns below `j`, then `P ⟪j, n⟫ ↔ Θ Yʲ j n` and
   `N ⟪j, n⟫ ↔ Ψ Yʲ j n`* (`hcol`). For then, in these columns, `P` enumerates the elements of `Yʲ`
   and `N` the non-elements.
2. *`N` is the complement of `P` in every column `j` in the field of `X`* (`hcompl`), by
   arithmetical transfinite induction. If this holds below `j`, then by step 1 for the columns below
   `j`, `Yʲ` is the result of the recursion below `j`. Since the step is effective, `Ψ Yʲ j n` is
   the negation of `Θ Yʲ j n`. By step 1 for `j`, `N ⟪j, n⟫` is the negation of `P ⟪j, n⟫`.
3. By steps 1 and 2, the column `j` of `Y` is `{n | Θ Yʲ j n}` for every `j` in the field of `X`. -/
theorem exists_isTransfiniteRec (hX : X ∈ 𝔐.sets) (hwo : WO X) (h : IsEffectiveStep Θ Ψ X)
    (hΘ : 𝔐.UDefinable (𝚺⁰ 1) (k := 2) fun Z v ↦ Θ Z (v 0) (v 1) := by rm_definability)
    (hΨ : 𝔐.UDefinable (𝚺⁰ 1) (k := 2) fun Z v ↦ Ψ Z (v 0) (v 1) := by rm_definability) :
    ∃ Y ∈ 𝔐.sets, IsTransfiniteRec Θ X Y := by
  obtain ⟨P, N, hP, hN, hPN⟩ := exists_enumerations hX hΘ hΨ
  let Y : Set 𝔐.N := {p | π₁ p ∈ field X ∧ P p}
  have hY : Y ∈ 𝔐.sets := ACA₀.setOf_mem
  have hcol (j : 𝔐.N) (hj : ∀ i, OrdLT X i j → ∀ n, N ⟪i, n⟫ ↔ ¬P ⟪i, n⟫) (n : 𝔐.N) :
      (P ⟪j, n⟫ ↔ Θ (colsBelow (OrdLT X) Y j) j n) ∧
        (N ⟪j, n⟫ ↔ Ψ (colsBelow (OrdLT X) Y j) j n) := by
    refine hPN j _ (RCA₀.colsBelow_mem hX hY j) (fun p ↦ ?_) (fun p ↦ ?_) n
    · rw [mem_colsBelow]
      exact and_congr_right fun hp ↦ (and_iff_right (hwo.lo.ordLT_left_mem_field hp)).symm
    · rw [mem_colsBelow, not_and_or]
      refine or_congr_right' fun hp ↦ ?_
      have hp := not_not.1 hp
      have := hj _ hp (π₂ p)
      rw [pair_unpair] at this
      rw [this, not_iff_not]
      exact (and_iff_right (hwo.lo.ordLT_left_mem_field hp)).symm
  have hcompl (j : 𝔐.N) : j ∈ field X → ∀ n, N ⟪j, n⟫ ↔ ¬P ⟪j, n⟫ := by
    refine transfinite_induction hX hwo.wf (P := fun j ↦ j ∈ field X → ∀ n, N ⟪j, n⟫ ↔ ¬P ⟪j, n⟫)
      (fun j ih hj n ↦ ?_) j
    have ih (i) (hi : OrdLT X i j) := ih i hi (hwo.lo.ordLT_left_mem_field hi)
    have hbelow : IsTransfiniteRecBelow Θ X j (colsBelow (OrdLT X) Y j) := fun i m ↦ by
      rw [pair_mem_colsBelow]
      refine and_congr_right fun hi ↦ ?_
      rw [colsBelow_colsBelow hwo.lo hi.mem,
        ← (hcol i (fun i' hi' ↦ ih i' (hwo.lo.ordLT_trans hi' hi)) m).1]
      simpa [Y] using fun _ ↦ hwo.lo.ordLT_left_mem_field hi
    obtain ⟨h₁, h₀⟩ := hcol j ih n
    rw [h₁, h₀, h j hj _ (RCA₀.colsBelow_mem hX hY j) hbelow n, not_not]
  refine ⟨Y, hY, fun j n ↦ ?_⟩
  simp only [Y, Set.mem_ofPred_eq, pi₁_pair]
  exact and_congr_right fun _ ↦
    (hcol j (fun i hi ↦ hcompl i (hwo.lo.ordLT_left_mem_field hi)) n).1

/-- **`ACA₀` proves effective transfinite recursion** ([Freund2020], Theorem 5): the scheme `ETR`
holds in every model of `ACA₀`. -/
theorem etr : ETR 𝔐 :=
  fun _ _ hΘ hΨ _ hX hwo h ↦ exists_isTransfiniteRec hX hwo h hΘ hΨ

/-- Changing the step of a recursion: let `Θ` and `Θ'` be arithmetical steps that agree on every set
`Z` defined by the recursion with the step `Θ'` below some `j` in the field of `X`. Then every set
`Z` defined by the recursion with the step `Θ` below `j` is also defined by the recursion with the
step `Θ'` below `j`.

Proof: by arithmetical transfinite induction on `i <_X j`, the steps `Θ` and `Θ'` agree on the part
`Zⁱ` of `Z`, so they compute the same column `i`. If this holds below `i`, then `Zⁱ` is the result
of the recursion with the step `Θ'` below `i`. So `Θ` and `Θ'` agree on `Zⁱ` by assumption. -/
private lemma isTransfiniteRecBelow_congr {Θ' : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop} {Z : Set 𝔐.N}
    {j : 𝔐.N}
    (hX : X ∈ 𝔐.sets) (hwo : WO X)
    (hΘ : 𝔐.UDefinable .arith (k := 2) fun Z v ↦ Θ Z (v 0) (v 1))
    (hΘ' : 𝔐.UDefinable .arith (k := 2) fun Z v ↦ Θ' Z (v 0) (v 1))
    (h : ∀ j ∈ field X, ∀ Z ∈ 𝔐.sets, IsTransfiniteRecBelow Θ' X j Z → ∀ n, Θ Z j n ↔ Θ' Z j n)
    (hZ : Z ∈ 𝔐.sets) (hrec : IsTransfiniteRecBelow Θ X j Z) : IsTransfiniteRecBelow Θ' X j Z := by
  have key (i : 𝔐.N) : OrdLT X i j →
      ∀ n, Θ (colsBelow (OrdLT X) Z i) i n ↔ Θ' (colsBelow (OrdLT X) Z i) i n := by
    refine transfinite_induction hX hwo.wf (P := fun i ↦ OrdLT X i j →
      ∀ n, Θ (colsBelow (OrdLT X) Z i) i n ↔ Θ' (colsBelow (OrdLT X) Z i) i n) (fun i ih hi ↦ ?_) i
    refine h i (hwo.lo.ordLT_left_mem_field hi) _ (RCA₀.colsBelow_mem hX hZ i) fun i' n ↦ ?_
    rw [pair_mem_colsBelow]
    refine and_congr_right fun hi' ↦ ?_
    have hi'j := hwo.lo.ordLT_trans hi' hi
    rw [hrec, colsBelow_colsBelow hwo.lo hi'.mem, and_iff_right hi'j, ih i' hi' hi'j]
  exact fun i n ↦ (hrec i n).trans (and_congr_right fun hi ↦ key i hi n)

/-- **Effective steps in terms of the complement** ([Freund2020], Remark 4). `IsEffectiveStep Θ Ψ X`
asks that `Θ Z j n` and `¬Ψ Z j n` are equivalent for the sets `Z` that the recursion with the step
`Θ` produces. In `ACA₀`, one may ask this instead for the sets that the recursion with the step `¬Ψ`
produces: for arithmetical `Θ` and `Ψ` and a well-ordering `X`, the two conditions are equivalent.

Proof: under each of the conditions, the two recursions produce the same sets below every `j`
(`isTransfiniteRecBelow_congr`). -/
theorem isEffectiveStep_iff_not (hX : X ∈ 𝔐.sets) (hwo : WO X)
    (hΘ : 𝔐.UDefinable .arith (k := 2) fun Z v ↦ Θ Z (v 0) (v 1) := by rm_definability)
    (hΨ : 𝔐.UDefinable .arith (k := 2) fun Z v ↦ Ψ Z (v 0) (v 1) := by rm_definability) :
    IsEffectiveStep Θ Ψ X ↔ ∀ j ∈ field X, ∀ Z ∈ 𝔐.sets,
      IsTransfiniteRecBelow (fun Z j n ↦ ¬Ψ Z j n) X j Z → ∀ n, Θ Z j n ↔ ¬Ψ Z j n := by
  have hΨ' : 𝔐.UDefinable .arith (k := 2) fun Z v ↦ ¬Ψ Z (v 0) (v 1) := by rm_definability
  refine ⟨fun h j hj Z hZ hrec ↦ h j hj Z hZ ?_, fun h j hj Z hZ hrec ↦ h j hj Z hZ ?_⟩
  · exact isTransfiniteRecBelow_congr hX hwo hΨ' hΘ
      (fun j hj Z hZ hrec n ↦ (h j hj Z hZ hrec n).symm) hZ hrec
  · exact isTransfiniteRecBelow_congr hX hwo hΘ hΨ' h hZ hrec

/-- **Effective transfinite recursion with a `Π⁰₁` step** ([Freund2020], Remark 4): let `X` be a
well-ordering and let `Θ` and `Ψ` be `Σ⁰₁`. Suppose that `Θ Z j n` and `¬Ψ Z j n` are equivalent for
every set `Z` defined by the recursion with the step `¬Ψ` below some `j` in the field of `X`. Then
the recursion with the step `¬Ψ` along `X` defines a set.

Proof: by `isEffectiveStep_iff_not`, the step `Θ` is effective with complement `Ψ`. So the recursion
with the step `Θ` defines a set, and this set is also defined by the recursion with the step
`¬Ψ`. -/
theorem exists_isTransfiniteRec_not (hX : X ∈ 𝔐.sets) (hwo : WO X)
    (h : ∀ j ∈ field X, ∀ Z ∈ 𝔐.sets,
      IsTransfiniteRecBelow (fun Z j n ↦ ¬Ψ Z j n) X j Z → ∀ n, Θ Z j n ↔ ¬Ψ Z j n)
    (hΘ : 𝔐.UDefinable (𝚺⁰ 1) (k := 2) fun Z v ↦ Θ Z (v 0) (v 1) := by rm_definability)
    (hΨ : 𝔐.UDefinable (𝚺⁰ 1) (k := 2) fun Z v ↦ Ψ Z (v 0) (v 1) := by rm_definability) :
    ∃ Y ∈ 𝔐.sets, IsTransfiniteRec (fun Z j n ↦ ¬Ψ Z j n) X Y := by
  have heff : IsEffectiveStep Θ Ψ X := (isEffectiveStep_iff_not hX hwo).2 h
  obtain ⟨Y, hY, hrec⟩ := exists_isTransfiniteRec hX hwo heff
  exact ⟨Y, hY, fun j n ↦ (hrec j n).trans (and_congr_right fun hj ↦
    heff j hj _ (RCA₀.colsBelow_mem hX hY j) (hrec.colsBelow hwo.lo j) n)⟩

/-- **Uniqueness**: in `ACA₀`, at most one set of the model is defined by transfinite recursion
along a well-founded `X` with a given step `Θ`. The step may be any predicate, definable or not
([Freund2020], after (1)). -/
theorem isTransfiniteRec_unique (hX : X ∈ 𝔐.sets) (hwf : WF X) (hY : Y ∈ 𝔐.sets)
    (hY' : Y' ∈ 𝔐.sets) (h : IsTransfiniteRec Θ X Y) (h' : IsTransfiniteRec Θ X Y') : Y = Y' :=
  eq_of_mem_iff_colsBelow hX hwf hY hY' h h'

end ACA₀

/-! ## Arithmetical steps -/

/-- **Transfinite recursion with arithmetical steps is `ATR`**: over `RCA₀`, the scheme `ATR` holds
iff every recursion along a well-ordering with an arithmetical step `Θ` defines a set. The two sides
differ in that the step of `ATR` does not receive the index `j` of the column it defines.

So `ACA₀` does not prove recursion with arithmetical steps
([`not_aca₀_entails_atr₀`](##ReverseMath.not_aca₀_entails_atr₀)), although it proves recursion with
effective steps ([`ACA₀.etr`](##ReverseMath.ACA₀.etr)). -/
theorem RCA₀.atr_iff_exists_isTransfiniteRec {𝔐 : Model.{u}} [RCA₀ 𝔐] :
    ATR 𝔐 ↔ ∀ Θ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop,
      𝔐.UDefinable .arith (k := 2) (fun Z v ↦ Θ Z (v 0) (v 1)) →
      ∀ X ∈ 𝔐.sets, WO X → ∃ Y ∈ 𝔐.sets, IsTransfiniteRec Θ X Y := by
  refine ⟨fun h Θ hΘ X hX hwo ↦ ?_, fun h Θ hΘ X hX hwo ↦ ?_⟩
  · have := RCA₀.atr₀_iff.2 h
    exact ATR₀.exists_transfiniteRec hX hwo hΘ
  · exact h (fun Z _ n ↦ Θ Z n) (by rm_definability) X hX hwo

/-! ## Example: the fast-growing hierarchy -/

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- `m` is the value at `n` of the `n`-th iterate of the function whose graph is the column `k` of
`Z`: there is a sequence `s₀ = n, s₁, …, sₙ = m` in which each entry after the first is the value of
the function at the entry before it. If the column `k` is not the graph of a total function, there
may be no such `m`, or several. -/
private def IsIterate (Z : Set 𝔐.N) (k n m : 𝔐.N) : Prop :=
  ∃ s, Seq s ∧ lh s = n + 1 ∧ znth s 0 = n ∧
    (∀ i < n, ⟪k, ⟪znth s i, znth s (i + 1)⟫⟫ ∈ Z) ∧ znth s n = m

/-- The step of the recursion that defines the fast-growing hierarchy over `g`: `m` is the value at
`n` of the function with the index `k`, computed from the columns `Z` below `k`. For `k = 0` the
value is `g n`. For `k = k' + 1` it is the value at `n` of the `n`-th iterate of the function whose
graph is the column `k'`. -/
private def FastGrowingStep (g : 𝔐.N → 𝔐.N) (Z : Set 𝔐.N) (k n m : 𝔐.N) : Prop :=
  k = 0 ∧ m = g n ∨ ∃ k' < k, k = k' + 1 ∧ IsIterate Z k' n m

/-- If the column `k` of `Z` is the graph of a total function, then for every `n` its `n`-th iterate
has exactly one value at `n`. A sequence of iterates exists by primitive recursion, and any two
agree by induction along the sequence. -/
private lemma existsUnique_isIterate {Z : Set 𝔐.N} (hZ : Z ∈ 𝔐.sets) {k : 𝔐.N}
    (h : ∀ n, ∃! m, ⟪k, ⟪n, m⟫⟫ ∈ Z) (n : 𝔐.N) : ∃! m, IsIterate Z k n m := by
  obtain ⟨f, hf, hfZ⟩ := RCA₀.exists_fun_of_sigma01 (R := fun n m ↦ ⟪k, ⟪n, m⟫⟫ ∈ Z)
    fun n ↦ (h n).exists
  obtain ⟨F, hF, hF0, hFS⟩ := RCA₀.primrec n (g := fun _ x ↦ f x)
  obtain ⟨s, hs, hl, hsF⟩ := RCA₀.exists_seq (f := F) (n + 1)
  refine ⟨F n, ⟨s, hs, hl, by rw [hsF 0 (by simp), hF0], fun i hi ↦ ?_, hsF n (by simp)⟩, ?_⟩
  · rw [hsF i (hi.trans (by simp)), hsF (i + 1) (by simpa using hi), hFS]
    exact hfZ _
  · rintro m ⟨t, -, -, ht0, ht, rfl⟩
    have key (i : 𝔐.N) : i ≤ n → znth t i = F i :=
      RCA₀.induction (P := fun i ↦ i ≤ n → znth t i = F i) (fun _ ↦ ht0.trans hF0.symm)
        (fun i ih hi ↦ by
          have hi := succ_le_iff_lt.1 hi
          have := ht i hi
          rw [ih hi.le] at this
          rw [hFS]
          exact (h _).unique this (hfZ _)) i
    exact key n le_rfl

/-- The step of the fast-growing hierarchy gives exactly one value `m` for every `n` if all earlier
columns are graphs of total functions. -/
private lemma existsUnique_fastGrowingStep (g : 𝔐.N → 𝔐.N) {Z : Set 𝔐.N} (hZ : Z ∈ 𝔐.sets)
    {k : 𝔐.N} (h : ∀ i < k, ∀ n, ∃! m, ⟪i, ⟪n, m⟫⟫ ∈ Z) (n : 𝔐.N) :
    ∃! m, FastGrowingStep g Z k n m := by
  rcases zero_or_succ k with rfl | ⟨k, rfl⟩
  · simp [FastGrowingStep]
  · simpa [FastGrowingStep] using existsUnique_isIterate hZ (h k (by simp)) n

/-- If `Z` is the result of the recursion for the fast-growing hierarchy below `k`, then its columns
`i < k` are graphs of total functions, by induction on `i`. (`leSet` is the ordering `≤` of the
numbers of the model.) -/
private lemma existsUnique_column (g : 𝔐.N → 𝔐.N) {k : 𝔐.N} {Z : Set 𝔐.N} (hZ : Z ∈ 𝔐.sets)
    (h : IsTransfiniteRecBelow (fun Z k p ↦ FastGrowingStep g Z k (π₁ p) (π₂ p)) leSet k Z)
    (i : 𝔐.N) : i < k → ∀ n, ∃! m, ⟪i, ⟪n, m⟫⟫ ∈ Z := by
  refine transfinite_induction RCA₀.leSet_mem RCA₀.wo_leSet.wf
    (P := fun i ↦ i < k → ∀ n, ∃! m, ⟪i, ⟪n, m⟫⟫ ∈ Z) (fun i ih hi n ↦ ?_) i
  simp only [h i, ordLT_leSet, hi, true_and, pi₁_pair, pi₂_pair]
  refine existsUnique_fastGrowingStep g (RCA₀.colsBelow_mem RCA₀.leSet_mem hZ i)
    (fun i' hi' n ↦ ?_) n
  simpa [ordLT_leSet, hi'] using ih i' (ordLT_leSet.2 hi') (hi'.trans hi) n

/-- **The fast-growing hierarchy** over a function `g` of the model: the model has a function `F` of
two variables with `F 0 = g` and `F (k + 1) n = F k (F k (⋯ (F k n)))`, with `n` applications of
`F k`. The iteration is stated with the sequence `s` of the intermediate values: it starts with `n`,
each further entry is `F k` of the one before, and the entry `n` is `F (k + 1) n`. (The usual
hierarchy starts from `g n = n + 1`.)

This is the example of [Freund2020], Examples 1 and 3, for an arbitrary `g`. It is a recursion along
the numbers of the model, whose column `k` is the graph of `F k`. The graph of `F (k + 1)` is
defined by the `Σ⁰₁` formula "some sequence of iterates ends in `m`", and its complement by "some
sequence of iterates ends in a number other than `m`". These are complementary if the column `k` is
the graph of a total function, but not for an arbitrary column `k`. The step is nevertheless
effective in the sense of [`Model.IsEffectiveStep`](##ReverseMath.Model.IsEffectiveStep), because
the columns that the recursion produces are graphs of total functions, by induction on `k`. -/
theorem exists_fastGrowing {g : 𝔐.N → 𝔐.N} (hg : g ∈ 𝔐.funs) :
    ∃ F : 𝔐.N → 𝔐.N → 𝔐.N, (fun p ↦ F (π₁ p) (π₂ p)) ∈ 𝔐.funs ∧ F 0 = g ∧
      ∀ k n, ∃ s, Seq s ∧ lh s = n + 1 ∧ znth s 0 = n ∧
        (∀ i < n, znth s (i + 1) = F k (znth s i)) ∧ znth s n = F (k + 1) n := by
  let Θ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop := fun Z k p ↦ FastGrowingStep g Z k (π₁ p) (π₂ p)
  let Ψ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop :=
    fun Z k p ↦ ∃ m, m ≠ π₂ p ∧ FastGrowingStep g Z k (π₁ p) m
  have heff : IsEffectiveStep Θ Ψ leSet := by
    intro k _ Z hZ h p
    obtain ⟨m, hm, huniq⟩ := existsUnique_fastGrowingStep g hZ (existsUnique_column g hZ h) (π₁ p)
    refine ⟨fun hp ⟨m', hne, hm'⟩ ↦ hne ((huniq _ hm').trans (huniq _ hp).symm), fun hp ↦ ?_⟩
    have : m = π₂ p := by_contra fun hne ↦ hp ⟨m, hne, hm⟩
    rwa [this] at hm
  obtain ⟨Y, hY, h⟩ := exists_isTransfiniteRec RCA₀.leSet_mem RCA₀.wo_leSet heff
    (by unfold Θ FastGrowingStep IsIterate; rm_definability)
    (by unfold Ψ FastGrowingStep IsIterate; rm_definability)
  have hYtotal (k n : 𝔐.N) : ∃! m, ⟪k, ⟪n, m⟫⟫ ∈ Y := by
    simpa [ordLT_leSet] using existsUnique_column g (RCA₀.colsBelow_mem RCA₀.leSet_mem hY _)
      (h.colsBelow RCA₀.wo_leSet.lo (k + 1)) k (by simp) n
  choose F hF hFuniq using hYtotal
  have hstep (k n : 𝔐.N) : FastGrowingStep g (colsBelow (OrdLT leSet) Y k) k n (F k n) := by
    simpa [Θ] using ((h k _).1 (hF k n)).2
  refine ⟨F, ?_, funext fun n ↦ ?_, fun k n ↦ ?_⟩
  · refine RCA₀.fun_mem ?_
    have : (𝔐.DefinableRel (𝚺⁰ 1) fun m p ↦ ⟪π₁ p, ⟪π₂ p, m⟫⟫ ∈ Y) := by rm_definability
    exact this.of_iff fun v ↦ ⟨fun hv ↦ hFuniq _ _ _ hv, fun hv ↦ hv ▸ hF _ _⟩
  · simpa [FastGrowingStep] using hstep 0 n
  · obtain ⟨s, hs, hl, h0, hsucc, hn⟩ : IsIterate (colsBelow (OrdLT leSet) Y (k + 1)) k n
        (F (k + 1) n) := by simpa [FastGrowingStep] using hstep (k + 1) n
    exact ⟨s, hs, hl, h0, fun i hi ↦ hFuniq _ _ _ (pair_mem_colsBelow.1 (hsucc i hi)).2, hn⟩

end ACA₀

end ReverseMath
