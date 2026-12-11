module

public import ReverseMath.Model.Uniform
public import ReverseMath.Model.WithSets
public import ReverseMath.Principles.Trees
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General

/-!
# The universal `Σ⁰₁` formula with a set variable

A `Σ⁰₁` formula `Θ(X, n)` with a set variable `X` states a property of the number `n` relative to
`X`. For example, `∃ m, ⟪m, n⟫ ∈ X` says that `n` is the second component of a pair in `X`. In a
model of [`RCA₀`](##ReverseMath.RCA₀), one `Σ⁰₁` formula `U(X, e, n)` enumerates all these
properties ([Simpson2009], Definition VII.1.3, in `Π⁰₁` form): each `Θ` has an *index*, a number `e`
of the model with `Θ(X, n) ↔ U(X, e, n)` for all sets `X` of the model and all `n`. The formula `U`
is called *universal*. It is the basis of the Turing jump
([`Principles.TuringJump`](##ReverseMath.Principles.TuringJump)).

## Main definitions

* `Model.IsInitialSegment a X`: the number `a` codes a finite initial segment of the characteristic
  function of `X`.
* `Model.Sigma01Satisfied X e n`: the universal formula `U(X, e, n)`.

## Main results

* `Model.sigma01Satisfied_definableFamily`: the universal formula is itself `Σ⁰₁`, without set
  parameters.
* `RCA₀.exists_index`: every family `Θ X n` defined by a `Σ⁰₁` formula without set parameters has an
  index.
* `RCA₀.exists_index_param`: if the family also depends on a number `u`, its index is an explicit
  function of `u` (the s-m-n theorem of computability theory).
* `RCA₀.exists_fixedPoint_index`: Kleene's recursion theorem. A `Σ⁰₁` property may be defined in
  terms of its own index: for every `Σ⁰₁` formula `Φ(X, e, n)` without set parameters there is an
  `e` with `U(X, e, n) ↔ Φ(X, e, n)`.
* `RCA₀.exists_index_of_definable`: every predicate that is `Σ⁰₁` in a set `X` has an index.
* `Model.exists_one_parameter`: one set parameter suffices. A family `Θ X v` defined by a `Σ⁰ₛ` or
  `Π⁰ₛ` formula with any set parameters is a family of the same class without set parameters,
  applied to the join `A ⊕ X`, where the set `A` codes the parameters. The join has the even part
  `A` and the odd part `X`.
* `Model.exists_one_parameter_of_join_mem`: the same for a family `𝓢` of sets that is closed under
  joins. If the parameters are in `𝓢`, then so is `A`.
* `Model.exists_arith_one_parameter`: the same for arithmetical formulas, with `A` and `X` as two
  separate arguments instead of their join.
* `RCA₀.exists_index_join`: every family defined by a `Σ⁰₁` formula with set parameters has an index
  relative to `A ⊕ X`, where `A` codes the parameters.

`Model.sigma01Satisfied_definableFamily` and `RCA₀.exists_index_param` determine the universal
formula up to an explicit translation of indices. To use the formula, it is enough to know these
results; the construction below is not needed.

## Implementation notes

* **The use principle** (`exists_hasUse`). Foundation defines truth inside the model for coded
  formulas of first-order arithmetic. These have no set variable, so `X` is first replaced by a
  number. This is possible because a `Σ⁰₁` fact about `X` depends only on a finite initial segment
  of `X`: in the example, `⟪m, n⟫ ∈ X` can be read off from any initial segment longer than
  `⟪m, n⟫`. In general, `Θ(X, n)` holds iff some initial segment `a` of `X` satisfies `R(a, n)`,
  where `R` is a `Σ₁` formula of first-order arithmetic and `R(a, n)` persists when `a` is
  prolonged. The proof is by induction on the formula. The case of a bounded quantifier `∀ x < t`
  needs one segment that works for all `x < t`; it exists by `Σ⁰₁` bounding, which `RCA₀` proves.
* **The formula.** Foundation's `BoundedSatisfied v p` says that the bounded formula with code `p`
  is true at the values listed in the vector `v`. It is defined for all codes `p` in the model, also
  for nonstandard ones. An index is a pair `e = ⟪p, w⟫` of a code of a bounded formula and a vector
  of number parameters. `Sigma01Satisfied X e n` says that for some initial segment `a` of `X` and
  some `x`, the formula with code `p` is true at the values `x, n, a, w`.
* **Parameters.** The number parameters of `R` go into the vector `w` and not into the formula,
  because a nonstandard number has no standard numeral that could stand for it in the formula
  (`exists_prenex_params`).

## See also

* [`RCA0.NormalForm`](##ReverseMath.RCA0.NormalForm): the `Σ⁰₁` normal form.
* [`OmegaModel.UniversalSigma`](##ReverseMath.OmegaModel.UniversalSigma): a universal `Σ⁰₁`
  predicate for ω-models.

## References

* [DzhafarovMummert2022]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

/-! ## The universal formula -/

namespace Model

section Definitions

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `a` codes an initial segment of the characteristic function of `X`: a sequence of `0`s and `1`s
whose entry at `i` is `1` iff `i ∈ X`. -/
def IsInitialSegment (a : 𝔐.N) (X : Set 𝔐.N) : Prop := IsBinarySeq a ∧ AgreesWith a X

/-- The universal `Σ⁰₁` formula ([Simpson2009], Definition VII.1.3). The index `e = ⟪p, w⟫` consists
of the code `p` of a bounded formula `θ`, which stands for `∃ x, θ`, and of a vector `w` of number
parameters. `Sigma01Satisfied X e n` says that `∃ x, θ` is true at the values `n, a, w` for some
initial segment `a` of `X`. (`π₁ e` and `π₂ e` are the components `p` and `w` of the pair `e`.) -/
def Sigma01Satisfied (X : Set 𝔐.N) (e n : 𝔐.N) : Prop :=
  ∃ a, IsInitialSegment a X ∧ PrenexSatisfied 𝚺 1 (n ∷ a ∷ π₂ e) (π₁ e)

/-- Of two initial segments of `X`, the shorter one is an initial segment of the longer one. -/
lemma IsInitialSegment.subset {X : Set 𝔐.N} {a b : 𝔐.N} (ha : IsInitialSegment a X)
    (hb : IsInitialSegment b X) (h : lh a ≤ lh b) : a ⊆ b := ha.2.subset ha.1 hb.1 hb.2 h

/-- Truth of a coded `Σ₁` formula at a vector of values is `Σ⁰₁`. -/
lemma prenexSatisfied_definable :
    𝔐.Definable (𝚺⁰ 1) fun v : Fin 2 → 𝔐.N ↦ PrenexSatisfied 𝚺 1 (v 0) (v 1) :=
  Definable.of_firstOrder (Γ := 𝚺) (s := 1) (PrenexSatisfied.sigma_definable 1)

/-- The function `x, w ↦ x ∷ w`, which puts the entry `x` in front of the vector `w`, is
definable. -/
lemma adjoin_definableFn : DefinableFn (𝔐 := 𝔐) fun v : Fin 2 → 𝔐.N ↦ v 0 ∷ v 1 :=
  DefinableFn.of_firstOrder (adjoin_definable' _)

/-- **The universal formula is `Σ⁰₁`**, as a relation between `X`, `e` and `n`. It uses no set
parameters, because the theorem holds in every model of `𝗜𝚺₁`, so also in `𝔐.withSets ∅`, which has
no sets that could be parameters. -/
theorem sigma01Satisfied_definableFamily :
    𝔐.DefinableFamily (m := 1) (k := 2) (𝚺⁰ 1) fun V v ↦ Sigma01Satisfied (V 0) (v 0) (v 1) := by
  have := prenexSatisfied_definable (𝔐 := 𝔐)
  have := adjoin_definableFn (𝔐 := 𝔐)
  unfold Sigma01Satisfied IsInitialSegment IsBinarySeq AgreesWith
  rm_definability

/-- For a set `X` of the model, `Sigma01Satisfied X` is a `Σ⁰₁` relation. -/
lemma sigma01Satisfied_definable {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) :
    𝔐.DefinableRel (𝚺⁰ 1) (Sigma01Satisfied X) := by
  have := prenexSatisfied_definable (𝔐 := 𝔐)
  have := adjoin_definableFn (𝔐 := 𝔐)
  unfold Sigma01Satisfied IsInitialSegment IsBinarySeq AgreesWith
  rm_definability

end Definitions

/-! ## The use principle -/

local notation "𝚺₁ᶠ" => (⟨𝚺, 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ])

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {k : ℕ}

/-- `R` is a *finite form* of the relation `Q X v`: a `Σ₁` relation of first-order arithmetic in
which a finite sequence `a` takes the place of the set `X`. `Q X v` holds iff `R a v` holds for some
initial segment `a` of `X`, and `R a v` persists when `a` is prolonged. -/
private structure HasUse (Q : Set 𝔐.N → (Fin k → 𝔐.N) → Prop)
    (R : 𝔐.N → (Fin k → 𝔐.N) → Prop) : Prop where
  /-- `R` is `Σ₁`. -/
  definable : Bounding.HierarchySymbol.Definable (V := 𝔐.N) 𝚺₁ᶠ
    fun w : Fin (k + 1) → 𝔐.N ↦ R (w 0) fun i ↦ w i.succ
  /-- `R` persists when `a` is prolonged. -/
  mono : ∀ {a a' : 𝔐.N} {v}, Seq a → Seq a' → a ⊆ a' → R a v → R a' v
  /-- `Q X v` holds iff some initial segment of `X` witnesses it. -/
  iff : ∀ X ∈ 𝔐.sets, ∀ v, Q X v ↔ ∃ a, IsInitialSegment a X ∧ R a v

/-- A set of the model has initial segments of every length. -/
lemma exists_isInitialSegment {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (m : 𝔐.N) :
    ∃ a, IsInitialSegment a X ∧ lh a = m := by
  classical
  obtain ⟨s, hs, hl, h⟩ := RCA₀.exists_seq (f := fun i ↦ if i ∈ X then 1 else 0) m
    (DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (.const 1) (.const 0))
  refine ⟨s, ⟨⟨hs, fun i hi ↦ ?_⟩, fun i hi ↦ ?_⟩, hl⟩ <;> rw [h i (hl ▸ hi)] <;>
    split_ifs with hi <;> simp [hi]

namespace HasUse
open Bounding.HierarchySymbol

variable {Q Q' : Set 𝔐.N → (Fin k → 𝔐.N) → Prop} {R R' : 𝔐.N → (Fin k → 𝔐.N) → Prop}

/-- A relation that does not mention the set has itself as a finite form. -/
private lemma of_definable {P : (Fin k → 𝔐.N) → Prop}
    (hP : Bounding.HierarchySymbol.Definable (V := 𝔐.N) 𝚺₁ᶠ P) (h : ∀ X v, Q X v ↔ P v) :
    HasUse Q fun _ v ↦ P v where
  definable := hP.retraction Fin.succ
  mono _ _ _ h := h
  iff X hX v := by
    obtain ⟨a, ha, -⟩ := exists_isInitialSegment hX 0
    exact (h X v).trans ⟨fun h ↦ ⟨a, ha, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

/-- The atomic formulas `t ∈ X` (with `b = 1`) and `t ∉ X` (with `b = 0`) have the finite form "`a`
is longer than `t`, and its entry at `t` is `b`". -/
private lemma bit (t : Semiterm ℒₒᵣ 𝔐.N k) {b : 𝔐.N}
    (h : ∀ X ∈ 𝔐.sets, ∀ a, IsInitialSegment a X → ∀ i < lh a, ∀ v : Fin k → 𝔐.N, t.val v id = i →
      (Q X v ↔ znth a i = b)) :
    HasUse Q fun a v ↦ t.val v id < lh a ∧ znth a (t.val v id) = b where
  definable := by
    have hB : Bounding.HierarchySymbol.Definable (V := 𝔐.N) 𝚺₁ᶠ
        fun w : Fin 2 → 𝔐.N ↦ w 0 < lh (w 1) ∧ znth (w 1) (w 0) = b := by definability
    exact (hB.retractiont ![Rew.bShift t, #0]).of_iff fun w ↦ by simp [Semiterm.val_bShift']
  mono ha ha' haa' := fun ⟨hl, h⟩ ↦ ⟨hl.trans_le (ha.lh_le_of_subset ha' haa'),
    (ha.znth_eq_of_subset ha' haa' hl).symm.trans h⟩
  iff X hX v := by
    constructor
    · intro hQ
      obtain ⟨a, ha, hl⟩ := exists_isInitialSegment hX (t.val v id + 1)
      have hlt : t.val v id < lh a := hl ▸ lt_add_one _
      exact ⟨a, ha, hlt, (h X hX a ha _ hlt v rfl).1 hQ⟩
    · rintro ⟨a, ha, hlt, hb⟩
      exact (h X hX a ha _ hlt v rfl).2 hb

/-- Conjunctions: each conjunct has its own initial segment, and the longer one works for both. -/
private lemma and (h : HasUse Q R) (h' : HasUse Q' R') :
    HasUse (fun X v ↦ Q X v ∧ Q' X v) fun a v ↦ R a v ∧ R' a v where
  definable := h.definable.and h'.definable
  mono ha ha' haa' := And.imp (h.mono ha ha' haa') (h'.mono ha ha' haa')
  iff X hX v := by
    rw [h.iff X hX, h'.iff X hX]
    refine ⟨fun ⟨⟨a, ha, hR⟩, b, hb, hR'⟩ ↦ ?_, fun ⟨a, ha, hR, hR'⟩ ↦ ⟨⟨a, ha, hR⟩, a, ha, hR'⟩⟩
    rcases le_total (lh a) (lh b) with hab | hab
    · exact ⟨b, hb, h.mono ha.1.1 hb.1.1 (ha.subset hb hab) hR, hR'⟩
    · exact ⟨a, ha, hR, h'.mono hb.1.1 ha.1.1 (hb.subset ha hab) hR'⟩

/-- Disjunctions. -/
private lemma or (h : HasUse Q R) (h' : HasUse Q' R') :
    HasUse (fun X v ↦ Q X v ∨ Q' X v) fun a v ↦ R a v ∨ R' a v where
  definable := h.definable.or h'.definable
  mono ha ha' haa' := Or.imp (h.mono ha ha' haa') (h'.mono ha ha' haa')
  iff X hX v := by
    rw [h.iff X hX, h'.iff X hX, ← exists_or]
    exact exists_congr fun a ↦ by tauto

variable {Q₁ : Set 𝔐.N → (Fin (k + 1) → 𝔐.N) → Prop} {R₁ : 𝔐.N → (Fin (k + 1) → 𝔐.N) → Prop}

/-- The relation `R₁` with the quantified variable in front. -/
private lemma definable_cons (h : HasUse Q₁ R₁) :
    Bounding.HierarchySymbol.Definable (V := 𝔐.N) 𝚺₁ᶠ fun w : Fin (k + 2) → 𝔐.N ↦
      R₁ (w 1) (w 0 :> fun i ↦ w i.succ.succ) := by
  refine (h.definable.retraction
    (Fin.cons 1 (Fin.cons 0 fun i ↦ i.succ.succ) : Fin (k + 2) → Fin (k + 2))).of_iff fun w ↦ ?_
  refine iff_of_eq (congrArg _ (funext fun i ↦ ?_))
  cases i using Fin.cases <;> rfl

/-- Unbounded existential quantifiers. -/
private lemma exs (h : HasUse Q₁ R₁) :
    HasUse (fun X v ↦ ∃ x, Q₁ X (x :> v)) fun a v ↦ ∃ x, R₁ a (x :> v) where
  definable := by
    exact Bounding.HierarchySymbol.Definable.exs
      (P := fun w x ↦ R₁ (w 0) (x :> fun i ↦ w i.succ)) h.definable_cons
  mono ha ha' haa' := Exists.imp fun _ ↦ h.mono ha ha' haa'
  iff X hX v := by
    simp only [h.iff X hX]
    exact ⟨fun ⟨x, a, ha, h⟩ ↦ ⟨a, ha, x, h⟩, fun ⟨a, ha, x, h⟩ ↦ ⟨x, a, ha, h⟩⟩

/-- Bounded universal quantifiers `∀ x < t`. Each `x < t` has its own initial segment. By `Σ⁰₁`
bounding, some `b` bounds the codes of these segments. A sequence with code `c` has length at most
`2 * c`, so the initial segment of length `2 * b` prolongs all of them and works for every
`x < t`. -/
private lemma ball (h : HasUse Q₁ R₁) (t : Semiterm ℒₒᵣ 𝔐.N k) :
    HasUse (fun X v ↦ ∀ x < t.val v id, Q₁ X (x :> v))
      fun a v ↦ ∀ x < t.val v id, R₁ a (x :> v) where
  definable := (Bounding.HierarchySymbol.Definable.arithmetic_ball
      (P := fun w x ↦ R₁ (w 0) (x :> fun i ↦ w i.succ)) h.definable_cons (Rew.bShift t)).of_iff
    fun w ↦ by simp [Semiterm.val_bShift']
  mono ha ha' haa' hR x hx := h.mono ha ha' haa' (hR x hx)
  iff X hX v := by
    simp only [h.iff X hX]
    refine ⟨fun hQ ↦ ?_, fun ⟨a, ha, hR⟩ x hx ↦ ⟨a, ha, hR x hx⟩⟩
    have hd : 𝔐.DefinableRel (𝚺⁰ 1) fun a x ↦ R₁ a (x :> v) := by
      refine (Definable.of_firstOrder (𝔐 := 𝔐) (Γ := 𝚺) (s := 1) (h.definable.retractiont
        (Fin.cons #0 (Fin.cons #1 fun i ↦ &(v i)) : Fin (k + 2) → Semiterm ℒₒᵣ 𝔐.N 2))).of_iff
        fun w ↦ ?_
      refine iff_of_eq (congrArg₂ _ (by simp) (funext fun i ↦ ?_))
      cases i using Fin.cases <;> simp
    obtain ⟨b, hb⟩ := RCA₀.bounding (R := fun x a ↦ IsInitialSegment a X ∧ R₁ a (x :> v)) hQ (by
      unfold IsInitialSegment
      rm_definability)
    obtain ⟨a, ha, hl⟩ := exists_isInitialSegment hX (2 * b)
    refine ⟨a, ha, fun x hx ↦ ?_⟩
    obtain ⟨c, hcb, hc, hR⟩ := hb x hx
    exact h.mono hc.1.1 ha.1.1 (hc.subset ha (hl ▸ (lh_bound c).trans (by gcongr))) hR

/-- A finite form of `Q` is also a finite form of every relation equivalent to `Q`. -/
private lemma of_iff (h : HasUse Q R) (e : ∀ X v, Q X v ↔ Q' X v) : HasUse Q' R :=
  (funext₂ fun X v ↦ propext (e X v) : Q = Q') ▸ h

/-- Bounded existential quantifiers. -/
private lemma bexs (h : HasUse Q₁ R₁) (t : Semiterm ℒₒᵣ 𝔐.N k) :
    ∃ R, HasUse (fun X v ↦ ∃ x, x < t.val v id ∧ Q₁ X (x :> v)) R := by
  have hlt : HasUse (fun _ (w : Fin (k + 1) → 𝔐.N) ↦ w 0 < t.val (fun i ↦ w i.succ) id) _ :=
    of_definable (P := fun w ↦ w 0 < t.val (fun i ↦ w i.succ) id) (by
      have hB : Bounding.HierarchySymbol.Definable (V := 𝔐.N) 𝚺₁ᶠ
          fun w : Fin 2 → 𝔐.N ↦ w 0 < w 1 := by definability
      exact (hB.retractiont ![#0, Rew.bShift t]).of_iff fun w ↦ by
        simp [Semiterm.val_bShift']) fun _ _ ↦ Iff.rfl
  exact ⟨_, (hlt.and h).exs.of_iff fun X v ↦ by simp⟩

end HasUse

/-- The use principle for bounded formulas, by induction on the formula. -/
private lemma exists_hasUse_bounded {φ : (𝔐.withSets ∅).SFormula 1 k} (hφ : IsBounded φ) :
    ∃ R, HasUse (𝔐 := 𝔐) (fun X v ↦ (𝔐.withSets ∅).SRealize φ ![X] v) R := by
  induction hφ with
  | verum =>
    exact ⟨_, HasUse.of_definable (𝔐 := 𝔐) (P := fun _ ↦ True) (by definability) fun _ _ ↦ by
      simp [srealize_verum (𝔐 := 𝔐.withSets ∅)]⟩
  | falsum =>
    exact ⟨_, HasUse.of_definable (𝔐 := 𝔐) (P := fun _ ↦ False) (by definability) fun _ _ ↦ by
      simp [srealize_falsum (𝔐 := 𝔐.withSets ∅)]⟩
  | rel R v =>
    refine ⟨_, HasUse.of_definable (𝔐 := 𝔐)
      (P := fun u ↦ FirstOrder.Semiformula.Eval u id (.rel R v))
      (Bounding.definable_of_hierarchy (Γ := 𝚺) (.rel _ _ R v) id) fun _ _ ↦ by rfl⟩
  | nrel R v =>
    refine ⟨_, HasUse.of_definable (𝔐 := 𝔐)
      (P := fun u ↦ FirstOrder.Semiformula.Eval u id (.nrel R v))
      (Bounding.definable_of_hierarchy (Γ := 𝚺) (.nrel _ _ R v) id) fun _ _ ↦ by rfl⟩
  | bvar i t =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨_, HasUse.bit (𝔐 := 𝔐) t (b := 1) fun X hX a ha i hi v hv ↦ ?_⟩
    rw [srealize_var (𝔐 := 𝔐.withSets ∅)]
    simpa [termVal, hv] using (ha.2 i hi).symm
  | nbvar i t =>
    obtain rfl : i = 0 := Subsingleton.elim _ _
    refine ⟨_, HasUse.bit (𝔐 := 𝔐) t (b := 0) fun X hX a ha i hi v hv ↦ ?_⟩
    have h1 := ha.2 i hi
    have h2 := ha.1.2 i hi
    rw [srealize_nvar (𝔐 := 𝔐.withSets ∅)]
    simp only [termVal, Matrix.cons_val_fin_one, hv]
    rcases h2 with h2 | h2 <;> simp_all
  | fvar X t => exact X.2.elim
  | nfvar X t => exact X.2.elim
  | and _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁
    obtain ⟨_, h₂⟩ := ih₂
    exact ⟨_, (h₁.and h₂).of_iff fun _ _ ↦ (srealize_and (𝔐 := 𝔐.withSets ∅)).symm⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁
    obtain ⟨_, h₂⟩ := ih₂
    exact ⟨_, (h₁.or h₂).of_iff fun _ _ ↦ (srealize_or (𝔐 := 𝔐.withSets ∅)).symm⟩
  | ball ht _ ih =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨t, rfl⟩ := Rew.positive_iff.1 ht
    exact ⟨_, (h.ball t).of_iff fun _ _ ↦ by
      rw [srealize_ball (𝔐 := 𝔐.withSets ∅)]; simp [termVal, FirstOrder.Semiterm.val_bShift]⟩
  | bexs ht _ ih =>
    obtain ⟨_, h⟩ := ih
    obtain ⟨t, rfl⟩ := Rew.positive_iff.1 ht
    obtain ⟨_, h⟩ := h.bexs t
    exact ⟨_, h.of_iff fun _ _ ↦ by
      rw [srealize_bexs (𝔐 := 𝔐.withSets ∅)]; simp [termVal, FirstOrder.Semiterm.val_bShift]⟩

/-- **The use principle**: a `Σ⁰₁` relation `Q X v` without set parameters has a finite form. The
proof is by induction on the formula; the hypothesis `hs` restricts it to the bounded and the `Σ⁰₁`
formulas. -/
private theorem exists_hasUse {Γ : Polarity} {s : ℕ} {φ : (𝔐.withSets ∅).SFormula 1 k}
    (hφ : IsArithHier Γ s φ) (hs : s = 0 ∨ Γ = 𝚺 ∧ s = 1) :
    ∃ R, HasUse (𝔐 := 𝔐) (fun X v ↦ (𝔐.withSets ∅).SRealize φ ![X] v) R := by
  induction hφ with
  | bounded _ _ h => exact exists_hasUse_bounded h
  | and _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁ hs
    obtain ⟨_, h₂⟩ := ih₂ hs
    exact ⟨_, (h₁.and h₂).of_iff fun _ _ ↦ (srealize_and (𝔐 := 𝔐.withSets ∅)).symm⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨_, h₁⟩ := ih₁ hs
    obtain ⟨_, h₂⟩ := ih₂ hs
    exact ⟨_, (h₁.or h₂).of_iff fun _ _ ↦ (srealize_or (𝔐 := 𝔐.withSets ∅)).symm⟩
  | ball ht _ ih =>
    obtain ⟨_, h⟩ := ih hs
    obtain ⟨t, rfl⟩ := Rew.positive_iff.1 ht
    exact ⟨_, (h.ball t).of_iff fun _ _ ↦ by
      rw [srealize_ball (𝔐 := 𝔐.withSets ∅)]; simp [termVal, FirstOrder.Semiterm.val_bShift]⟩
  | bexs ht _ ih =>
    obtain ⟨_, h⟩ := ih hs
    obtain ⟨t, rfl⟩ := Rew.positive_iff.1 ht
    obtain ⟨_, h⟩ := h.bexs t
    exact ⟨_, h.of_iff fun _ _ ↦ by
      rw [srealize_bexs (𝔐 := 𝔐.withSets ∅)]; simp [termVal, FirstOrder.Semiterm.val_bShift]⟩
  | exs _ ih =>
    obtain ⟨_, h⟩ := ih hs
    exact ⟨_, h.exs.of_iff fun _ _ ↦ (srealize_exs (𝔐 := 𝔐.withSets ∅)).symm⟩
  | sigma _ ih =>
    obtain ⟨_, h⟩ := ih (.inl (by simpa using hs))
    exact ⟨_, h.exs.of_iff fun _ _ ↦ (srealize_exs (𝔐 := 𝔐.withSets ∅)).symm⟩
  | all | pi | dummy_sigma | dummy_pi => simp at hs

/-! ## Moving the parameters out of a formula -/

/-- A `Σ₁` relation `P x y z` that is defined with number parameters `p` is defined by a formula `χ`
without parameters: `χ` has additional variables, which take the values `p`. The formula `χ` is
prenex, that is, one existential quantifier in front of a bounded formula. -/
private lemma exists_prenex_params {P : 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hP : Bounding.HierarchySymbol.Definable (V := 𝔐.N) 𝚺₁ᶠ
      fun v : Fin 3 → 𝔐.N ↦ P (v 0) (v 1) (v 2)) :
    ∃ (l : ℕ) (p : Fin l → 𝔐.N) (χ : ℬ[<, ℒₒᵣ].Prenex 𝚺 1 Empty (l + 3)),
      ∀ x y z, P x y z ↔ 𝔐.N ⊧/(x :> y :> z :> p) χ.val := by
  classical
  obtain ⟨φ, hφ⟩ := hP.definable
  have hh : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 φ.val := φ.sigma_prop
  let S := φ.val.freeVariables
  let e := S.equivFin
  let ω : Rew ℒₒᵣ 𝔐.N 3 Empty (S.card + 3) := Rew.bind ![#0, #(Fin.succ 0), #(Fin.succ 0).succ]
    fun x ↦ if h : x ∈ S then #(e ⟨x, h⟩).succ.succ.succ else Semiterm.Operator.Zero.zero.const
  have : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗕𝚺 1 :=
    have : 𝗕𝚺 1 ⪯ 𝗜𝚺 1 := BSigma_weakerThan_ISigma (s := 0)
    models_of_subtheory (inferInstance : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺 1)
  obtain ⟨χ, hχ⟩ := Bounding.Prenex.models_exists_prenex (Γ' := 𝚺) (hh.rew ω)
  refine ⟨S.card, fun i ↦ (e.symm i).1, χ, fun x y z ↦ ?_⟩
  refine (hφ.iff (v := ![x, y, z])).symm.trans (Iff.trans ?_ (hχ 𝔐.N _ Empty.elim))
  rw [FirstOrder.Semiformula.eval_rew]
  have hb : (FirstOrder.Semiterm.val (x :> y :> z :> fun i ↦ (e.symm i).1)
      (Empty.elim : Empty → 𝔐.N) ∘ ω ∘ FirstOrder.Semiterm.bvar) = ![x, y, z] := by
    funext i
    match i with
    | 0 | 1 | 2 => simp [ω]
  rw [hb]
  refine FirstOrder.Semiformula.eval_iff_of_funEqOn _ fun x hx ↦ ?_
  have hx : x ∈ S := hx
  simp [ω, hx]

end Model

/-! ## Indices -/

namespace RCA₀

open Model

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- **Universality, with a number parameter** ([Simpson2009], Definition VII.1.3; the s-m-n
theorem). Let the family `Θ X u n` be
defined by a `Σ⁰₁` formula without set parameters. For each `u`, the property `Θ X u n` of `n` has
the index `⟪c, u ∷ w⟫`, where `c` and `w` depend neither on `u` nor on the set `X` of the model.

Proof: by the use principle, `Θ X u n` holds iff `R a u n` holds for some initial segment `a` of
`X`, where `R` is a `Σ₁` relation, defined by a formula `∃ x, θ` with `θ` bounded. The index
consists of the code `c` of `θ` and of a vector, which contains `u` and the number parameters `w` of
`θ`. -/
theorem exists_index_param {Θ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hΘ : (𝔐.withSets ∅).UDefinable (k := 2) (𝚺⁰ 1) fun X v ↦ Θ X (v 0) (v 1)) :
    ∃ c w, ∀ X ∈ 𝔐.sets, ∀ u n, Θ X u n ↔ Sigma01Satisfied X ⟪c, u ∷ w⟫ n := by
  obtain ⟨φ, hφ, hΘφ⟩ := hΘ
  obtain ⟨R, hR⟩ := exists_hasUse (𝔐 := 𝔐) hφ (.inr ⟨rfl, rfl⟩)
  obtain ⟨l, p, χ, hχ⟩ := exists_prenex_params (P := fun n a u ↦ R a ![u, n])
    ((hR.definable.retraction (![1, 2, 0] : Fin 3 → Fin 3)).of_iff fun w ↦ iff_of_eq
      (congrArg _ (funext fun i ↦ match i with | 0 | 1 => rfl)))
  refine ⟨⌜χ.matrix.val⌝, matrixToVec p, fun X hX u n ↦ ?_⟩
  refine (hΘφ ![X] ![u, n]).trans ((hR.iff X hX ![u, n]).trans (exists_congr fun a ↦
    and_congr_right fun _ ↦ (hχ n a u).trans ?_))
  rw [← prenexSatisfied_quote_iff]
  simp

/-- **Universality** ([Simpson2009], Definition VII.1.3): every family `Θ X n` defined by a `Σ⁰₁`
formula without set parameters has an index `e`, the same for all sets `X` of the model. -/
theorem exists_index {Θ : Set 𝔐.N → 𝔐.N → Prop}
    (hΘ : (𝔐.withSets ∅).UDefinablePred (𝚺⁰ 1) Θ) :
    ∃ e, ∀ X ∈ 𝔐.sets, ∀ n, Θ X n ↔ Sigma01Satisfied X e n := by
  obtain ⟨c, w, h⟩ := exists_index_param (Θ := fun X _ n ↦ Θ X n)
    (DefinableFamily.comp_var (𝔐 := 𝔐.withSets ∅) hΘ ![1])
  exact ⟨_, fun X hX ↦ h X hX 0⟩

/-- **The recursion theorem** (Kleene; [DzhafarovMummert2022], Theorem 2.4.11): a `Σ⁰₁` property may
be defined in terms of its own index. In detail, let the family `Φ X e n` be defined by a `Σ⁰₁`
formula without set parameters, and let `U` be the universal formula (`Sigma01Satisfied`). Then
there is a number `e` such that `U(X, e, n) ↔ Φ X e n` for all sets `X` of the model and all `n`.

Proof: by the s-m-n theorem (`exists_index_param`) there is a function `d` such that `d u` is an
index of the property `U(X, u, ⟪u, n⟫)` of `n`. The property `Φ X (d u) n` of the pair `⟪u, n⟫` is
`Σ⁰₁`, so it has an index `v`. Take `u = v`: the number `e = d v` satisfies
`U(X, d v, n) ↔ U(X, v, ⟪v, n⟫) ↔ Φ X (d v) n`. -/
theorem exists_fixedPoint_index {Φ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hΦ : (𝔐.withSets ∅).UDefinable (k := 2) (𝚺⁰ 1) fun X v ↦ Φ X (v 0) (v 1)) :
    ∃ e, ∀ X ∈ 𝔐.sets, ∀ n, Sigma01Satisfied X e n ↔ Φ X e n := by
  have hU : (𝔐.withSets ∅).DefinableFamily (m := 1) (k := 2) (𝚺⁰ 1) fun V v ↦
      Sigma01Satisfied (𝔐 := 𝔐) (V 0) (v 0) (v 1) :=
    sigma01Satisfied_definableFamily (𝔐 := 𝔐.withSets ∅)
  have hcons : DefinableFn (𝔐 := 𝔐.withSets ∅) fun v : Fin 2 → 𝔐.N ↦ v 0 ∷ v 1 :=
    adjoin_definableFn (𝔐 := 𝔐.withSets ∅)
  -- `d u = ⟪c, u ∷ w⟫`
  obtain ⟨c, w, hd⟩ := exists_index_param (𝔐 := 𝔐)
    (Θ := fun X u n ↦ Sigma01Satisfied X u ⟪u, n⟫) (by rm_definability)
  obtain ⟨v, hv⟩ := exists_index (𝔐 := 𝔐)
    (Θ := fun X p ↦ Φ X ⟪c, π₁ p ∷ w⟫ (π₂ p)) (by rm_definability)
  refine ⟨⟪c, v ∷ w⟫, fun X hX n ↦ ?_⟩
  calc Sigma01Satisfied X ⟪c, v ∷ w⟫ n ↔ Sigma01Satisfied X v ⟪v, n⟫ := (hd X hX v n).symm
    _ ↔ Φ X ⟪c, v ∷ w⟫ n := by rw [← hv X hX, pi₁_pair, pi₂_pair]

/-- Every predicate that is `Σ⁰₁` in the set `X`, that is, defined by a `Σ⁰₁` formula with `X` as
the only set parameter, has an index. -/
theorem exists_index_of_definable {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) {P : 𝔐.N → Prop}
    (h : (𝔐.withSets {X}).DefinablePred (𝚺⁰ 1) P) : ∃ e, ∀ n, P n ↔ Sigma01Satisfied X e n := by
  obtain ⟨Θ, hΘ, h⟩ := exists_udefinable_of_withSets_singleton h
  obtain ⟨e, he⟩ := exists_index (𝔐 := 𝔐) (Θ := fun Z n ↦ Θ Z ![n]) (hΘ.of_iff fun V v ↦
    iff_of_eq (congrArg _ (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)))
  exact ⟨e, fun n ↦ (h ![n]).trans (he X hX n)⟩

end RCA₀

/-! ## Families with set parameters

The universal formula above has an index for every family `Θ X n` that is defined without set
parameters. A formula may also mention fixed sets of the model, its *set parameters*; for example,
`n ∈ X ∧ n ∈ B ∧ n ∉ C` has the parameters `B` and `C`. These can be coded in one set `A`, and the
universal formula then reads them from the join `A ⊕ X`, the set with even part `A` and odd part
`X`.
-/

namespace Model

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {k : ℕ}

/-- If the family `𝓢` is closed under joins, then finitely many sets of `𝓢` are coded in one set
`A ∈ 𝓢`: for each of them, there is a term `t` of arithmetic such that `x` is in the set iff
`t x ∈ A`. For example, `X ⊕ (Y ⊕ Z)` codes `X`, `Y` and `Z`, and `x ∈ Y` iff
`2 (2 x) + 1 ∈ X ⊕ (Y ⊕ Z)`. -/
private lemma exists_join_list {𝓢 : Set (Set 𝔐.N)} (hne : 𝓢.Nonempty)
    (hjoin : ∀ X ∈ 𝓢, ∀ Y ∈ 𝓢, RCA₀.join X Y ∈ 𝓢) (L : List 𝓢) : ∃ A ∈ 𝓢,
    ∃ t : 𝓢 → Semiterm ℒₒᵣ 𝔐.N 1, ∀ X ∈ L, {x | (t X).val ![x] id ∈ A} = X := by
  induction L with
  | nil => exact ⟨hne.some, hne.some_mem, fun _ ↦ #0, by simp⟩
  | cons X L ih =>
    obtain ⟨A, hA, t, h⟩ := ih
    refine ⟨RCA₀.join X A, hjoin X X.2 A hA,
      fun Y ↦ if Y = X then ‘#0 + #0’ else ‘!!(t Y) + !!(t Y) + 1’, fun Y hY ↦ ?_⟩
    by_cases hYX : Y = X
    · subst hYX; ext x; simp
    · have hY' := h Y (by simpa [hYX] using hY)
      ext x
      rw [← hY']
      simp [hYX]

/-- **One set parameter suffices.** Let `𝓢` be a family of sets that is closed under joins, and let
the family `Θ Z v` be defined by a `Σ⁰ₛ` or `Π⁰ₛ` formula with any set parameters in `𝓢`. Then there
are a set `A ∈ 𝓢` and a family `Ψ` of the same class without set parameters such that `Θ Z v` holds
iff `Ψ (A ⊕ Z) v` holds. (A family defined in `𝔐.withSets ∅` has no set parameters, because this
structure has no sets.)

Proof: the formula that defines `Θ` mentions only finitely many sets. Let `A` code them. Every
atomic formula `x ∈ X` for one of these sets `X` says the same as some `t x ∈ A`, that is,
`2 (t x) ∈ A ⊕ Z`. And `x ∈ Z` says the same as `2 x + 1 ∈ A ⊕ Z`. Replace the atomic formulas in
this way.

The case that `𝓢` consists of all sets of the model is
[`exists_one_parameter`](##ReverseMath.Model.exists_one_parameter). -/
theorem exists_one_parameter_of_join_mem {𝓢 : Set (Set 𝔐.N)} (hne : 𝓢.Nonempty)
    (hjoin : ∀ X ∈ 𝓢, ∀ Y ∈ 𝓢, RCA₀.join X Y ∈ 𝓢) {Γ : Polarity} {s : ℕ}
    {Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop} (hΘ : (𝔐.withSets 𝓢).UDefinable (.arithHier Γ s) Θ) :
    ∃ A ∈ 𝓢, ∃ Ψ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop,
      (𝔐.withSets ∅).UDefinable (.arithHier Γ s) Ψ ∧ ∀ Z v, Θ Z v ↔ Ψ (RCA₀.join A Z) v := by
  obtain ⟨φ, hφ, hΘ⟩ := hΘ
  obtain ⟨L, hL⟩ := (IsArithHier.isArith hφ).exists_list_eval_congr 𝓢 Subtype.val
  obtain ⟨A, hA, t, ht⟩ := exists_join_list hne hjoin L
  let Ω : SecondOrder.Rew ℒₒᵣ 𝓢 1 (𝔐.withSets ∅).sets 1 𝔐.N :=
    ⟨fun _ ↦ .bvar 0 ‘#0 + #0 + 1’, fun X ↦ .bvar 0 ‘!!(t X) + !!(t X)’⟩
  have hΩ : IsArithHier Γ s (Ω.app φ) := IsArithHier.app ⟨fun _ ↦ .bvar _ _, fun _ ↦ .bvar _ _⟩ hφ
  refine ⟨A, hA, fun Z v ↦ (𝔐.withSets ∅).SRealize (Ω.app φ) ![Z] v, ⟨Ω.app φ, hΩ, fun V v ↦ ?_⟩,
    fun Z v ↦ (hΘ ![Z] v).trans ?_⟩
  · rw [show V = ![V 0] from funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl]
    rfl
  refine Iff.trans ?_ ((hΩ.isArith.eval_congr ∅ 𝓢 _ _ _ _).trans (eval_app ..)).symm
  refine (hL (fun X ↦ {x | (t X).val ![x] id ∈ A}) ht id ![Z] v).symm.trans ?_
  refine iff_of_eq (congrArg₂ (fun F E ↦ SecondOrder.Semiformula.Eval 𝓢 F id E v φ) ?_ ?_)
  · funext X; ext x; simp [Ω]
  · funext i; ext x; simp [Ω]

/-- **One set parameter suffices**, for all sets of a model of `RCA₀`: a family `Θ Z v` defined by a
`Σ⁰ₛ` or `Π⁰ₛ` formula with any set parameters has the form `Ψ (A ⊕ Z) v` for a set `A` of the model
and a family `Ψ` of the same class without set parameters. -/
theorem exists_one_parameter {Γ : Polarity} {s : ℕ}
    {Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop} (hΘ : 𝔐.UDefinable (.arithHier Γ s) Θ) :
    ∃ A ∈ 𝔐.sets, ∃ Ψ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop,
      (𝔐.withSets ∅).UDefinable (.arithHier Γ s) Ψ ∧ ∀ Z v, Θ Z v ↔ Ψ (RCA₀.join A Z) v :=
  exists_one_parameter_of_join_mem ⟨∅, RCA₀.empty_mem⟩ (fun _ hX _ ↦ RCA₀.join_mem hX) hΘ

/-- **One set parameter suffices**, for arithmetical families: if `Θ Z v` is defined by an
arithmetical formula with any set parameters of the model, then there are a set `A` of the model and
an arithmetical family `Θ'` without set parameters such that `Θ Z v` holds iff `Θ' ![A, Z] v` holds.
Here `![A, Z]` is the list of the two set arguments of `Θ'`. -/
lemma exists_arith_one_parameter {Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hΘ : 𝔐.UDefinable .arith Θ) :
    ∃ A ∈ 𝔐.sets, ∃ Θ' : (Fin 2 → Set 𝔐.N) → (Fin k → 𝔐.N) → Prop,
      (𝔐.withSets ∅).DefinableFamily .arith Θ' ∧ ∀ Z v, Θ Z v ↔ Θ' ![A, Z] v := by
  obtain ⟨φ, hφ, h⟩ := hΘ
  obtain ⟨s, hs⟩ := hφ.exists_isArithHier
  obtain ⟨A, hA, Ψ, hΨ, h⟩ := exists_one_parameter (Γ := 𝚺) ⟨φ, hs, h⟩
  refine ⟨A, hA, fun V v ↦ Ψ (RCA₀.join (V 0) (V 1)) v, ?_, h⟩
  refine DefinableFamily.comp_family (𝔐 := 𝔐.withSets ∅) hΨ.arith_of_arithHier (m := 2)
    (F := fun _ V _ ↦ RCA₀.join (V 0) (V 1)) (t := fun i v ↦ v i) (fun _ ↦ ?_) fun i ↦ .var i
  simp only [RCA₀.join, Set.mem_ofPred_eq]
  rm_definability

end Model

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- **Universality, with set parameters**: every family `Θ X n` defined by a `Σ⁰₁` formula has an
index `e` relative to `A ⊕ X`, where the set `A` codes the set parameters of the formula. So `Θ X n`
holds iff the universal formula holds for the set `A ⊕ X`, the index `e` and the number `n`. -/
theorem exists_index_join {Θ : Set 𝔐.N → 𝔐.N → Prop}
    (hΘ : 𝔐.UDefinablePred (𝚺⁰ 1) Θ) :
    ∃ A ∈ 𝔐.sets, ∃ e, ∀ X ∈ 𝔐.sets, ∀ n, Θ X n ↔ Model.Sigma01Satisfied (join A X) e n := by
  obtain ⟨A, hA, Ψ, hΨ, h⟩ := Model.exists_one_parameter hΘ
  obtain ⟨e, he⟩ := exists_index (𝔐 := 𝔐) (Θ := fun Z n ↦ Ψ Z ![n]) (hΨ.of_iff fun V v ↦
    iff_of_eq (congrArg _ (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)))
  refine ⟨A, hA, e, fun X hX n ↦ (h X ![n]).trans (he _ (join_mem hA hX) n)⟩

end RCA₀

end ReverseMath
