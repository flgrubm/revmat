module

public import ReverseMath.OmegaModel.ConeAvoidance
public import ReverseMath.OmegaModel.Computable

/-!
# A universal `Σ⁰₁` predicate and its forcing relation

The `Σ⁰₁` sets with parameters `A` and a new set `P` can be listed by one number `e`, uniformly:
`UnivSigma A P e n` says that some pair of initial segments `a ≺ A`, `p ≺ P` of the same length
makes the `e`-th partial recursive function halt on `(a, p, n)`. Reading a `Σ⁰₁` formula through
finite initial segments (the use principle) shows that every `Σ⁰₁` formula with parameters `A`
and `P` is `UnivSigma A P e ·` for some `e`, the same `e` for every `P`. The associated forcing
relation `UnivForces A ⟪e, n⟫ σ` ("`σ` makes `UnivSigma A P e n` true for every `P` extending
`σ`") is `Σ⁰₁` in `A`, uniformly in `e`, `n` and `σ`. This is what lets the low basis theorem
([`OmegaModel.LowBasis`](##ReverseMath.OmegaModel.LowBasis)) decide all requirements
effectively in the jump, where `Model.Forces` of
[`OmegaModel.ConeAvoidance`](##ReverseMath.OmegaModel.ConeAvoidance) is `Σ⁰₁` only for each fixed
formula.

## Main definitions

* `Model.Halts`: the universal r.e. relation, `Halts ⟪e, y⟫` iff the `e`-th partial recursive
  function (Mathlib's `Nat.Partrec.Code`) halts on `y`.
* `Model.UnivSigma`: the `e`-th `Σ⁰₁` relation of `A` and `P`.
* `Model.UnivForces`: the forcing relation of `UnivSigma`.

## Main results

* `Model.exists_univSigma_iff`: every `Σ⁰₁` formula over `A` and a new set variable defines, at
  every `P`, the relation `UnivSigma A P e` for one `e`, the enumeration of the `Σ⁰₁` relations
  that the low basis theorem uses ([Simpson2009], §VIII.2).
* `Model.definable_univForces`: `UnivForces A` is `Σ⁰₁` in `A`.
* `Model.UnivForces.mono`, `Model.UnivForces.univSigma`, `Model.UnivForces.complete`: forcing is
  monotone, sound, and complete.

## Implementation notes

A `Σ⁰₁` formula `φ` over the parameter `A` and the new variable `G`, read with `A` and `G`
replaced by finite binary sequences `a` and `p` (positive atoms through the `1`s, negative atoms
through the `0`s, as `Model.Forces`), defines a relation of `⟪a, p⟫` and `n` that is `Σ⁰₁`
without parameters (`definable_evalPN`). Hence it is r.e., and so it is `Halts ⟪e, ·⟫` for some
`e` ([`OmegaModel.Computable`](##ReverseMath.OmegaModel.Computable); Mathlib's enumeration of the
partial recursive functions). Compactness of `Σ⁰₁` formulas (`EvalPN.exists_of_iUnion`) turns
truth for `A` and `P` into truth for initial segments of both.

## See also

* [`OmegaModel.ConeAvoidance`](##ReverseMath.OmegaModel.ConeAvoidance): the forcing relation for
  one formula at a time.
* [`OmegaModel.LowBasis`](##ReverseMath.OmegaModel.LowBasis): the low basis theorem.

## References

* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Initial segments -/

/-- Every set has an initial segment of each length: a binary sequence agreeing with it. -/
lemma exists_binarySeq_agreesWith (X : Set ℕ) (m : ℕ) :
    ∃ a, IsBinarySeq a ∧ lh a = m ∧ AgreesWith a X := by
  induction m with
  | zero => exact ⟨∅, ⟨seq_empty, fun i hi ↦ by simp at hi⟩, lh_empty, fun i hi ↦ by simp at hi⟩
  | succ m ih =>
    obtain ⟨a, ha, hl, hX⟩ := ih
    classical
    have hs := ha.1
    refine ⟨a ⁀' (if m ∈ X then 1 else 0), ⟨hs.seqCons _, fun i hi ↦ ?_⟩, ?_, fun i hi ↦ ?_⟩
    · rw [hs.lh_seqCons] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hs.znth_seqCons_of_lt hi]; exact ha.2 i hi
      · rw [hs.znth_seqCons_lh]; split_ifs <;> simp
    · rw [hs.lh_seqCons, hl]
    · rw [hs.lh_seqCons, hl] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [hs.znth_seqCons_of_lt (hl ▸ hi)]; exact hX i (hl ▸ hi)
      · rw [← hl, hs.znth_seqCons_lh]; split_ifs with h <;> simp [h]

/-- Binary sequences agreeing with the same set have the same entries. -/
lemma AgreesWith.znth_eq {s t i : ℕ} {P : Set ℕ} (hs : IsBinarySeq s) (ht : IsBinarySeq t)
    (hsP : AgreesWith s P) (htP : AgreesWith t P) (his : i < lh s) (hit : i < lh t) :
    znth s i = znth t i := by
  have key : znth s i = 1 ↔ znth t i = 1 := (hsP i his).trans (htP i hit).symm
  rcases hs.2 i his with h | h <;> rcases ht.2 i hit with h' | h' <;> simp_all

namespace Model

/-! ## The universal r.e. relation -/

open Nat.Partrec in
/-- The universal r.e. relation: `Halts ⟪e, y⟫` holds iff the `e`-th partial recursive function
halts on input `y`. -/
def Halts (x : ℕ) : Prop :=
  (Code.eval (Denumerable.ofNat Code (Nat.unpair x).1) (Nat.unpair x).2).Dom

/-- Foundation's pairing `⟪x, y⟫` on `ℕ` is Mathlib's `Nat.pair`. -/
lemma pair_eq_natPair (x y : ℕ) : ⟪x, y⟫ = Nat.pair x y := by
  simp [Arithmetic.pair, Nat.pair]

open Nat.Partrec in
/-- `Halts` is recursively enumerable. -/
lemma rePred_halts : REPred Halts := by
  have h : Partrec fun x : ℕ ↦
      Code.eval (Denumerable.ofNat Code (Nat.unpair x).1) (Nat.unpair x).2 :=
    Code.eval_part.comp ((Computable.ofNat Code).comp (Computable.fst.comp Computable.unpair))
      (Computable.snd.comp Computable.unpair)
  exact h.dom_re

/-- `Halts` is `Σ⁰₁`-definable without parameters, in every ω-model. -/
lemma definable_halts (𝓢 : Set (Set ℕ)) : (omega 𝓢).DefinablePred (𝚺⁰ 1) Halts :=
  Definable.of_firstOrder (rePred_iff_sigma1.mp rePred_halts)

open Nat.Partrec in
/-- **Enumeration of the r.e. predicates**: every r.e. predicate `R` is `Halts ⟪e, ·⟫` for some
index `e`. -/
lemma exists_halts {R : ℕ → Prop} (hR : REPred R) : ∃ e, ∀ y, R y ↔ Halts ⟪e, y⟫ := by
  have h : Partrec fun y : ℕ ↦ (Part.assert (R y) fun _ ↦ Part.some 0 : Part ℕ) :=
    hR.map (Computable.const 0).to₂
  obtain ⟨c, hc⟩ := Code.exists_code.1 (Partrec.nat_iff.1 h)
  refine ⟨Encodable.encode c, fun y ↦ ?_⟩
  simp only [Halts, pair_eq_natPair, Nat.unpair_pair, Denumerable.ofNat_encode, hc]
  exact ⟨fun h ↦ ⟨h, trivial⟩, fun ⟨h, _⟩ ↦ h⟩

/-- A predicate that is `Σ⁰₁`-definable without parameters is r.e. -/
lemma rePred_of_definable {R : ℕ → Prop} (h : (omega ∅).DefinablePred (𝚺⁰ 1) R) : REPred R := by
  obtain ⟨φ, hφ, hR⟩ := Definable.sigma01_of_subset (𝓑 := recSets)
    (Set.empty_subset _ |>.trans subset_deltaClosure) h
  have hcons : Computable fun x : ℕ ↦ x ::ᵥ List.Vector.nil :=
    Primrec.to_comp (Primrec.vector_cons.comp .id (.const _))
  exact ((rePred_realize_of_sigma1 hφ).comp hcons).of_eq fun x ↦ (hR _).symm

/-! ## Reading formulas through initial segments -/

/-- Positive reading of the set atoms through the pair `σ = ⟪a, p⟫` of finite sequences: the new
set variable through `p`, the parameters through `a`. -/
def prefPos {𝓐 : Set (Set ℕ)} (σ : ℕ) : Option 𝓐 → ℕ → Prop := fun X x ↦
  X.elim (x < lh (π₂ σ) ∧ znth (π₂ σ) x = 1) fun _ ↦ x < lh (π₁ σ) ∧ znth (π₁ σ) x = 1

/-- Negative reading of the set atoms through the pair `σ = ⟪a, p⟫`: the entries `0`. -/
def prefNeg {𝓐 : Set (Set ℕ)} (σ : ℕ) : Option 𝓐 → ℕ → Prop := fun X x ↦
  X.elim (x < lh (π₂ σ) ∧ znth (π₂ σ) x = 0) fun _ ↦ x < lh (π₁ σ) ∧ znth (π₁ σ) x = 0

/-- The truth of `φ` at `n` when its set atoms are read through the pair `σ` of finite
sequences. -/
def PrefEval {𝓐 : Set (Set ℕ)} (φ : GFormula 𝓐) (n σ : ℕ) : Prop :=
  EvalPN (prefPos σ) (prefNeg σ) id φ ![n]

/-- Reading a `Σ⁰₁` formula through finite sequences is `Σ⁰₁` without parameters. -/
lemma definable_prefEval {𝓐 : Set (Set ℕ)} {φ : GFormula 𝓐} (hφ : IsArithHier 𝚺 1 φ) :
    (omega ∅).DefinableRel (𝚺⁰ 1) (PrefEval φ) := by
  have hP : ∀ X : Option 𝓐, (omega ∅).DefinableRel (𝚺⁰ 1) fun σ x ↦ prefPos σ X x := fun X ↦ by
    cases X with
    | none =>
      change (omega ∅).Definable _ fun v ↦ v 1 < lh (π₂ (v 0)) ∧ znth (π₂ (v 0)) (v 1) = 1
      rm_definability
    | some Y =>
      change (omega ∅).Definable _ fun v ↦ v 1 < lh (π₁ (v 0)) ∧ znth (π₁ (v 0)) (v 1) = 1
      rm_definability
  have hN : ∀ X : Option 𝓐, (omega ∅).DefinableRel (𝚺⁰ 1) fun σ x ↦ prefNeg σ X x := fun X ↦ by
    cases X with
    | none =>
      change (omega ∅).Definable _ fun v ↦ v 1 < lh (π₂ (v 0)) ∧ znth (π₂ (v 0)) (v 1) = 0
      rm_definability
    | some Y =>
      change (omega ∅).Definable _ fun v ↦ v 1 < lh (π₁ (v 0)) ∧ znth (π₁ (v 0)) (v 1) = 0
      rm_definability
  refine (definable_evalPN hP hN hφ (.inr ⟨rfl, rfl⟩)).of_iff fun u ↦ ?_
  have : Fin.init u = ![u 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
  rw [this]
  rfl

/-! ## The universal `Σ⁰₁` predicate -/

/-- The `e`-th `Σ⁰₁` relation of `A` and `P`: some initial segments `a` of `A` and `p` of `P` of
the same length make the `e`-th partial recursive function halt on `(a, p, n)`. -/
def UnivSigma (A P : Set ℕ) (e n : ℕ) : Prop :=
  ∃ a p, IsBinarySeq a ∧ AgreesWith a A ∧ IsBinarySeq p ∧ AgreesWith p P ∧ lh a = lh p ∧
    Halts ⟪e, ⟪⟪a, p⟫, n⟫⟫

/-- **Enumeration of the `Σ⁰₁` relations of `A` and `P`**: a `Σ⁰₁` formula over the parameter `A`
and a new set variable is, at every set `P` for the new variable, the relation `UnivSigma A P e`
for one index `e`. -/
theorem exists_univSigma_iff {A : Set ℕ} {φ : GFormula ({A} : Set (Set ℕ))}
    (hφ : IsArithHier 𝚺 1 φ) : ∃ e, ∀ (P : Set ℕ) (n : ℕ), GEval φ P n ↔ UnivSigma A P e n := by
  have h := definable_prefEval hφ
  have hR : (omega ∅).DefinablePred (𝚺⁰ 1) fun y ↦ PrefEval φ (π₂ y) (π₁ y) := by
    rm_definability
  obtain ⟨e, he⟩ := exists_halts (rePred_of_definable hR)
  refine ⟨e, fun P n ↦ ?_⟩
  have key : GEval φ P n ↔ ∃ a p, IsBinarySeq a ∧ AgreesWith a A ∧ IsBinarySeq p ∧
      AgreesWith p P ∧ lh a = lh p ∧ PrefEval φ n ⟪a, p⟫ := by
    refine ⟨fun hg ↦ ?_, fun ⟨a, p, ha, haA, hp, hpP, hl, hE⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := EvalPN.exists_of_iUnion
        (Pm := fun m X x ↦ X.elim (x < m ∧ x ∈ P) fun Y ↦ x < m ∧ x ∈ Y.1)
        (Nm := fun m X x ↦ X.elim (x < m ∧ x ∉ P) fun Y ↦ x < m ∧ x ∉ Y.1)
        (fun m m' hmm X x hx ↦ by cases X with
          | none => exact ⟨hx.1.trans_le hmm, hx.2⟩
          | some Y => exact ⟨hx.1.trans_le hmm, hx.2⟩)
        (fun m m' hmm X x hx ↦ by cases X with
          | none => exact ⟨hx.1.trans_le hmm, hx.2⟩
          | some Y => exact ⟨hx.1.trans_le hmm, hx.2⟩)
        (fun X x hx ↦ by cases X with
          | none => exact ⟨x + 1, Nat.lt_succ_self x, hx⟩
          | some Y => exact ⟨x + 1, Nat.lt_succ_self x, by simpa using hx⟩)
        (fun X x hx ↦ by cases X with
          | none => exact ⟨x + 1, Nat.lt_succ_self x, hx⟩
          | some Y => exact ⟨x + 1, Nat.lt_succ_self x, by simpa using hx⟩)
        hφ (.inr ⟨rfl, rfl⟩) hg
      obtain ⟨a, ha, hla, haA⟩ := exists_binarySeq_agreesWith A m
      obtain ⟨p, hp, hlp, hpP⟩ := exists_binarySeq_agreesWith P m
      refine ⟨a, p, ha, haA, hp, hpP, hla.trans hlp.symm, ?_⟩
      refine EvalPN.mono (fun X x hx ↦ ?_) (fun X x hx ↦ ?_) hm
      · cases X with
        | none =>
          obtain ⟨hx, hxP⟩ := hx
          exact ⟨by simpa [hlp] using hx, by simp [(hpP x (hlp ▸ hx)).2 hxP]⟩
        | some Y =>
          obtain ⟨hx, hxP⟩ := hx
          rw [Set.mem_singleton_iff.1 Y.2] at hxP
          exact ⟨by simpa [hla] using hx, by simp [(haA x (hla ▸ hx)).2 hxP]⟩
      · cases X with
        | none =>
          obtain ⟨hx, hxP⟩ := hx
          refine ⟨by simpa [hlp] using hx, ?_⟩
          simpa using (hp.2 x (hlp ▸ hx)).resolve_right fun h1 ↦ hxP ((hpP x (hlp ▸ hx)).1 h1)
        | some Y =>
          obtain ⟨hx, hxP⟩ := hx
          rw [Set.mem_singleton_iff.1 Y.2] at hxP
          refine ⟨by simpa [hla] using hx, ?_⟩
          simpa using (ha.2 x (hla ▸ hx)).resolve_right fun h1 ↦ hxP ((haA x (hla ▸ hx)).1 h1)
    · refine EvalPN.mono (fun X x hx ↦ ?_) (fun X x hx ↦ ?_) hE
      · cases X with
        | none =>
          obtain ⟨hx, he⟩ := hx
          exact (hpP x (by simpa using hx)).1 (by simpa using he)
        | some Y =>
          obtain ⟨hx, he⟩ := hx
          have hY : Y.1 = A := Set.mem_singleton_iff.1 Y.2
          change x ∈ Y.1
          rw [hY]
          exact (haA x (by simpa using hx)).1 (by simpa using he)
      · cases X with
        | none =>
          obtain ⟨hx, he⟩ := hx
          have he' : znth p x = 0 := by simpa using he
          exact fun hxP ↦ zero_ne_one (he'.symm.trans ((hpP x (by simpa using hx)).2 hxP))
        | some Y =>
          obtain ⟨hx, he⟩ := hx
          have hY : Y.1 = A := Set.mem_singleton_iff.1 Y.2
          have he' : znth a x = 0 := by simpa using he
          change x ∉ Y.1
          rw [hY]
          exact fun hxP ↦ zero_ne_one (he'.symm.trans ((haA x (by simpa using hx)).2 hxP))
  rw [key]
  refine exists_congr fun a ↦ exists_congr fun p ↦ ?_
  have h1 : PrefEval φ n ⟪a, p⟫ ↔ Halts ⟪e, ⟪⟪a, p⟫, n⟫⟫ := by
    have := he ⟪⟪a, p⟫, n⟫
    simp only [pi₁_pair, pi₂_pair] at this
    exact this
  simp only [h1]

/-! ## The forcing relation -/

/-- `σ` forces the requirement `i = ⟪e, n⟫`: the initial segment `p` of `σ` of some length, with
the initial segment `a` of `A` of the same length, makes the `e`-th partial recursive function
halt on `(a, p, n)`. Then `UnivSigma A P e n` holds for every `P` extending `σ`. -/
def UnivForces (A : Set ℕ) (i σ : ℕ) : Prop :=
  ∃ a p, IsBinarySeq a ∧ AgreesWith a A ∧ Seq p ∧ lh p < lh σ + 1 ∧
    (∀ j < lh p, znth p j = znth σ j) ∧ lh a = lh p ∧ Halts ⟪π₁ i, ⟪⟪a, p⟫, π₂ i⟫⟫

/-- Forcing is `Σ⁰₁` in `A`, uniformly in the requirement and the sequence. -/
lemma definable_univForces (A : Set ℕ) : (omega {A}).DefinableRel (𝚺⁰ 1) (UnivForces A) := by
  have hH := definable_halts {A}
  have hA : A ∈ (omega {A}).sets := rfl
  have : (omega {A}).DefinableRel (𝚺⁰ 1) fun i σ ↦ ∃ a p : (omega {A}).N,
      (Seq a ∧ ∀ j < lh a, znth a j = 0 ∨ znth a j = 1) ∧ (∀ j < lh a, znth a j = 1 ↔ j ∈ A) ∧
      Seq p ∧ lh p < lh σ + 1 ∧ (∀ j < lh p, znth p j = znth σ j) ∧ lh a = lh p ∧
      Halts ⟪π₁ i, ⟪⟪a, p⟫, π₂ i⟫⟫ := by
    rm_definability
  exact this

/-- Forcing is preserved by extending the sequence. -/
lemma UnivForces.mono {A : Set ℕ} {i σ τ : ℕ} (hσ : Seq σ) (hτ : Seq τ) (hst : σ ⊆ τ)
    (h : UnivForces A i σ) : UnivForces A i τ := by
  obtain ⟨a, p, ha, haA, hp, hle, hpσ, hl, hH⟩ := h
  have hlh := le_def.1 (hσ.lh_le_of_subset hτ hst)
  exact ⟨a, p, ha, haA, hp, by omega, fun j hj ↦ (hpσ j hj).trans
    (hσ.znth_eq_of_subset hτ hst (by omega)), hl, hH⟩

/-- Forcing is sound: what a binary sequence forces holds of every set it agrees with. -/
lemma UnivForces.univSigma {A P : Set ℕ} {i σ : ℕ} (hσ : IsBinarySeq σ) (hσP : AgreesWith σ P)
    (h : UnivForces A i σ) : UnivSigma A P (π₁ i) (π₂ i) := by
  obtain ⟨a, p, ha, haA, hp, hle, hpσ, hl, hH⟩ := h
  exact ⟨a, p, ha, haA, ⟨hp, fun j hj ↦ (hpσ j hj) ▸ hσ.2 j (by omega)⟩,
    fun j hj ↦ (hpσ j hj) ▸ hσP j (by omega), hl, hH⟩

/-- Forcing is complete (the use principle): `UnivSigma A P e n` is forced by all binary
sequences of some length agreeing with `P`. -/
lemma UnivForces.complete {A P : Set ℕ} {i : ℕ} (h : UnivSigma A P (π₁ i) (π₂ i)) :
    ∃ m, ∀ σ, IsBinarySeq σ → lh σ = m → AgreesWith σ P → UnivForces A i σ := by
  obtain ⟨a, p, ha, haA, hp, hpP, hl, hH⟩ := h
  refine ⟨lh p, fun σ hσ hσl hσP ↦ ?_⟩
  have hpσ : p = σ := hp.1.ext_znth hσ.1 hσl.symm fun j hj ↦
    AgreesWith.znth_eq hp hσ hpP hσP hj (hσl ▸ hj)
  subst hpσ
  exact ⟨a, p, ha, haA, hp.1, by omega, fun _ _ ↦ rfl, hl, hH⟩

end Model

end ReverseMath
