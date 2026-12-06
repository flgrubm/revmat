module

public import ReverseMath.OmegaModel.UniversalSigma

/-!
# The low basis theorem

**Theorem** ([JockuschSoare1972]; [Simpson2009], §VIII.2). Every binary tree `T` with nodes of
every length that is `Π⁰₁` in a set `A` (in particular every such tree that is `Δ⁰₁` in `A`) has a
path `P` that is *low over `A`*: every set `Σ⁰₁`-definable with parameters `A` and `P` is
`Δ⁰₂`-definable with parameter `A`.

Computability is `Δ⁰₁`-definability in the standard model `ℕ`
([`OmegaModel.DeltaClosure`](##ReverseMath.OmegaModel.DeltaClosure)), so no oracle machines are
needed. The jump `(A ⊕ P)′` is itself a `Σ⁰₁` set with parameters `A` and `P`, and every
`Σ⁰₁` set is many-one reducible to it. Hence lowness over `A` is `(A ⊕ P)′ ≤_T A′`.

## Main definitions

* `Model.Low`: `P` is low over a family of sets `𝓐`.

## Main results

* `Model.exists_isPath_low`: **the low basis theorem**, for a `Π⁰₁` tree in `A` with nodes of
  every length.
* `Model.exists_isPath_low_of_mem_deltaClosure`: the same for an infinite binary tree that is
  `Δ⁰₁` in `A`.
* `Model.LowBasis.exists_isPath_deltaDefinable`: the construction for an abstract forcing
  relation: a path through the tree for which the set of true requirements is `Δ⁰₂`.
* `Model.Low.of_mem_deltaClosure`: a set computable from `𝓐` is low over `𝓐`.

## Implementation notes

### The construction

The requirements are indexed by `i = ⟪e, n⟫`: "the `e`-th `Σ⁰₁` relation of `A` and `P` holds at
`n`" (`UnivSigma`, [`OmegaModel.UniversalSigma`](##ReverseMath.OmegaModel.UniversalSigma)).
The conditions are the subtrees of `T`. They are trees that are `Π⁰₁` in `A`, uniformly in the
list of decisions made so far, as in the cone-avoidance basis theorem
([`OmegaModel.ConeAvoidance`](##ReverseMath.OmegaModel.ConeAvoidance)). A finite binary sequence
`σ` *forces* the requirement `i` if `UnivForces A i σ`, a relation that is `Σ⁰₁` in `A` uniformly
in `i` and `σ`. The requirements are met in the order of `i`. Given the decisions `s` for the
requirements below `i`, the current tree `T_s` consists of the nodes of `T` that do not force the
requirements `j < i` decided `0`. Requirement `i` is decided as follows.

1. If the nodes of `T_s` not forcing `i` have nodes of every length (a `Π⁰₁` condition in `A`,
   uniformly in `s` and `i`), decide `0` and pass to this subtree: every path makes `i` false,
   since a path making it true would agree with a forcing node of the subtree.
2. Otherwise decide `1`: all nodes of `T_s` of some length force `i`, so every path makes `i`
   true.

The sequence `d` of decisions is the unique sequence `s` that is *correct*: each entry `s j` is
`1` iff the test of step 1 fails for `s ↾ j`. Correctness is a bounded conjunction of
conditions "`Π⁰₁` iff a bit", so it is `Δ⁰₂` in `A`. The decision `d i` is `1` iff some correct
sequence of length `i + 1` ends in `1`, iff every correct sequence of length `i + 1` ends in
`1`, so `d` is `Δ⁰₂` in `A`. A path `P` through all the trees makes the requirement `i` true iff
`d i = 1`. A `Σ⁰₁` set with parameters `A` and `P` is `{n | UnivSigma A P e n}` for some `e`
(`exists_univSigma_iff`), that is, `{n | d ⟪e, n⟫ = 1}`, which is `Δ⁰₂` in `A`.

### Parameters

The theorem is stated for one parameter `A`, because a `Σ⁰₁` formula is read through finite
initial segments of `A` and of the new set, and these are coded as numbers. A finite family of
parameters is not needed: the staged construction of an ω-model of `WKL₀` all of whose sets are
low codes the paths chosen so far as one set
([`OmegaModel.LowModel`](##ReverseMath.OmegaModel.LowModel)).

### Consequences

* A substitution lemma at level 2
  ([`OmegaModel.LowCompose`](##ReverseMath.OmegaModel.LowCompose)) removes the parameter `∅` of
  the computable case and composes lowness along stages: every infinite computable binary tree
  has a path `P` with `Low ∅ P`, in particular a `Δ⁰₂` path (the Kreisel basis theorem).
* An ω-model of `WKL₀` all of whose sets are low is built in stages, as the ω-model of
  [`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal) omitting a given set
  ([`OmegaModel.LowModel`](##ReverseMath.OmegaModel.LowModel); [Simpson2009], §VIII.2).

## See also

* [`OmegaModel.UniversalSigma`](##ReverseMath.OmegaModel.UniversalSigma): the uniform forcing
  relation.
* [`OmegaModel.ConeAvoidance`](##ReverseMath.OmegaModel.ConeAvoidance): the cone-avoidance basis
  theorem, the same construction with fixed requirements.
* [`OmegaModel.LowCompose`](##ReverseMath.OmegaModel.LowCompose): substitution at level 2, lowness
  without parameters, the Kreisel basis theorem.
* [`OmegaModel.LowModel`](##ReverseMath.OmegaModel.LowModel): an ω-model of `WKL₀` of low sets.

## References

* [JockuschSoare1972]
* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-- **Lowness.** `P` is low over the family `𝓐`: every set `Σ⁰₁`-definable with parameters from
`𝓐` and `P` is `Δ⁰₂`-definable with parameters from `𝓐`. For `𝓐 = {A}` this says that the jump
`(A ⊕ P)′`, a `Σ⁰₁` set with parameters `A` and `P`, is `Δ⁰₂` in `A` (that is, computable from
`A′`), and conversely, since every `Σ⁰₁` set is many-one reducible to the jump. -/
def Low (𝓐 : Set (Set ℕ)) (P : Set ℕ) : Prop :=
  ∀ X : Set ℕ, (omega (insert P 𝓐)).DefinablePred (𝚺⁰ 1) (· ∈ X) →
    (omega 𝓐).DeltaDefinablePred 2 (· ∈ X)

/-- A set `Δ⁰₁` in `𝓐` is low over `𝓐`: a `Σ⁰₁` set with the extra parameter is `Σ⁰₁` in `𝓐`,
hence `Δ⁰₂`. -/
lemma Low.of_mem_deltaClosure {𝓐 : Set (Set ℕ)} {P : Set ℕ} (hP : P ∈ deltaClosure 𝓐) :
    Low 𝓐 P := fun _ hX ↦
  have h := Definable.sigma01_of_subset (Set.insert_subset hP subset_deltaClosure) hX
  ⟨h.arithHier_succ, h.arithHier_succ⟩

namespace LowBasis

/-! ## The construction for an abstract forcing relation -/

section Construction

variable (F : ℕ → ℕ → Prop) (T : ℕ → Prop)

/-- The sequence `σ` avoids the requirements `j' < j` that the decisions `s` mark with `0`: it
does not force them. -/
def Avoid (s j σ : ℕ) : Prop := ∀ j' < j, znth s j' = 1 ∨ ¬F j' σ

/-- Requirement `j` is *live* given the decisions `s` for the requirements below `j`: the nodes
of `T` that avoid the requirements decided `0` and do not force `j` have nodes of every length. -/
def Live (s j : ℕ) : Prop := ∀ L : ℕ, ∃ σ, lh σ = L ∧ T σ ∧ Avoid F s j σ ∧ ¬F j σ

/-- `s` is a correct sequence of decisions: a binary sequence whose entry `j` is `1` iff
requirement `j` is not live given the earlier entries. -/
def Correct (s : ℕ) : Prop := IsBinarySeq s ∧ ∀ j < lh s, (znth s j = 1 ↔ ¬Live F T s j)

variable {F T} {𝓑 : Set (Set ℕ)}

/-- Liveness is `Π⁰₁` when `F` is `Σ⁰₁` and `T` is a `Π⁰₁` set of binary sequences. -/
lemma definable_live (hF : (omega 𝓑).DefinableRel (𝚺⁰ 1) F)
    (hT : (omega 𝓑).DefinablePred (𝚷⁰ 1) T) (hTb : ∀ σ, T σ → IsBinarySeq σ) :
    (omega 𝓑).DefinableRel (𝚷⁰ 1) (Live F T) := by
  have h : (omega 𝓑).DefinableRel (𝚷⁰ 1) fun s j ↦ ∀ L : (omega 𝓑).N, ∃ σ < Exp.exp ⟪L, 1⟫,
      lh σ = L ∧ T σ ∧ (∀ j' < j, znth s j' = 1 ∨ ¬F j' σ) ∧ ¬F j σ := by
    rm_definability
  refine h.of_iff fun v ↦ forall_congr' fun L ↦
    ⟨fun ⟨σ, _, h⟩ ↦ ⟨σ, h⟩, fun ⟨σ, hl, hσ, h⟩ ↦ ⟨σ, ?_, hl, hσ, h⟩⟩
  exact (hTb σ hσ).lt_exp (le_def.2 (.inl hl))

/-- Correctness is `Δ⁰₂`: a bounded conjunction of equivalences between a bit and a `Π⁰₁`
condition. -/
lemma definable_correct (hL : (omega 𝓑).DefinableRel (𝚷⁰ 1) (Live F T)) :
    (omega 𝓑).DefinablePred (𝚺⁰ 2) (Correct F T) ∧
      (omega 𝓑).DefinablePred (𝚷⁰ 2) (Correct F T) := by
  have h₁ : (omega 𝓑).DefinablePred (𝚺⁰ 2) fun s ↦
      (Seq s ∧ ∀ j < lh s, znth s j = 0 ∨ znth s j = 1) ∧
        ∀ j < lh s, (znth s j = 1 ↔ ¬Live F T s j) := by
    rm_definability
  have h₂ : (omega 𝓑).DefinablePred (𝚷⁰ 2) fun s ↦
      (Seq s ∧ ∀ j < lh s, znth s j = 0 ∨ znth s j = 1) ∧
        ∀ j < lh s, (znth s j = 1 ↔ ¬Live F T s j) := by
    rm_definability
  exact ⟨h₁, h₂⟩

variable (F T) in
open Classical in
/-- The decision for requirement `k` given the decisions `s` for the earlier ones: `0` if the
requirement is live, `1` otherwise. -/
noncomputable def decBit (s k : ℕ) : ℕ := if Live F T s k then 0 else 1

variable (F T) in
/-- The decisions for the first `k` requirements, as a finite binary sequence. -/
noncomputable def dec : ℕ → ℕ
  | 0 => ∅
  | k + 1 => dec k ⁀' decBit F T (dec k) k

/-- The decision is `1` iff the requirement is not live. -/
lemma decBit_eq_one {s k : ℕ} : decBit F T s k = 1 ↔ ¬Live F T s k := by
  classical
  unfold decBit; split_ifs with h <;> simp [h]

/-- The decision is `0` iff the requirement is live. -/
lemma decBit_eq_zero {s k : ℕ} : decBit F T s k = 0 ↔ Live F T s k := by
  classical
  unfold decBit; split_ifs with h <;> simp [h]

/-- A decision is `0` or `1`. -/
lemma decBit_le {s k : ℕ} : decBit F T s k = 0 ∨ decBit F T s k = 1 := by
  classical
  unfold decBit; split_ifs <;> simp

/-- `dec (k + 1)` is `dec k` followed by the decision for `k`. -/
lemma dec_succ (k : ℕ) : dec F T (k + 1) = dec F T k ⁀' decBit F T (dec F T k) k := rfl

/-- `dec k` is a sequence of length `k`. -/
lemma seq_dec (k : ℕ) : Seq (dec F T k) ∧ lh (dec F T k) = k := by
  induction k with
  | zero => exact ⟨seq_empty, lh_empty⟩
  | succ k ih =>
    rw [dec_succ]
    exact ⟨ih.1.seqCons _, by rw [ih.1.lh_seqCons, ih.2]⟩

/-- The last entry of `dec (k + 1)` is the decision for `k`. -/
lemma znth_dec_self (k : ℕ) : znth (dec F T (k + 1)) k = decBit F T (dec F T k) k := by
  have := (seq_dec (F := F) (T := T) k).1.znth_seqCons_lh (x := decBit F T (dec F T k) k)
  rwa [(seq_dec (F := F) (T := T) k).2] at this

/-- The entries of `dec k` do not depend on `k`. -/
lemma znth_dec_of_lt {j k : ℕ} (h : j < k) :
    znth (dec F T k) j = znth (dec F T (j + 1)) j := by
  induction k, h using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [dec_succ, (seq_dec (F := F) (T := T) k).1.znth_seqCons_of_lt
      (by rw [(seq_dec (F := F) (T := T) k).2]; omega), ih]

/-- `dec k` is a binary sequence. -/
lemma isBinarySeq_dec (k : ℕ) : IsBinarySeq (dec F T k) := by
  refine ⟨(seq_dec k).1, fun i hi ↦ ?_⟩
  rw [(seq_dec (F := F) (T := T) k).2] at hi
  rw [znth_dec_of_lt hi, znth_dec_self]
  exact decBit_le

/-- Avoiding the requirements below `j` depends only on the entries below `j`. -/
lemma avoid_congr {s s' j σ : ℕ} (h : ∀ j' < j, znth s j' = znth s' j') :
    Avoid F s j σ ↔ Avoid F s' j σ :=
  forall_congr' fun j' ↦ imp_congr_right fun hj ↦ by rw [h j' hj]

/-- Liveness of `j` depends only on the entries below `j`. -/
lemma live_congr {s s' j : ℕ} (h : ∀ j' < j, znth s j' = znth s' j') :
    Live F T s j ↔ Live F T s' j :=
  forall_congr' fun _ ↦ exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (avoid_congr h) Iff.rfl

/-- Liveness of `j` in a longer sequence of decisions is liveness in `dec j`. -/
lemma live_dec {j k : ℕ} (hjk : j ≤ k) : Live F T (dec F T k) j ↔ Live F T (dec F T j) j :=
  live_congr fun _ hj' ↦ (znth_dec_of_lt (hj'.trans_le hjk)).trans (znth_dec_of_lt hj').symm

/-- The entry `j` of `dec (j + 1)` is `1` iff requirement `j` is not live. -/
lemma dec_bit (j : ℕ) : znth (dec F T (j + 1)) j = 1 ↔ ¬Live F T (dec F T j) j := by
  rw [znth_dec_self, decBit_eq_one]

/-- The sequences `dec k` are correct. -/
lemma correct_dec (k : ℕ) : Correct F T (dec F T k) :=
  ⟨isBinarySeq_dec k, fun j hj ↦ by
    rw [(seq_dec (F := F) (T := T) k).2] at hj
    rw [znth_dec_of_lt hj, dec_bit, live_dec hj.le]⟩

/-- A correct sequence of decisions has the entries of `dec`: correct sequences are unique. -/
lemma znth_eq_dec {s : ℕ} (hs : Correct F T s) :
    ∀ j < lh s, znth s j = znth (dec F T (j + 1)) j := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    have hlive : Live F T s j ↔ Live F T (dec F T j) j := live_congr fun j' hj' ↦ by
      rw [ih j' hj' (hj'.trans hj), znth_dec_of_lt hj']
    have h1 : znth s j = 1 ↔ znth (dec F T (j + 1)) j = 1 :=
      (hs.2 j hj).trans ((not_congr hlive).trans (dec_bit j).symm)
    have hb' := (isBinarySeq_dec (F := F) (T := T) (j + 1)).2 j (by rw [(seq_dec _).2]; omega)
    rcases hs.1.2 j hj with h | h <;> rcases hb' with h' | h' <;> simp_all

/-- Binary sequences of length `i + 1` are bounded. -/
lemma lt_exp_of_binary {s i : ℕ} (hs : IsBinarySeq s) (hl : lh s = i + 1) :
    s < Exp.exp ⟪i + 1, 1⟫ :=
  hs.lt_exp (le_def.2 (.inl hl))

/-- Requirement `i` is decided `1` iff some correct sequence of length `i + 1` ends in `1`. -/
lemma not_live_dec_iff_exists (i : ℕ) : ¬Live F T (dec F T i) i ↔
    ∃ s < Exp.exp ⟪i + 1, 1⟫, Correct F T s ∧ lh s = i + 1 ∧ znth s i = 1 := by
  refine ⟨fun h ↦ ⟨dec F T (i + 1), ?_, correct_dec _, by rw [(seq_dec _).2], (dec_bit i).2 h⟩,
    fun ⟨s, _, hs, hl, h1⟩ ↦ ?_⟩
  · exact lt_exp_of_binary (isBinarySeq_dec _) (by rw [(seq_dec (F := F) (T := T) _).2])
  · rw [← dec_bit, ← znth_eq_dec hs i (by omega)]
    exact h1

/-- Requirement `i` is decided `1` iff every correct sequence of length `i + 1` ends in `1`. -/
lemma not_live_dec_iff_forall (i : ℕ) : ¬Live F T (dec F T i) i ↔
    ∀ s < Exp.exp ⟪i + 1, 1⟫, Correct F T s → lh s = i + 1 → znth s i = 1 := by
  refine ⟨fun h s _ hs hl ↦ ?_, fun h ↦ ?_⟩
  · rw [znth_eq_dec hs i (by omega)]
    exact (dec_bit i).2 h
  · refine (dec_bit i).1 (h _ ?_ (correct_dec _) (by rw [(seq_dec (F := F) (T := T) _).2]))
    exact lt_exp_of_binary (isBinarySeq_dec _) (by rw [(seq_dec (F := F) (T := T) _).2])

/-- **The decisions are `Δ⁰₂`**: the set of requirements decided `1` is `Δ⁰₂`. -/
lemma deltaDefinable_dec (hL : (omega 𝓑).DefinableRel (𝚷⁰ 1) (Live F T)) :
    (omega 𝓑).DeltaDefinablePred 2 fun i ↦ ¬Live F T (dec F T i) i := by
  obtain ⟨hC₁, hC₂⟩ := definable_correct hL
  have h₁ : (omega 𝓑).DefinablePred (𝚺⁰ 2) fun i ↦ ∃ s < Exp.exp ⟪i + 1, 1⟫,
      Correct F T s ∧ lh s = i + 1 ∧ znth s i = 1 := by
    rm_definability
  have h₂ : (omega 𝓑).DefinablePred (𝚷⁰ 2) fun i ↦ ∀ s < Exp.exp ⟪i + 1, 1⟫,
      Correct F T s → lh s = i + 1 → znth s i = 1 := by
    rm_definability
  exact ⟨h₁.of_iff fun v ↦ (not_live_dec_iff_exists _).symm,
    h₂.of_iff fun v ↦ (not_live_dec_iff_forall _).symm⟩

/-! ### The trees -/

variable (F T) in
/-- The tree at stage `k`: the nodes of `T` avoiding the requirements below `k` decided `0`. -/
def Stage (k σ : ℕ) : Prop := T σ ∧ Avoid F (dec F T k) k σ

/-- Avoiding the requirements below `k + 1` is avoiding those below `k` and requirement `k`. -/
lemma avoid_dec_succ_iff {k σ : ℕ} :
    Avoid F (dec F T (k + 1)) (k + 1) σ ↔
      Avoid F (dec F T k) k σ ∧ (znth (dec F T (k + 1)) k = 1 ∨ ¬F k σ) := by
  unfold Avoid
  rw [Nat.forall_lt_succ_right]
  refine and_congr (forall_congr' fun j' ↦ imp_congr_right fun hj' ↦ ?_) Iff.rfl
  rw [znth_dec_of_lt (F := F) (T := T) (j := j') (k := k + 1) (by omega),
    znth_dec_of_lt (F := F) (T := T) hj']

/-- The trees decrease. -/
lemma Stage.succ {k σ : ℕ} (h : Stage F T (k + 1) σ) : Stage F T k σ :=
  ⟨h.1, (avoid_dec_succ_iff.1 h.2).1⟩

/-- The tree at stage `0` is `T`. -/
lemma stage_zero {σ : ℕ} : Stage F T 0 σ ↔ T σ :=
  ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun _ hj' ↦ absurd hj' (Nat.not_lt_zero _)⟩⟩

/-- Each tree is a binary tree, provided forcing is monotone. -/
lemma isBinaryTree_stage (hmono : ∀ i σ τ : ℕ, Seq σ → Seq τ → σ ⊆ τ → F i σ → F i τ)
    (hTb : ∀ σ, T σ → IsBinarySeq σ) (hTc : ∀ σ τ : ℕ, T σ → Seq τ → τ ⊆ σ → T τ) (k : ℕ) :
    IsBinaryTree {σ | Stage F T k σ} :=
  ⟨fun σ hσ ↦ hTb σ hσ.1, fun σ hσ τ hτ hτσ ↦ ⟨hTc σ τ hσ.1 hτ hτσ, fun j' hj' ↦
    (hσ.2 j' hj').imp_right fun hnF hFτ ↦
      hnF (hmono j' τ σ hτ (hTb σ hσ.1).1 hτσ hFτ)⟩⟩

/-- Each tree has nodes of every length: a live requirement leaves the nodes that do not force
it, and otherwise the tree is not changed. -/
lemma stage_lengths (hTl : ∀ L, ∃ σ, T σ ∧ lh σ = L) (k L : ℕ) :
    ∃ σ, Stage F T k σ ∧ lh σ = L := by
  induction k with
  | zero =>
    obtain ⟨σ, h₁, h₂⟩ := hTl L
    exact ⟨σ, stage_zero.2 h₁, h₂⟩
  | succ k ih =>
    by_cases hE : Live F T (dec F T k) k
    · obtain ⟨σ, hl, hσT, hav, hnF⟩ := hE L
      exact ⟨σ, ⟨hσT, avoid_dec_succ_iff.2 ⟨hav, .inr hnF⟩⟩, hl⟩
    · obtain ⟨σ, hσ, hl⟩ := ih
      refine ⟨σ, ⟨hσ.1, avoid_dec_succ_iff.2 ⟨hσ.2, .inl ?_⟩⟩, hl⟩
      rw [znth_dec_self]
      exact decBit_eq_one.2 hE

/-! ### The abstract low basis theorem -/

/-- **The construction of the low basis theorem for an abstract forcing relation.** Let `T` be a
`Π⁰₁` set of binary sequences, closed under initial segments, with nodes of every length. Let
`F i σ` ("`σ` forces requirement `i`") be `Σ⁰₁`, monotone, sound and complete for the
requirements `Holds i P`. Then `T` has a path `P` for which the set of requirements that hold is
`Δ⁰₂`. -/
theorem exists_isPath_deltaDefinable
    (hTd : (omega 𝓑).DefinablePred (𝚷⁰ 1) T) (hTb : ∀ σ, T σ → IsBinarySeq σ)
    (hTc : ∀ σ τ : ℕ, T σ → Seq τ → τ ⊆ σ → T τ) (hTl : ∀ L, ∃ σ, T σ ∧ lh σ = L)
    (hF : (omega 𝓑).DefinableRel (𝚺⁰ 1) F)
    (hmono : ∀ i σ τ : ℕ, Seq σ → Seq τ → σ ⊆ τ → F i σ → F i τ)
    {Holds : ℕ → Set ℕ → Prop}
    (hsound : ∀ (i σ : ℕ) (P : Set ℕ), IsBinarySeq σ → AgreesWith σ P → F i σ → Holds i P)
    (hcomplete : ∀ (i : ℕ) (P : Set ℕ), Holds i P → ∃ m, ∀ σ, IsBinarySeq σ → lh σ = m →
      AgreesWith σ P → F i σ) :
    ∃ P, IsPath {σ | T σ} P ∧ (omega 𝓑).DeltaDefinablePred 2 fun i ↦ Holds i P := by
  have hanti : Antitone fun k ↦ {σ | Stage F T k σ} :=
    antitone_nat_of_succ_le fun k σ h ↦ Stage.succ h
  have hbin := isBinaryTree_stage hmono hTb hTc (F := F)
  obtain ⟨P, hP⟩ := IsBinaryTree.exists_isPath (T := ⋂ k, {σ | Stage F T k σ})
    ⟨fun s hs ↦ (hbin 0).isBinarySeq (Set.mem_iInter.1 hs 0),
      fun s hs t ht hts ↦ Set.mem_iInter.2 fun k ↦
        (hbin k).mem_of_subset (Set.mem_iInter.1 hs k) ht hts⟩
    (exists_mem_iInter_of_antitone hanti hbin fun k L ↦ by
      obtain ⟨σ, hσ, hl⟩ := stage_lengths hTl k L
      exact ⟨σ, hσ, hl⟩)
  have hPk (k : ℕ) : IsPath {σ | Stage F T k σ} P := hP.mono (Set.iInter_subset _ k)
  have hholds (i : ℕ) : Holds i P ↔ ¬Live F T (dec F T i) i := by
    refine ⟨fun hS ↦ ?_, fun hE ↦ ?_⟩
    · intro hE
      obtain ⟨m, hm⟩ := hcomplete i P hS
      obtain ⟨σ, hσ, hl, hσP⟩ := (hPk (i + 1)).exists_agreesWith m
      have hbit : znth (dec F T (i + 1)) i = 0 := by
        rw [znth_dec_self]
        exact decBit_eq_zero.2 hE
      rcases hσ.2 i (Nat.lt_succ_self i) with h1 | hnF
      · rw [hbit] at h1
        exact zero_ne_one h1
      · exact hnF (hm σ (hTb σ hσ.1) hl hσP)
    · unfold Live at hE
      push Not at hE
      obtain ⟨L, hL⟩ := hE
      obtain ⟨σ, hσ, hl, hσP⟩ := (hPk i).exists_agreesWith L
      exact hsound i σ P (hTb σ hσ.1) hσP (hL σ hl hσ.1 hσ.2)
  have hD := deltaDefinable_dec (definable_live hF hTd hTb)
  exact ⟨P, (hPk 0).mono fun σ h ↦ stage_zero.1 h,
    hD.1.of_iff fun v ↦ (hholds _).symm, hD.2.of_iff fun v ↦ (hholds _).symm⟩

end Construction

end LowBasis

/-! ## The low basis theorem -/

/-- Composing a `Δ⁰₂` predicate with the pairing function `n ↦ ⟪e, n⟫` keeps it `Δ⁰₂`. -/
lemma deltaDefinablePred_comp_pair {𝓑 : Set (Set ℕ)} {D : ℕ → Prop}
    (hD : (omega 𝓑).DeltaDefinablePred 2 D) (e : (omega 𝓑).N) :
    (omega 𝓑).DeltaDefinablePred 2 fun n ↦ D ⟪e, n⟫ := by
  obtain ⟨h₁, h₂⟩ := hD
  exact ⟨by rm_definability, by rm_definability⟩

/-- **The low basis theorem** ([JockuschSoare1972]; [Simpson2009], §VIII.2). Every binary tree
`T` with nodes of every length that is `Π⁰₁` in `A` has a path `P` that is low over `A`: every
set `Σ⁰₁`-definable from `A` and `P` is `Δ⁰₂`-definable from `A`. Equivalently,
`(A ⊕ P)′ ≤_T A′`. -/
theorem exists_isPath_low (A : Set ℕ) {T : Set ℕ}
    (hT : (omega {A}).DefinablePred (𝚷⁰ 1) (· ∈ T)) (hBT : IsBinaryTree T)
    (hlen : ∀ L : ℕ, ∃ s ∈ T, lh s = L) : ∃ P, IsPath T P ∧ Low {A} P := by
  obtain ⟨P, hP, hD⟩ := LowBasis.exists_isPath_deltaDefinable (𝓑 := {A}) (T := (· ∈ T))
    (F := UnivForces A) (Holds := fun i P ↦ UnivSigma A P (π₁ i) (π₂ i)) hT
    (fun σ hσ ↦ hBT.isBinarySeq hσ) (fun σ τ hσ hτ hτσ ↦ hBT.mem_of_subset hσ hτ hτσ)
    (fun L ↦ let ⟨s, hs, hl⟩ := hlen L; ⟨s, hs, hl⟩) (definable_univForces A)
    (fun i σ τ hσ hτ hστ h ↦ h.mono hσ hτ hστ)
    (fun i σ P hσ hσP h ↦ h.univSigma hσ hσP) (fun i P h ↦ UnivForces.complete h)
  refine ⟨P, hP, fun X hX ↦ ?_⟩
  obtain ⟨φ₀, hφ₀, hXφ⟩ := hX
  -- The formula for `X` over `{P, A}`, as a formula over `A` and the new set variable.
  let g : ↥(insert P ({A} : Set (Set ℕ))) → Option ↥({A} : Set (Set ℕ)) := fun Y ↦
    if h : Y.1 ∈ ({A} : Set (Set ℕ)) then some ⟨Y.1, h⟩ else none
  have hg (Y : ↥(insert P ({A} : Set (Set ℕ)))) : (g Y).elim P Subtype.val = Y.1 := by
    by_cases h : Y.1 ∈ ({A} : Set (Set ℕ))
    · simp only [g]
      split_ifs
      rfl
    · simp only [g, h, dite_false, Option.elim_none]
      exact ((Set.mem_insert_iff.1 Y.2).resolve_right h).symm
  have hgeval (n : ℕ) : GEval (mapSets g φ₀) P n ↔
      (omega (insert P ({A} : Set (Set ℕ)))).Realize φ₀ ![n] := by
    simp only [GEval, evalPN_mapSets, hg]
    exact (realize_iff_evalPN hφ₀.isArith _).symm
  obtain ⟨e, he⟩ := exists_univSigma_iff (A := A) (φ := mapSets g φ₀) hφ₀.mapSets
  have hXe (n : ℕ) : n ∈ X ↔ UnivSigma A P (π₁ ⟪e, n⟫) (π₂ ⟪e, n⟫) := by
    simp only [pi₁_pair, pi₂_pair]
    rw [← he P n, hgeval n]
    exact hXφ ![n]
  obtain ⟨h₁, h₂⟩ := deltaDefinablePred_comp_pair hD e
  exact ⟨h₁.of_iff fun v ↦ (hXe _).symm, h₂.of_iff fun v ↦ (hXe _).symm⟩

/-- **The low basis theorem for `Δ⁰₁` trees** ([JockuschSoare1972]). Every infinite binary tree
that is `Δ⁰₁` in `A` has a path that is low over `A`. -/
theorem exists_isPath_low_of_mem_deltaClosure (A : Set ℕ) {T : Set ℕ}
    (hT : T ∈ deltaClosure {A}) (hBT : IsBinaryTree T) (hinf : IsInfinite T) :
    ∃ P, IsPath T P ∧ Low {A} P :=
  let C := PiTree.ofMem hT hBT hinf
  exists_isPath_low A C.definable C.isBinaryTree C.lengths

/-- **The low basis theorem for computable trees** ([JockuschSoare1972]): every infinite computable
binary tree has a path `P` with `P′ ≤_T ∅′`. The parameter `∅` (the empty set) is trivial. -/
theorem exists_isPath_low_of_computablePred {T : Set ℕ} (hT : ComputablePred (· ∈ T))
    (hBT : IsBinaryTree T) (hinf : IsInfinite T) : ∃ P, IsPath T P ∧ Low {∅} P :=
  have h := definable_delta01_of_computablePred ({∅} : Set (Set ℕ)) hT
  exists_isPath_low_of_mem_deltaClosure ∅ ⟨h.1, h.2⟩ hBT hinf

end Model

end ReverseMath
