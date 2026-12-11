module

public import ReverseMath.OmegaModel.DeltaClosure
public import ReverseMath.OmegaModel.Full
public import ReverseMath.Principles.AnalyticChoice
public import ReverseMath.Principles.IteratedJump

/-!
# `ACA₀⁺` does not prove `ATR₀`

[`ACA₀⁺`](##ReverseMath.ACA₀Plus) is [`ACA₀`](##ReverseMath.ACA₀) plus the axiom that every set `X`
has an *`ω`-jump*: a set whose columns are the Turing jumps `X, X′, X″, …`. So `ACA₀⁺` allows the
Turing jump to be iterated along the natural numbers, and [`ATR₀`](##ReverseMath.ATR₀) allows this
along every well-ordering. This module shows that `ACA₀⁺` does not prove `ATR₀`. The countermodel is
closed under the `ω`-jump, but it does not contain the sequence of all iterates of the `ω`-jump that
start with `∅`.

## Main definitions

* `Model.omegaJumps W`: one set that contains, as its columns, the `ω`-jumps of all sets computable
  in `W`.
* `Model.omegaIter n`: the `n`-th iterate of `omegaJumps`, starting with `∅`.
* `Model.omegaJumpSets`: the sets computable from some `omegaIter n`. They are the sets of the
  model; its numbers are the natural numbers.

## Main results

* `Model.omegaJumpSets_aca₀Plus`: the model satisfies `ACA₀⁺`.
* `Model.not_sigma1AC_omegaJumpSets`: the model does not satisfy arithmetical choice. This principle
  says, for every arithmetical formula `θ`: if for every `n` there is a set `X` with `θ(n, X)`, then
  one set collects such sets for all `n`.
* `not_aca₀Plus_entails_atr₀`: `ACA₀⁺` does not prove `ATR₀`.
* `not_aca₀Plus_entails_sigma1AC₀`: for every `k`, `ACA₀⁺` does not prove
  [`Σ¹ₖ-AC₀`](##ReverseMath.Sigma1AC₀), which is `ACA₀` with the same principle for `Σ¹ₖ` formulas.

## Implementation notes

**The model satisfies `ACA₀⁺`.** If `X` is computable in `omegaIter n`, then the `ω`-jump of `X` is
computable in `omegaIter (n + 1)`, by the definition of `omegaJumps`. With only the `ω`-jump of `W`
in place of `omegaJumps W`, one would have to show that the `ω`-jump of every set computable in `W`
is computable in the `ω`-jump of `W`.

**Arithmetical choice fails.** The model contains every finite part of the sequence
`omegaIter 0, omegaIter 1, …`: for every `n`, it contains a set `Y` whose columns `0, …, n` are
`omegaIter 0, …, omegaIter n`. This is an arithmetical condition on `Y` and `n`. So arithmetical
choice would give a single set of the model that collects such a `Y` for every `n`, and this set
computes the whole sequence. But no set of the model does. Such a set would be computable from
`omegaIter n` for some `n`. It computes `omegaIter (n + 1)`, and hence the Turing jump of
`omegaIter n`, which is not computable from `omegaIter n`.

**`ATR₀` fails**, because `ATR₀` proves `Σ¹₁` choice
([`ATR₀.toSigma1AC₀`](##ReverseMath.ATR₀.toSigma1AC₀)), which includes arithmetical choice.

## See also

* [`OmegaModel.ArithChoice`](##ReverseMath.OmegaModel.ArithChoice): arithmetical choice fails in
  the model of the arithmetical sets, which is a model of `ACA₀` but not of `ACA₀⁺`.
* [`OmegaModel.Hyperjump`](##ReverseMath.OmegaModel.Hyperjump): the same construction with the
  hyperjump in place of the `ω`-jump, a model of `Π¹₁-CA₀`.

## References

* [Simpson2009], §X.3 (for `ACA₀⁺`) and Theorem V.8.3 (`ATR₀` proves `Σ¹₁` choice)
-/

@[expose] public section

universe u

namespace ReverseMath

namespace Model

/-! ## The sequence of `ω`-jumps -/

/-- The `i`-th Turing jump `W⁽ⁱ⁾` of a set `W` of natural numbers. -/
def jumpIter (W : Set ℕ) : ℕ → Set ℕ
  | 0 => W
  | i + 1 => jump (𝔐 := full) (jumpIter W i)

/-- One set that contains, as its columns, the `ω`-jumps of all sets computable in `W`. Column `e`
of `omegaJumps W` is the `ω`-jump of column `e` of `W′`. The columns of `W′` include all sets
computable in `W` ([`RCA₀.exists_eq_column_jump`](##ReverseMath.RCA₀.exists_eq_column_jump)). -/
def omegaJumps (W : Set ℕ) : Set ℕ :=
  {p | π₂ (π₂ p) ∈ jumpIter (column (𝔐 := full) (jump (𝔐 := full) W) (π₁ p)) (π₁ (π₂ p))}

/-- The iterated `ω`-jumps of `∅`: `omegaIter 0 = ∅`, and `omegaIter (n + 1)` collects the `ω`-jumps
of all sets computable in `omegaIter n`. -/
def omegaIter : ℕ → Set ℕ
  | 0 => ∅
  | n + 1 => omegaJumps (omegaIter n)

/-- The sets of the model: the subsets of `ℕ` that are computable from some iterated `ω`-jump of
`∅`. -/
def omegaJumpSets : Set (Set ℕ) := ⋃ n, deltaClosure {omegaIter n}

/-- `X` is in `omegaJumpSets` iff it is Turing reducible to some iterated `ω`-jump of `∅`. -/
lemma mem_omegaJumpSets {X : Set ℕ} :
    X ∈ omegaJumpSets ↔ ∃ n, TuringLE (𝔐 := full) X (omegaIter n) := by
  simp only [omegaJumpSets, Set.mem_iUnion]; rfl

/-- The iterated `ω`-jumps of `∅` are in `omegaJumpSets`. -/
lemma omegaIter_mem (n : ℕ) : omegaIter n ∈ omegaJumpSets :=
  mem_omegaJumpSets.2 ⟨n, TuringLE.refl _⟩

/-- Column `e` of `omegaJumps W` is the `ω`-jump of column `e` of `W′`. -/
private lemma isOmegaJump_column (W : Set ℕ) (e : ℕ) :
    IsOmegaJump (𝔐 := full) (column (𝔐 := full) (jump (𝔐 := full) W) e)
      (column (𝔐 := full) (omegaJumps W) e) := by
  have h (i : ℕ) : column (𝔐 := full) (column (𝔐 := full) (omegaJumps W) e) i =
      jumpIter (column (𝔐 := full) (jump (𝔐 := full) W) e) i := by
    ext x
    change (⟪e, ⟪i, x⟫⟫ : ℕ) ∈ omegaJumps W ↔ _
    simp [omegaJumps]
  exact ⟨h 0, fun i ↦ (h (i + 1)).trans (by rw [h i]; rfl)⟩

/-- If `X` is computable in `W`, then the `ω`-jump of `X` is computable in `omegaJumps W`. -/
private lemma exists_isOmegaJump {X W : Set ℕ} (h : TuringLE (𝔐 := full) X W) :
    ∃ Y, TuringLE (𝔐 := full) Y (omegaJumps W) ∧ IsOmegaJump (𝔐 := full) X Y := by
  obtain ⟨e, rfl⟩ := RCA₀.exists_eq_column_jump (𝔐 := full) (Set.mem_univ _) h.1
  exact ⟨_, column_turingLE (𝔐 := full) _ _, isOmegaJump_column W e⟩

/-- If `X` is computable in `W`, then the Turing jump of `X` is computable in `omegaJumps W`. -/
private lemma jump_turingLE_omegaJumps {X W : Set ℕ} (h : TuringLE (𝔐 := full) X W) :
    TuringLE (𝔐 := full) (jump (𝔐 := full) X) (omegaJumps W) := by
  obtain ⟨Y, hY, h0, hS⟩ := exists_isOmegaJump h
  have h1 := hS (0 : ℕ)
  rw [h0] at h1
  exact h1 ▸ RCA₀.turingLE_trans (Set.mem_univ _) (column_turingLE (𝔐 := full) Y _) hY

/-- The sets computable in `omegaIter n` increase with `n`. -/
private lemma monotone_omegaIter : Monotone fun n ↦ deltaClosure {omegaIter n} :=
  monotone_nat_of_le_succ fun _ ↦ deltaClosure_subset <| Set.singleton_subset_iff.2 <|
    RCA₀.turingLE_trans (𝔐 := full) (Set.mem_univ _) (RCA₀.turingLE_jump (Set.mem_univ _))
      (jump_turingLE_omegaJumps (TuringLE.refl _))

/-! ## The model -/

/-- `omegaJumpSets` is a model of `RCA₀`: every set that is computable from finitely many of its
sets is one of its sets. -/
instance omegaJumpSets_rca₀ : RCA₀ (omega omegaJumpSets) := by
  have : omegaJumpSets = deltaClosure (⋃ n, deltaClosure {omegaIter n}) := by
    rw [deltaClosure_iUnion monotone_omegaIter]; simp [omegaJumpSets]
  rw [this]; exact deltaClosure_rca₀ _

/-- `omegaJumpSets` is a model of `ACA₀`, because it is closed under the Turing jump. -/
instance omegaJumpSets_aca₀ : ACA₀ (omega omegaJumpSets) :=
  (aca₀_iff _).2 ⟨inferInstance, RCA₀.aca_iff_jump_mem.2 fun _ hX ↦
    let ⟨n, hn⟩ := mem_omegaJumpSets.1 hX
    mem_omegaJumpSets.2 ⟨n + 1, jump_turingLE_omegaJumps hn⟩⟩

/-- **`omegaJumpSets` is a model of `ACA₀⁺`**: if `X` is computable in `omegaIter n`, then its
`ω`-jump is computable in `omegaIter (n + 1)`. -/
instance omegaJumpSets_aca₀Plus : ACA₀Plus (omega omegaJumpSets) where
  exists_isOmegaJump X hX := by
    obtain ⟨n, hn⟩ := mem_omegaJumpSets.1 hX
    obtain ⟨Y, hY, h⟩ := exists_isOmegaJump hn
    exact ⟨Y, mem_omegaJumpSets.2 ⟨n + 1, hY⟩, h⟩

/-! ## Arithmetical choice fails -/

/-- "The columns `0, …, n` of `Y` are `omegaIter 0, …, omegaIter n`", as an arithmetical condition
that makes sense in every model: column `0` is empty, and for `i < n` and every `e`, column `e` of
column `i + 1` is the `ω`-jump of column `e` of the Turing jump of column `i`. -/
private def IsOmegaSeq {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (Y : Set 𝔐.N) (n : 𝔐.N) : Prop :=
  (∀ x, x ∉ column Y 0) ∧ ∀ i < n, ∀ e,
    IsOmegaJump (column (jump (column Y i)) e) (column (column Y (i + 1)) e)

/-- `IsOmegaSeq Y n` is an arithmetical condition on `Y` and `n`. -/
private lemma udefinable_isOmegaSeq {𝔐 : Model.{u}} [RCA₀ 𝔐] :
    𝔐.UDefinablePred .arith fun Y n ↦ IsOmegaSeq Y n := by
  have := jump_udefinable (𝔐 := 𝔐)
  simp only [IsOmegaSeq, IsOmegaJump, Set.ext_iff, mem_column]
  rm_definability

/-- The `ω`-jump of a set is unique. -/
private lemma isOmegaJump_unique {X Y Z : Set ℕ} (hY : IsOmegaJump (𝔐 := full) X Y)
    (hZ : IsOmegaJump (𝔐 := full) X Z) : Y = Z := by
  have h (i : ℕ) : column (𝔐 := full) Y i = column (𝔐 := full) Z i := by
    induction i with
    | zero => exact hY.1.trans hZ.1.symm
    | succ i ih => exact (hY.2 i).trans (ih ▸ (hZ.2 i).symm)
  ext p
  obtain ⟨i, x, rfl⟩ : ∃ i x : ℕ, p = ⟪i, x⟫ := ⟨π₁ p, π₂ p, by simp⟩
  exact Set.ext_iff.1 (h i) x

/-- For sets of natural numbers, `IsOmegaSeq Y n` says that the columns `0, …, n` of `Y` are
`omegaIter 0, …, omegaIter n`. -/
private lemma isOmegaSeq_iff {Y : Set ℕ} {n : ℕ} : IsOmegaSeq (𝔐 := full) Y n ↔
    ∀ i ≤ n, column (𝔐 := full) Y i = omegaIter i := by
  constructor
  · rintro ⟨h0, h⟩ i
    induction i with
    | zero => exact fun _ ↦ Set.eq_empty_iff_forall_notMem.2 h0
    | succ i ih =>
      intro hi
      have hc (e : ℕ) : column (𝔐 := full) (column (𝔐 := full) Y (i + 1 : ℕ)) e =
          column (𝔐 := full) (omegaIter (i + 1)) e :=
        isOmegaJump_unique (h i hi e) (ih (by omega) ▸ isOmegaJump_column (omegaIter i) e)
      ext p
      obtain ⟨e, x, rfl⟩ : ∃ e x : ℕ, p = ⟪e, x⟫ := ⟨π₁ p, π₂ p, by simp⟩
      exact Set.ext_iff.1 (hc e) x
  · intro h
    refine ⟨fun x hx ↦ ?_, fun i hi e ↦ ?_⟩
    · have : x ∈ omegaIter 0 := h 0 (Nat.zero_le _) ▸ hx
      exact this
    · have hi' : i < n := hi
      have hY : column (𝔐 := full) Y (i + 1 : ℕ) = omegaJumps (column (𝔐 := full) Y i) := by
        rw [h i hi'.le]; exact h (i + 1) hi'
      exact hY.symm ▸ isOmegaJump_column (column (𝔐 := full) Y i) e

/-- For each `n`, the model contains a set whose columns `0, …, n` are
`omegaIter 0, …, omegaIter n`. -/
private lemma exists_isOmegaSeq (n : ℕ) : ∃ Y ∈ omegaJumpSets, IsOmegaSeq (𝔐 := full) Y n := by
  simp only [isOmegaSeq_iff]
  induction n with
  | zero =>
    refine ⟨∅, RCA₀.empty_mem (𝔐 := omega omegaJumpSets), fun i hi ↦ ?_⟩
    obtain rfl := Nat.le_zero.1 hi
    ext x; simp [omegaIter, column]
  | succ n ih =>
    obtain ⟨Y, hY, h⟩ := ih
    have hY' : Y ∈ (omega omegaJumpSets).sets := hY
    have hZ : omegaIter (n + 1) ∈ (omega omegaJumpSets).sets := omegaIter_mem _
    have hmem : {p : ℕ | (π₁ p < n + 1 ∧ p ∈ Y) ∨ (π₁ p = n + 1 ∧ π₂ p ∈ omegaIter (n + 1))} ∈
        (omega omegaJumpSets).sets := by
      generalize omegaIter (n + 1) = Z at hZ
      exact RCA₀.setOf_mem (𝔐 := omega omegaJumpSets)
    refine ⟨_, hmem, fun i hi ↦ Set.ext fun (x : ℕ) ↦ ?_⟩
    rw [mem_column]
    rcases Nat.le_succ_iff.1 hi with hi | rfl
    · rw [← h i hi]
      have hne : i ≠ n + 1 := by omega
      exact ⟨fun hp ↦ hp.elim And.right fun hp ↦ absurd (by simpa using hp.1) hne,
        fun hp ↦ .inl ⟨by simpa using Nat.lt_succ_of_le hi, hp⟩⟩
    · simp

/-- A set `J` whose columns are the iterated `ω`-jumps is not in `omegaJumpSets`.

Proof: otherwise `J` is computable in `omegaIter n` for some `n`. The Turing jump of `omegaIter n`
is computable in the column `omegaIter (n + 1)` of `J`, hence in `omegaIter n`. This is a
contradiction, since no set computes its own Turing jump. -/
theorem notMem_omegaJumpSets_of_column {J : Set ℕ}
    (hJ : ∀ n, column (𝔐 := full) J (n : ℕ) = omegaIter n) : J ∉ omegaJumpSets := by
  intro h
  obtain ⟨n, hn⟩ := mem_omegaJumpSets.1 h
  have hu (X : Set ℕ) : X ∈ full.sets := Set.mem_univ X
  have h1 : TuringLE (𝔐 := full) (omegaIter (n + 1)) J :=
    hJ (n + 1) ▸ column_turingLE (𝔐 := full) J (n + 1 : ℕ)
  exact RCA₀.not_jump_turingLE (hu _) (RCA₀.turingLE_trans (hu _) (RCA₀.turingLE_trans (hu _)
    (jump_turingLE_omegaJumps (TuringLE.refl _)) h1) hn)

/-- **`omegaJumpSets` does not satisfy arithmetical choice.**

Proof: for every `n` the model contains a set whose columns `0, …, n` are the iterated `ω`-jumps
`omegaIter 0, …, omegaIter n`, and this property of the set is arithmetical. Choice would collect
such sets, one for each `n`, in one set `Y` of the model. From `Y` one computes the sequence of all
iterated `ω`-jumps, which is not in the model. -/
theorem not_sigma1AC_omegaJumpSets : ¬Sigma1AC (omega omegaJumpSets) 0 := by
  intro h
  obtain ⟨Y, hY, hYc⟩ := h (fun Y n ↦ IsOmegaSeq Y n)
    (Model.DefinableFamily.analHier_of_arith udefinable_isOmegaSeq) exists_isOmegaSeq
  have key (n : ℕ) : IsOmegaSeq (𝔐 := full) (column (𝔐 := full) Y n) n := hYc n
  have hJ : {p | ⟪π₁ p, p⟫ ∈ Y} ∈ (omega omegaJumpSets).sets :=
    RCA₀.setOf_mem (𝔐 := omega omegaJumpSets)
  refine notMem_omegaJumpSets_of_column (fun n ↦ ?_) hJ
  rw [← isOmegaSeq_iff.1 (key n) n le_rfl]
  ext x
  change ⟪π₁ ⟪n, x⟫, ⟪n, x⟫⟫ ∈ Y ↔ ⟪n, ⟪n, x⟫⟫ ∈ Y
  simp

/-- For every `k`, `omegaJumpSets` is not a model of `Σ¹ₖ-AC₀`, because `Σ¹ₖ` choice includes
arithmetical choice. -/
theorem not_sigma1AC₀_omegaJumpSets (k : ℕ) : ¬Sigma1AC₀ k (omega omegaJumpSets) := fun h ↦
  not_sigma1AC_omegaJumpSets (h.sigma1_ac.mono (Nat.zero_le k))

/-- `omegaJumpSets` is not a model of `ATR₀`, because `ATR₀` proves `Σ¹₁` choice. -/
theorem not_atr₀_omegaJumpSets : ¬ATR₀ (omega omegaJumpSets) := fun _ ↦
  not_sigma1AC₀_omegaJumpSets 1 ATR₀.toSigma1AC₀

end Model

/-- **`ACA₀⁺` does not prove `ATR₀`**: the model
[`Model.omegaJumpSets`](##ReverseMath.Model.omegaJumpSets) of `ACA₀⁺` fails `ATR₀`. Conversely,
`ATR₀` proves `ACA₀⁺`, so it is strictly stronger. -/
theorem not_aca₀Plus_entails_atr₀ : ¬(ACA₀Plus ⊨ₛ ATR₀) :=
  not_entails_of_model (Model.omega Model.omegaJumpSets) inferInstance Model.not_atr₀_omegaJumpSets

/-- **`ACA₀⁺` does not prove `Σ¹ₖ-AC₀`**, for every `k`: the model
[`Model.omegaJumpSets`](##ReverseMath.Model.omegaJumpSets) of `ACA₀⁺` fails `Σ¹ₖ` choice. -/
theorem not_aca₀Plus_entails_sigma1AC₀ (k : ℕ) : ¬(ACA₀Plus ⊨ₛ Sigma1AC₀ k) :=
  not_entails_of_model (Model.omega Model.omegaJumpSets) inferInstance
    (Model.not_sigma1AC₀_omegaJumpSets k)

end ReverseMath
