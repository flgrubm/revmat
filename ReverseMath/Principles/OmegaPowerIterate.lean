module

public import ReverseMath.Model.Column
public import ReverseMath.Principles.OmegaPowerReversal

/-!
# The iterated ordinal powers `ω_n^X`

For a linear ordering `X`, the ordering `ω^X` consists of the finite non-increasing sequences in
`X`, ordered lexicographically ([`Principles.OmegaPower`](##ReverseMath.Principles.OmegaPower)).
This file iterates the operation: `ω_0^X = X`, and `ω_{n+1}^X = ω^Y` for `Y = ω_n^X`. So `ω_2^X` is
`ω^(ω^X)`. For example, let `X` have one element `x`. Then `ω_1^X` consists of the sequences
`⟨x, …, x⟩`, which are ordered by their lengths, so it has the order type `ω`. Hence `ω_2^X` has the
order type `ω^ω`, and `ω_3^X` has the order type `ω^(ω^ω)`.

The number `n` is any number of the model, standard or not. The file also defines the statement that
`ω_n^X` is a well-ordering for every well-ordering `X` and every `n`. Over
[`RCA₀`](##ReverseMath.RCA₀), this statement is equivalent to Ramsey's theorem for all exponents
([`Principles.OmegaPowerJump`](##ReverseMath.Principles.OmegaPowerJump)).

A recursion on `n` in Lean would define `ω_n^X` only for standard `n`. Instead, one set `W` of the
model contains all of the orderings as its columns: column `0` is `X`, and column `i + 1` is `ω^Y`
for the column `Y` with number `i`.

## Main definitions

* `Model.IsOmegaPowSeq n X W`: the columns `0, …, n` of `W` are `ω_0^X, …, ω_n^X`.
* `IterOmegaPowWO`: the statement that `ω_n^X` is a well-ordering for every well-ordering `X` and
  every number `n` of the model.

## Main results

* `RCA₀.exists_isOmegaPowSeq`: `RCA₀` proves that the iterated powers of every `X` exist.
* `Model.IsOmegaPowSeq.lo`: if `X` is a linear ordering, then so is `ω_i^X`.
* `Model.IsOmegaPowSeq.mono`: if `X ⊆ X'`, then `ω_i^X ⊆ ω_i^X'`.
* `RCA₀.omegaPowWO_of_iterOmegaPowWO`: the case `n = 1` is the statement that `ω^X` is a
  well-ordering for every well-ordering `X`.
* `ACA₀.wo_iterOmegaPow`: in `ACA₀`, `ω_n^X` is a well-ordering for every well-ordering `X` and
  every standard `n`.

## Implementation notes

**The existence of the iterated powers.** Primitive recursion in `RCA₀` defines functions, that is,
sequences of numbers, but not sequences of sets. So the proof does not construct the orderings
`ω_i^X` one after the other. It fixes a bound `m` and computes, by recursion on `i`, the finite set
of the elements of `ω_i^X` below `m`, which is coded by a number. This is possible because the
entries of a finite sequence are smaller than its code: whether `p ∈ ω^Y` depends only on the
elements of `Y` below `p` (`Model.mem_omegaPow_congr`). For the same reason, the result for a number
`p` does not depend on the bound `m > p`.

## References

* [MarconeMontalban2011]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X X' W W' : Set 𝔐.N} {n i σ τ p : 𝔐.N}

/-- The columns `0, …, n` of `W` are the orderings `ω_0^X, …, ω_n^X`: column `0` is `X`, and column
`i + 1` is `ω^Y` for the column `Y` with number `i`, for `i < n`. -/
def IsOmegaPowSeq (n : 𝔐.N) (X W : Set 𝔐.N) : Prop :=
  column W 0 = X ∧ ∀ i < n, column W (i + 1) = omegaPow (column W i)

/-- A pair of two numbers below the maximum of `σ` and `τ` is below the pair `⟪σ, τ⟫`. -/
private lemma pair_lt_pair_of_lt_max {a b : 𝔐.N} (ha : a < max σ τ) (hb : b < max σ τ) :
    ⟪a, b⟫ < ⟪σ, τ⟫ := by
  obtain ⟨c, hac, hbc, hc⟩ : ∃ c, a ≤ c ∧ b ≤ c ∧ c + 1 ≤ max σ τ :=
    ⟨max a b, le_max_left _ _, le_max_right _ _, succ_le_iff_lt.2 (max_lt ha hb)⟩
  calc ⟪a, b⟫ ≤ ⟪c, c⟫ := pair_le_pair hac hbc
    _ = c * c + c + c := by simp [pair]
    _ < (c + 1) * (c + 1) := by
      rw [add_mul, mul_add, mul_one, one_mul, ← add_assoc]
      exact lt_add_one _
    _ ≤ max σ τ * max σ τ := mul_le_mul' hc hc
    _ ≤ ⟪σ, τ⟫ := by
      unfold pair
      split_ifs with h
      · rw [max_eq_right h.le]
        exact le_self_add
      · rw [max_eq_left (not_lt.1 h), add_assoc]
        exact le_self_add

/-- `ω^X` is monotone in `X`, and only the elements of `X` below `p` matter for `p ∈ ω^X`: if all of
them are in `X'`, then `p ∈ ω^X'`. The reason is that the entries of a sequence are smaller than its
code. -/
lemma omegaPow_mono (h : ∀ q < p, q ∈ X → q ∈ X') (hp : p ∈ omegaPow X) : p ∈ omegaPow X' := by
  obtain ⟨σ, τ, rfl⟩ : ∃ σ τ, p = ⟪σ, τ⟫ := ⟨_, _, (pair_unpair p).symm⟩
  have hlt {ρ i : 𝔐.N} (hρ : Seq ρ) (hi : i < lh ρ) : znth ρ i < ρ :=
    (le_pair_right i _).trans_lt (lt_of_mem (hρ.znth hi))
  have hcantor {ρ : 𝔐.N} (hle : ρ ≤ max σ τ) (hρ : IsCantorSeq X ρ) : IsCantorSeq X' ρ := by
    have hlt' {i : 𝔐.N} (hi : i < lh ρ) : znth ρ i < max σ τ := (hlt hρ.seq hi).trans_le hle
    exact ⟨hρ.seq,
      fun i hi ↦ h _ (pair_lt_pair_of_lt_max (hlt' hi) (hlt' hi)) (hρ.mem_field i hi),
      fun i hi j hj ↦
        h _ (pair_lt_pair_of_lt_max (hlt' hi) (hlt' (hj.trans hi))) (hρ.antitone i hi j hj)⟩
  obtain ⟨hσ, hτ, hστ⟩ := pair_mem_ordOf.1 hp
  refine pair_mem_ordOf.2 ⟨hcantor (le_max_left _ _) hσ, hcantor (le_max_right _ _) hτ, ?_⟩
  refine hστ.imp_right (Or.imp_right fun ⟨i, hi, hi', hag, hlt'⟩ ↦ ⟨i, hi, hi', hag, ?_⟩)
  exact ⟨h _ (pair_lt_pair_of_lt_max ((hlt hσ.seq hi).trans_le (le_max_left _ _))
    ((hlt hτ.seq hi').trans_le (le_max_right _ _))) hlt'.1, hlt'.2⟩

/-- Whether `p ∈ ω^X` depends only on the elements of `X` below `p`. -/
lemma mem_omegaPow_congr (h : ∀ q < p, q ∈ X ↔ q ∈ X') : p ∈ omegaPow X ↔ p ∈ omegaPow X' :=
  ⟨omegaPow_mono fun q hq ↦ (h q hq).1, omegaPow_mono fun q hq ↦ (h q hq).2⟩

end Model

open Model

/-- The statement that `ω_n^X` is a well-ordering for every well-ordering `X` and every number `n`
of the model. -/
def IterOmegaPowWO (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ X ∈ 𝔐.sets, WO X → ∀ n, ∀ W ∈ 𝔐.sets, IsOmegaPowSeq n X W → WO (column W n)

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {X X' W W' : Set 𝔐.N} {n i : 𝔐.N}

/-- **The iterated powers exist** in `RCA₀`: for every `X`, some set `W` of the model has the
columns `ω_i^X`, for all numbers `i` of the model.

Proof: for a number `m`, let `S ⟪m, i⟫` be the characteristic sequence of `ω_i^X` of length `m`,
that is, the sequence of `m` bits that tell which `p < m` are in `ω_i^X`. It is computed by
recursion on `i`, since `S ⟪m, i⟫` determines `S ⟪m, i + 1⟫` (`mem_omegaPow_congr`). The bit for `p`
is the same for all `m > p`. So `W` can decide `p ∈ ω_i^X` with `m = p + 1`. -/
theorem exists_isOmegaPowSeq (hX : X ∈ 𝔐.sets) :
    ∃ W ∈ 𝔐.sets, ∀ n, IsOmegaPowSeq n X W := by
  classical
  -- if `s` is the characteristic sequence of `Y` of length `m`, then `c s` is the one of `ω^Y`
  obtain ⟨c, hc, hcs⟩ := exists_seq_fun (𝔐 := 𝔐) (l := fun s ↦ lh s)
    (g := fun s p ↦ if p ∈ omegaPow {q | znth s q = 1} then 1 else 0) (by rm_definability)
    (by
      unfold omegaPow ordOf SeqLT OrdLT
      simp only [isCantorSeq_iff, mem_field, Set.mem_ofPred_eq]
      exact DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (.const 1) (.const 0))
  obtain ⟨a, ha, has⟩ := exists_seq_fun (𝔐 := 𝔐) (l := fun m ↦ m)
    (g := fun _ p ↦ if p ∈ X then 1 else 0) (by rm_definability)
    (DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (.const 1) (.const 0))
  have := DefinableFn.of_mem_funs hc
  have := DefinableFn.of_mem_funs ha
  obtain ⟨S, hS, hS0, hSs⟩ := exists_rec₂ a (g := fun _ _ s ↦ c s)
  have := DefinableFn.of_mem_funs hS
  have hlh (m i : 𝔐.N) : lh (S ⟪m, i⟫) = m := by
    refine RCA₀.induction (P := fun i ↦ lh (S ⟪m, i⟫) = m) ?_ (fun i ih ↦ ?_) i
    · rw [hS0, (has m).2.1]
    · rw [hSs, (hcs _).2.1, ih]
  have hzero {m p : 𝔐.N} (hp : p < m) : znth (S ⟪m, 0⟫) p = 1 ↔ p ∈ X := by
    rw [hS0, (has m).2.2 p hp]
    split_ifs with h <;> simp [h]
  have hsucc {m i p : 𝔐.N} (hp : p < m) :
      znth (S ⟪m, i + 1⟫) p = 1 ↔ p ∈ omegaPow {q | znth (S ⟪m, i⟫) q = 1} := by
    rw [hSs, (hcs _).2.2 p (by rwa [hlh])]
    split_ifs with h <;> simp [h]
  -- the entries do not depend on the length of the characteristic sequence
  have hindep (m m' i : 𝔐.N) : ∀ p < m, p < m' →
      (znth (S ⟪m, i⟫) p = 1 ↔ znth (S ⟪m', i⟫) p = 1) := by
    refine RCA₀.induction (P := fun i ↦ ∀ p < m, p < m' →
      (znth (S ⟪m, i⟫) p = 1 ↔ znth (S ⟪m', i⟫) p = 1)) (fun p hp hp' ↦ ?_)
      (fun i ih p hp hp' ↦ ?_) i
    · rw [hzero hp, hzero hp']
    · rw [hsucc hp, hsucc hp']
      exact mem_omegaPow_congr fun q hq ↦ ih q (hq.trans hp) (hq.trans hp')
  refine ⟨{q | znth (S ⟪π₂ q + 1, π₁ q⟫) (π₂ q) = 1}, setOf_mem, fun n ↦ ⟨?_, fun i _ ↦ ?_⟩⟩
  · ext p
    simpa using hzero (lt_add_one p)
  · ext p
    have h : p ∈ omegaPow {q | znth (S ⟪p + 1, i⟫) q = 1} ↔
        p ∈ omegaPow (column {q | znth (S ⟪π₂ q + 1, π₁ q⟫) (π₂ q) = 1} i) :=
      mem_omegaPow_congr fun q hq ↦ by
        simpa using hindep _ _ i q (hq.trans (lt_add_one p)) (lt_add_one q)
    rw [← h, ← hsucc (lt_add_one p)]
    simp

/-- If `X` is a linear ordering, then so is `ω_i^X`, by induction on `i`. -/
theorem _root_.ReverseMath.Model.IsOmegaPowSeq.lo (hW : W ∈ 𝔐.sets) (h : IsOmegaPowSeq n X W)
    (hX : LO X) (hi : i ≤ n) : LO (column W i) := by
  have hd : 𝔐.DefinablePred (𝚷⁰ 1) fun i ↦
      (∀ a b : 𝔐.N, ⟪i, ⟪a, b⟫⟫ ∈ W → ⟪i, ⟪a, a⟫⟫ ∈ W ∧ ⟪i, ⟪b, b⟫⟫ ∈ W ∧
        (⟪i, ⟪b, a⟫⟫ ∈ W → a = b) ∧ ∀ c, ⟪i, ⟪b, c⟫⟫ ∈ W → ⟪i, ⟪a, c⟫⟫ ∈ W) ∧
      ∀ a b : 𝔐.N, ⟪i, ⟪a, a⟫⟫ ∈ W → ⟪i, ⟪b, b⟫⟫ ∈ W → ⟪i, ⟪a, b⟫⟫ ∈ W ∨ ⟪i, ⟪b, a⟫⟫ ∈ W := by
    rm_definability
  have hlo : 𝔐.DefinablePred (𝚷⁰ 1) fun i ↦ LO (column W i) := hd.of_iff fun v ↦
    ⟨fun h ↦
      { left_mem_field := fun h' ↦ (h.1 _ _ h').1
        right_mem_field := fun h' ↦ (h.1 _ _ h').2.1
        antisymm := fun h' ↦ (h.1 _ _ h').2.2.1
        trans := fun h' ↦ (h.1 _ _ h').2.2.2 _
        total := h.2 _ _ },
    fun h ↦ ⟨fun _ _ h' ↦ ⟨h.left_mem_field h', h.right_mem_field h', h.antisymm h',
      fun _ ↦ h.trans h'⟩, fun _ _ ↦ h.total⟩⟩
  refine RCA₀.pi01_induction (P := fun i ↦ i ≤ n → LO (column W i)) (fun _ ↦ h.1 ▸ hX)
    (fun i ih hi ↦ ?_) i (by rm_definability) hi
  have hin := succ_le_iff_lt.1 hi
  rw [h.2 i hin]
  exact (ih hin.le).omegaPow

/-- The iterated powers are monotone: if `X ⊆ X'`, then `ω_i^X ⊆ ω_i^X'`. -/
theorem _root_.ReverseMath.Model.IsOmegaPowSeq.mono (hW : W ∈ 𝔐.sets) (hW' : W' ∈ 𝔐.sets)
    (h : IsOmegaPowSeq n X W) (h' : IsOmegaPowSeq n X' W') (hX : X ⊆ X') (hi : i ≤ n) :
    column W i ⊆ column W' i := by
  refine RCA₀.pi01_induction (P := fun i ↦ i ≤ n → ∀ p, ⟪i, p⟫ ∈ W → ⟪i, p⟫ ∈ W')
    (fun _ p hp ↦ ?_) (fun i ih hi p hp ↦ ?_) i (by rm_definability) hi
  · have hp : p ∈ column W 0 := hp
    rw [h.1] at hp
    have hp' : p ∈ column W' 0 := by rw [h'.1]; exact hX hp
    exact hp'
  · have hin := succ_le_iff_lt.1 hi
    have hp : p ∈ column W (i + 1) := hp
    rw [h.2 i hin] at hp
    have hp' : p ∈ column W' (i + 1) := by
      rw [h'.2 i hin]
      exact omegaPow_mono (fun q _ ↦ ih hin.le q) hp
    exact hp'

/-- For `n = 1`: if all iterated powers of well-orderings are well-orderings, then so is `ω^X` for
every well-ordering `X`. -/
theorem omegaPowWO_of_iterOmegaPowWO (h : IterOmegaPowWO 𝔐) : OmegaPowWO 𝔐 := by
  intro X hX hwo
  obtain ⟨W, hW, hseq⟩ := exists_isOmegaPowSeq hX
  have hwo' := h X hX hwo (0 + 1) W hW (hseq _)
  rwa [(hseq (0 + 1)).2 0 (lt_add_one 0), (hseq 0).1] at hwo'

end RCA₀

/-- In `ACA₀`, `ω_n^X` is a well-ordering for every well-ordering `X` and every *standard* number
`n`, by `n` applications of [`ACA₀.wo_omegaPow`](##ReverseMath.ACA₀.wo_omegaPow). -/
theorem ACA₀.wo_iterOmegaPow {𝔐 : Model.{u}} [ACA₀ 𝔐] {X W : Set 𝔐.N} (n : ℕ) (hwo : WO X)
    (hW : W ∈ 𝔐.sets) (h : IsOmegaPowSeq (n : 𝔐.N) X W) : WO (column W (n : 𝔐.N)) := by
  induction n with
  | zero => simpa [h.1] using hwo
  | succ n ih =>
    have hn : (n : 𝔐.N) < ((n + 1 : ℕ) : 𝔐.N) := by simp
    have hprev := ih ⟨h.1, fun i hi ↦ h.2 i (hi.trans hn)⟩
    rw [Nat.cast_add, Nat.cast_one, h.2 _ hn]
    have hcol : column W (n : 𝔐.N) ∈ 𝔐.sets := RCA₀.setOf_mem
    exact ACA₀.wo_omegaPow hcol hprev

end ReverseMath
