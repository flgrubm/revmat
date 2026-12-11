module

public import ReverseMath.Principles.TrueStages
public import ReverseMath.Principles.KleeneBrouwer
public import ReverseMath.Principles.Arrays

/-!
# `ω_n^X` is a well-ordering for all `X` and `n` iff Ramsey's theorem holds for all exponents

Let `ω_0^X = X` and `ω_{n+1}^X = ω^(ω_n^X)`
([`Principles.OmegaPowerIterate`](##ReverseMath.Principles.OmegaPowerIterate)). Over
[`RCA₀`](##ReverseMath.RCA₀), the following are equivalent:

1. For every well-ordering `X` and every number `n` of the model, standard or not, `ω_n^X` is a
   well-ordering ([`IterOmegaPowWO`](##ReverseMath.IterOmegaPowWO)).
2. [`ACA₀′`](##ReverseMath.ACA₀Prime): the first `n` Turing jumps of every set exist, for every
   number `n` of the model.
3. Ramsey's theorem for all exponents of the model ([`RTAll`](##ReverseMath.RTAll)).
4. For every well-ordering `X` and every `n`, all arrays `[ℕ]ⁿ⁺¹ → ℕⁿ × X` are good
   ([`GoodArrays`](##ReverseMath.GoodArrays)).

The equivalence of 1 and 2 is a theorem of Marcone and Montalbán ([MarconeMontalban2011], Theorem
5.22), and that 4 implies 1 is due to Freund ([Freund2024], Theorem 6). This file proves that 1
implies 2. The other steps are in
[`Principles.RamseyJump`](##ReverseMath.Principles.RamseyJump) (2 ↔ 3) and
[`Principles.Arrays`](##ReverseMath.Principles.Arrays) (3 → 4 → 1).

For a fixed standard `n`, `ACA` is enough for statement 1: it is equivalent to the statement that
`ω^X` is a well-ordering for every well-ordering `X`
([`RCA₀.omegaPowWO_iff_aca`](##ReverseMath.RCA₀.omegaPowWO_iff_aca)), and this is applied `n` times
([`ACA₀.wo_iterOmegaPow`](##ReverseMath.ACA₀.wo_iterOmegaPow)).
The additional strength of 1 comes from the quantifier over all numbers `n` of the model.

## Main results

* `RCA₀.aca₀Prime_of_iterOmegaPowWO`: 1 implies 2.
* `RCA₀.iterOmegaPowWO_iff_rtAll`: 1 is equivalent to 3.
* `RCA₀.goodArrays_iff_rtAll`: 4 is equivalent to 3.

## Implementation notes

**The proof that 1 implies 2.** By the case `n = 1`, statement 1 implies `ACA`, so the proof works
in `ACA₀`. Let `Z` be a set and `n` a number. The proof constructs a linear ordering `X` such that
`ω_n^X` has a descending sequence. By statement 1, `X` is not a well-ordering, and a descending
sequence in `X` gives the first `n` jumps of `Z`.

1. **Levels.** The `n` jumps of `Z` are approximated all at once. Level `0` gives the initial
   segments of `Z`, and level `i + 1` approximates the jump of the set that level `i` approximates
   ([`Principles.TrueStages`](##ReverseMath.Principles.TrueStages)). At every stage `m`, each level
   `i` has a finite string `c ⟪i, m⟫`. It lists the stages that look true at `m`, and its bits are
   guesses about the first few numbers. All levels together are one function `c` (`exists_levels`),
   which is defined by recursion on the code `⟪i, m⟫`.
2. **The tree and its ordering.** The strings `c ⟪n, m⟫` of level `n`, for all stages `m`, form a
   tree `T`, together with the empty string. Let `X` be its Kleene–Brouwer ordering
   ([`Principles.KleeneBrouwer`](##ReverseMath.Principles.KleeneBrouwer)), in which a string is
   smaller than its proper initial segments. If an earlier stage `t` looks true at `m` in level `n`,
   then `c ⟪n, t⟫` is a proper initial segment of `c ⟪n, m⟫`. So `c ⟪n, m⟫ <_X c ⟪n, t⟫`.
3. **Descent.** The theorem about one level
   ([`IsNextLevel.ordLT_of_isPowSeq`](##ReverseMath.IsNextLevel.ordLT_of_isPowSeq)), applied `k`
   times, gives a map `h` of the stages to `ω_k^X` such that `h m < h t` whenever an earlier stage
   `t` looks true at `m` in level `n - k`. In level `0`, all stages `t ≤ m` look true at `m`. So for
   `k = n`, the map is a descending sequence in `ω_n^X` (`IsLevels.not_wf`).
4. **The path.** By statement 1, `X` is not a well-ordering. So `T` has an infinite path. Its
   nonempty initial segments are the strings `c ⟪n, P 0⟫, c ⟪n, P 1⟫, …` for stages `P 0, P 1, …`.
   Each of these stages looks true at all later ones in level `n`, and hence in all levels `i ≤ n`.
5. **The jumps.** Let `S i` be the set given by the bits of the strings `c ⟪i, P a⟫`, for all `a`.
   Then `S 0 = Z`, and `S (i + 1)` is the jump of `S i` (`IsTrueSeq.limitSet_succ`).

[MarconeMontalban2011] takes the same route, with other approximations of the jumps.

## References

* [Freund2024]
* [MarconeMontalban2011]
-/

public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open Model

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {U Z : Set 𝔐.N} {B : 𝔐.N → 𝔐.N} {σ τ p q i m t : 𝔐.N}

/-! ### The numbers enumerated by a string -/

/-- `B ⟪σ, q⟫` is the sequence of the bits of the entries number `1, …, q` of the string `σ`. These
are the guesses about the numbers `0, …, q - 1`. -/
private def IsBits (B : 𝔐.N → 𝔐.N) : Prop :=
  ∀ σ q, Seq (B ⟪σ, q⟫) ∧ lh (B ⟪σ, q⟫) = q ∧ ∀ i < q, znth (B ⟪σ, q⟫) i = π₂ (znth σ (i + 1))

/-- The function `B` exists in the model. -/
private lemma exists_isBits : ∃ B ∈ 𝔐.funs, IsBits B := by
  obtain ⟨B, hB, h⟩ := RCA₀.exists_seq_fun (𝔐 := 𝔐) (l := fun p ↦ π₂ p)
    (g := fun p i ↦ π₂ (znth (π₁ p) (i + 1)))
  exact ⟨B, hB, fun σ q ↦ by simpa using h ⟪σ, q⟫⟩

/-- The pairs `⟪p, a⟫` of a number `p` and a binary sequence `a` such that `a` is enough to put `p`
into the jump: `p ∈ X′` for all sets `X` with the initial segment `a`. -/
private def jumpAxioms (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Set 𝔐.N :=
  {r | IsBinarySeq (π₂ r) ∧
    PrenexSatisfied 𝚺 1 (π₂ (π₁ r) ∷ π₂ r ∷ π₂ (π₁ (π₁ r))) (π₁ (π₁ (π₁ r)))}

private lemma jumpAxioms_mem : jumpAxioms 𝔐 ∈ 𝔐.sets := by
  have := prenexSatisfied_definable (𝔐 := 𝔐)
  have := adjoin_definableFn (𝔐 := 𝔐)
  unfold jumpAxioms IsBinarySeq
  exact ACA₀.setOf_mem

/-- A number is in the jump of `X` iff some initial segment of `X` puts it there. -/
private lemma mem_jump_iff {X : Set 𝔐.N} :
    p ∈ jump X ↔ ∃ a, IsInitialSegment a X ∧ ⟪p, a⟫ ∈ jumpAxioms 𝔐 := by
  simp only [jump, Sigma01Satisfied, jumpAxioms, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair]
  exact exists_congr fun a ↦ ⟨fun ⟨h, h'⟩ ↦ ⟨h, h.1, h'⟩, fun ⟨h, _, h'⟩ ↦ ⟨h, h'⟩⟩

/-- The number `p` is enumerated by the string `σ`: an initial segment of the bits of `σ` is enough
to put `p` into the jump. This is the enumeration relation `E` for the levels. -/
private def Enum (B : 𝔐.N → 𝔐.N) (σ p : 𝔐.N) : Prop := ∃ q < lh σ, ⟪p, B ⟪σ, q⟫⟫ ∈ jumpAxioms 𝔐

private lemma enum_delta (hB : B ∈ 𝔐.funs) :
    𝔐.DeltaDefinable (k := 2) 1 fun v ↦ Enum B (v 0) (v 1) := by
  have := Model.DefinableFn.of_mem_funs hB
  have := jumpAxioms_mem (𝔐 := 𝔐)
  unfold Enum
  exact ⟨by rm_definability, by rm_definability⟩

private lemma enum_arith (hB : B ∈ 𝔐.funs) : 𝔐.DefinableRel .arith (Enum B) :=
  (enum_delta hB).1.arith_of_arithHier

/-- A string enumerates all numbers that its initial segments enumerate. -/
private lemma Enum.mono (hB : IsBits B) {C : 𝔐.N → 𝔐.N} (hC : IsLevel C) (t m p : 𝔐.N)
    (ht : IsStage C t m) (h : Enum B (C t) p) : Enum B (C m) p := by
  obtain ⟨q, hq, hp⟩ := h
  obtain ⟨hl, hag⟩ := hC.le_lh ht
  obtain ⟨h₁, h₂, h₃⟩ := hB (C t) q
  obtain ⟨h₁', h₂', h₃'⟩ := hB (C m) q
  have heq : B ⟪C t, q⟫ = B ⟪C m, q⟫ := h₁.ext_znth h₁' (h₂.trans h₂'.symm) fun i hi ↦ by
    rw [h₂] at hi
    rw [h₃ i hi, h₃' i hi, hag _ ((succ_le_iff_lt.2 hi).trans_lt hq)]
  exact ⟨q, hq.trans_le hl, heq ▸ hp⟩

/-! ### The levels -/

/-- The step from a level `C` to the next level `C'`, as a function `w` of the model. Let `t` be the
stage before `m` in `C m`. For `σ = C m`, `σ₀ = C t` and `ρ = C' t`, the value of `w` is the string
`C' m` of `IsNextLevel`. -/
private lemma exists_step (hB : B ∈ 𝔐.funs) : ∃ w ∈ 𝔐.funs, ∀ m σ σ₀ ρ,
    0 < lh (w ⟪m, ⟪⟪σ, σ₀⟫, ρ⟫⟫) ∧ (0 < lh ρ → ∃ j < lh ρ, ((∀ i < j, Enum B σ i → Enum B σ₀ i) ∧
      (j + 1 = lh ρ ∨ Enum B σ j ∧ ¬Enum B σ₀ j)) ∧ Seq (w ⟪m, ⟪⟪σ, σ₀⟫, ρ⟫⟫) ∧
      lh (w ⟪m, ⟪⟪σ, σ₀⟫, ρ⟫⟫) = j + 1 + 1 ∧
      (∀ k < j + 1, znth (w ⟪m, ⟪⟪σ, σ₀⟫, ρ⟫⟫) k = znth ρ k) ∧
      π₁ (znth (w ⟪m, ⟪⟪σ, σ₀⟫, ρ⟫⟫) (j + 1)) = m ∧
      (π₂ (znth (w ⟪m, ⟪⟪σ, σ₀⟫, ρ⟫⟫) (j + 1)) = 1 ∧ Enum B σ j ∨
        π₂ (znth (w ⟪m, ⟪⟪σ, σ₀⟫, ρ⟫⟫) (j + 1)) = 0 ∧ ¬Enum B σ j)) := by
  classical
  have hσ := (enum_delta hB).1
  have hπ := (enum_delta hB).2
  -- the place `κ a` where `ρ` is cut, for `a = ⟪⟪σ, σ₀⟫, ρ⟫`
  let P (a j : 𝔐.N) : Prop :=
    lh (π₂ a) ≤ j + 1 ∨ Enum B (π₁ (π₁ a)) j ∧ ¬Enum B (π₂ (π₁ a)) j
  have hex (a : 𝔐.N) : ∃ j, P a j ∧ ∀ i < j, ¬P a i :=
    ACA₀.least_number (a := lh (π₂ a)) (.inl (lt_add_one _).le)
      (by have := enum_arith hB; rm_definability)
  choose κ hκ hmin using hex
  have hκd : Model.DefinableFn (k := 1) fun v ↦ κ (v 0) := RCA₀.definableFn_of_least hκ hmin
  obtain ⟨e, he, hes⟩ : ∃ e ∈ 𝔐.funs, ∀ p, e p = if Enum B (π₁ p) (π₂ p) then 1 else 0 :=
    ⟨fun p ↦ if Enum B (π₁ p) (π₂ p) then 1 else 0, RCA₀.fun_mem
      (DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (.const 1) (.const 0)),
      fun _ ↦ rfl⟩
  have := Model.DefinableFn.of_mem_funs he
  obtain ⟨w, hw, hws⟩ := RCA₀.exists_seq_fun (𝔐 := 𝔐) (l := fun p ↦ κ (π₂ p) + 1 + 1)
    (g := fun p k ↦ if k < κ (π₂ p) + 1 then znth (π₂ (π₂ p)) k
      else ⟪π₁ p, e ⟪π₁ (π₁ (π₂ p)), κ (π₂ p)⟫⟫) (by rm_definability)
    (DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (by rm_definability)
      (by rm_definability))
  refine ⟨w, hw, fun m σ σ₀ ρ ↦ ⟨by rw [(hws _).2.1]; simp, fun hρ ↦ ?_⟩⟩
  obtain ⟨hs, hl, hv⟩ := hws ⟪m, ⟪⟪σ, σ₀⟫, ρ⟫⟫
  have h₁ := hκ ⟪⟪σ, σ₀⟫, ρ⟫
  have h₂ := hmin ⟪⟪σ, σ₀⟫, ρ⟫
  simp only [P, pi₁_pair, pi₂_pair] at h₁ h₂ hl hv
  set j := κ ⟪⟪σ, σ₀⟫, ρ⟫
  have hj : j < lh ρ := by
    by_contra hj
    obtain ⟨l, hl⟩ := eq_succ_of_pos hρ
    exact h₂ l ((lt_add_one l).trans_le (hl ▸ not_lt.1 hj)) (.inl hl.le)
  have hlast : znth (w ⟪m, ⟪⟪σ, σ₀⟫, ρ⟫⟫) (j + 1) = ⟪m, if Enum B σ j then 1 else 0⟫ := by
    rw [hv _ (lt_add_one _)]
    simp [hes]
  refine ⟨j, hj, ⟨fun i hi h ↦ ?_, h₁.imp_left fun h ↦ ?_⟩, hs, hl, fun k hk ↦ ?_, ?_, ?_⟩
  · by_contra h'
    exact h₂ i hi (.inr ⟨h, h'⟩)
  · exact le_antisymm (succ_le_iff_lt.2 hj) h
  · rw [hv k (hk.trans (lt_add_one _)), ite_eq_left hk]
  · rw [hlast, pi₁_pair]
  · rw [hlast, pi₂_pair]
    by_cases h : Enum B σ j <;> simp [h]

/-- `C` is the level `0` for the set `Z`: at stage `m`, all stages `t ≤ m` look true, and the bit of
the stage `j + 1` tells whether `j ∈ Z`. For example, if `0 ∉ Z` and `1 ∈ Z`, then `C 2` consists of
the stages `0, 1, 2`, with the bit `0` for the stage `1` and the bit `1` for the stage `2`. -/
private def IsZeroLevel (Z : Set 𝔐.N) (C : 𝔐.N → 𝔐.N) : Prop :=
  ∀ m, Seq (C m) ∧ lh (C m) = m + 1 ∧ (∀ j < m + 1, π₁ (znth (C m) j) = j) ∧
    ∀ j < m, (π₂ (znth (C m) (j + 1)) = 1 ∧ j ∈ Z ∨ π₂ (znth (C m) (j + 1)) = 0 ∧ j ∉ Z)

/-- The level `0` for `Z` exists in the model, and it is a level. -/
private lemma exists_isZeroLevel (hZ : Z ∈ 𝔐.sets) :
    ∃ C ∈ 𝔐.funs, IsZeroLevel Z C ∧ IsLevel C := by
  classical
  obtain ⟨C, hC, hs⟩ := RCA₀.exists_seq_fun (𝔐 := 𝔐) (l := fun m ↦ m + 1)
    (g := fun _ j ↦ ⟪j, if 0 < j ∧ j - 1 ∈ Z then 1 else 0⟫) (by rm_definability)
    (DefinableFn.pair (.var 1)
      (DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (.const 1) (.const 0)))
  have h₁ (m : 𝔐.N) {j : 𝔐.N} (hj : j < m + 1) : π₁ (znth (C m) j) = j := by
    rw [(hs m).2.2 j hj, pi₁_pair]
  refine ⟨C, hC, fun m ↦ ⟨(hs m).1, (hs m).2.1, fun j ↦ h₁ m, fun j hj ↦ ?_⟩, ?_⟩
  · rw [(hs m).2.2 _ (by simpa using hj), pi₂_pair]
    by_cases h : j ∈ Z <;> simp [h]
  · refine ⟨fun m ↦ (hs m).1, fun m ↦ by simp [(hs m).2.1], fun m ↦ h₁ m (by simp),
      fun m l hl ↦ ?_, fun m j hj ↦ ?_, fun m j hj ↦ ?_⟩
    · obtain rfl : m = l := by simpa [(hs m).2.1] using hl
      exact h₁ m (lt_add_one m)
    · have hj' : j < m := by simpa [(hs m).2.1] using hj
      rwa [h₁ m (hj'.trans (lt_add_one m))]
    · have hj' : j < m + 1 := (hs m).2.1 ▸ hj
      rw [h₁ m hj']
      exact ⟨(hs j).2.1, fun k hk ↦ by
        rw [(hs j).2.2 k hk, (hs m).2.2 k ((lt_succ_iff_le.1 hk).trans_lt hj')]⟩

/-- "`C` is a level", for the levels `c ⟪i, ·⟫`, is an arithmetical property of `i`. -/
private lemma isLevel_arith {c : 𝔐.N → 𝔐.N} (hc : c ∈ 𝔐.funs) :
    𝔐.DefinablePred .arith fun i ↦ IsLevel fun m ↦ c ⟪i, m⟫ := by
  have := Model.DefinableFn.of_mem_funs hc
  have h : 𝔐.DefinablePred .arith fun i ↦ ∀ m, Seq (c ⟪i, m⟫) ∧ 0 < lh (c ⟪i, m⟫) ∧
      π₁ (znth (c ⟪i, m⟫) 0) = 0 ∧
      (∀ l, lh (c ⟪i, m⟫) = l + 1 → π₁ (znth (c ⟪i, m⟫) l) = m) ∧
      (∀ j, j + 1 < lh (c ⟪i, m⟫) → π₁ (znth (c ⟪i, m⟫) j) < m) ∧
      ∀ j < lh (c ⟪i, m⟫), lh (c ⟪i, π₁ (znth (c ⟪i, m⟫) j)⟫) = j + 1 ∧
        ∀ k < j + 1, znth (c ⟪i, π₁ (znth (c ⟪i, m⟫) j)⟫) k = znth (c ⟪i, m⟫) k := by
    rm_definability
  exact h.of_iff fun v ↦ ⟨fun h ↦ ⟨fun m ↦ (h m).1, fun m ↦ (h m).2.1, fun m ↦ (h m).2.2.1,
    fun m ↦ (h m).2.2.2.1, fun m ↦ (h m).2.2.2.2.1, fun m ↦ (h m).2.2.2.2.2⟩,
    fun h m ↦ ⟨h.1 m, h.2 m, h.3 m, h.4 m, h.5 m, h.6 m⟩⟩

/-- **All levels, uniformly**: a function `c` of the model such that `c ⟪0, ·⟫` is the level for `Z`
and `c ⟪i + 1, ·⟫` is the level after `c ⟪i, ·⟫`.

Proof: `c ⟪i + 1, m⟫` is computed by `exists_step` from `c ⟪i, m⟫`, `c ⟪i, t⟫` and `c ⟪i + 1, t⟫`,
where `t < m` is the stage before `m` in `c ⟪i, m⟫`. The codes of these three pairs are smaller than
`⟪i + 1, m⟫`, so course-of-values recursion defines `c`
([`RCA₀.exists_rec_history`](##ReverseMath.RCA₀.exists_rec_history)). -/
private lemma exists_levels (hB : B ∈ 𝔐.funs) (hBb : IsBits B) (hZ : Z ∈ 𝔐.sets) :
    ∃ c ∈ 𝔐.funs, IsZeroLevel Z (fun m ↦ c ⟪0, m⟫) ∧ ∀ i, IsLevel (fun m ↦ c ⟪i, m⟫) ∧
      IsNextLevel (Enum B) (fun m ↦ c ⟪i, m⟫) fun m ↦ c ⟪i + 1, m⟫ := by
  classical
  obtain ⟨w, hw, hws⟩ := exists_step hB
  obtain ⟨z, hz, hz₀, hzl⟩ := exists_isZeroLevel hZ
  have := Model.DefinableFn.of_mem_funs hw
  have := Model.DefinableFn.of_mem_funs hz
  -- the stage before the last one of a string
  let pre (σ : 𝔐.N) : 𝔐.N := π₁ (znth σ (lh σ - 1 - 1))
  obtain ⟨c, hc, hcs⟩ := RCA₀.exists_rec_history (𝔐 := 𝔐) (g := fun p s ↦
    if π₁ p = 0 then z (π₂ p) else if π₂ p = 0 then ∅ ⁀' ⟪0, 0⟫ else
      w ⟪π₂ p, ⟪⟪znth s ⟪π₁ p - 1, π₂ p⟫, znth s ⟪π₁ p - 1, pre (znth s ⟪π₁ p - 1, π₂ p⟫)⟫⟫,
        znth s ⟪π₁ p, pre (znth s ⟪π₁ p - 1, π₂ p⟫)⟫⟫⟫)
    (DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (by rm_definability)
      (DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (by rm_definability)
        (by rm_definability)))
  have hcd := Model.DefinableFn.of_mem_funs hc
  have hc0 (m : 𝔐.N) : c ⟪0, m⟫ = z m := by
    obtain ⟨s, -, -, -, h⟩ := hcs ⟪0, m⟫
    simpa using h
  have hcz (i : 𝔐.N) : c ⟪i + 1, 0⟫ = ∅ ⁀' ⟪0, 0⟫ := by
    obtain ⟨s, -, -, -, h⟩ := hcs ⟪i + 1, 0⟫
    simpa using h
  have hcw {i m : 𝔐.N} (hm : 0 < m) (hpre : pre (c ⟪i, m⟫) < m) : c ⟪i + 1, m⟫ =
      w ⟪m, ⟪⟪c ⟪i, m⟫, c ⟪i, pre (c ⟪i, m⟫)⟫⟫, c ⟪i + 1, pre (c ⟪i, m⟫)⟫⟫⟫ := by
    obtain ⟨s, -, -, hs, h⟩ := hcs ⟪i + 1, m⟫
    have h₁ : znth s ⟪i, m⟫ = c ⟪i, m⟫ := hs _ (pair_lt_pair_left (lt_add_one i) m)
    simp only [pi₁_pair, pi₂_pair, hm.ne', add_tsub_cancel_right, h₁] at h
    rw [hs _ (pair_lt_pair (lt_add_one i) hpre), hs _ (pair_lt_pair_right _ hpre)] at h
    simpa using h
  have hnext {i : 𝔐.N} (hC : IsLevel fun m ↦ c ⟪i, m⟫) :
      IsNextLevel (Enum B) (fun m ↦ c ⟪i, m⟫) fun m ↦ c ⟪i + 1, m⟫ := by
    have hpre {m l : 𝔐.N} (hl : lh (c ⟪i, m⟫) = l + 1 + 1) :
        pre (c ⟪i, m⟫) = π₁ (znth (c ⟪i, m⟫) l) := by
      simp only [pre, hl, add_tsub_cancel_right]
    have hlt {m l : 𝔐.N} (hl : lh (c ⟪i, m⟫) = l + 1 + 1) : pre (c ⟪i, m⟫) < m :=
      hpre hl ▸ (hC.isStage_pred hl).2.1
    have hpos (m : 𝔐.N) : 0 < lh (c ⟪i + 1, m⟫) := by
      rcases eq_zero_or_pos m with rfl | hm
      · simp [hcz, seq_empty.lh_seqCons]
      · obtain ⟨l, hl⟩ := hC.exists_lh_eq hm
        rw [hcw hm (hlt hl)]
        exact (hws _ _ _ _).1
    refine ⟨?_, fun m l hl ↦ ?_⟩
    · have h0 := seq_empty.znth_seqCons_lh (x := (⟪0, 0⟫ : 𝔐.N))
      rw [lh_empty] at h0
      simp only [hcz, h0, pi₁_pair, seq_empty.lh_seqCons, lh_empty, zero_add, and_self, and_true]
      exact seq_empty.seqCons _
    · have hm : 0 < m := zero_le.trans_lt (hlt hl)
      have h := (hws m (c ⟪i, m⟫) (c ⟪i, pre (c ⟪i, m⟫)⟫) _).2 (hpos (pre (c ⟪i, m⟫)))
      rw [← hcw hm (hlt hl), hpre hl] at h
      exact h
  refine ⟨c, hc, by simpa only [hc0] using hz₀, fun i ↦ ?_⟩
  have hl : IsLevel fun m ↦ c ⟪i, m⟫ := by
    refine ACA₀.induction (P := fun i ↦ IsLevel fun m ↦ c ⟪i, m⟫) (by simpa only [hc0] using hzl)
      (fun i ih ↦ ?_) i (isLevel_arith hc)
    exact (hnext ih).isLevel ih (Enum.mono hBb ih) (by rm_definability) (by rm_definability)
      (enum_arith hB)
  exact ⟨hl, hnext hl⟩

/-! ### The descending sequence in `ω_n^X` -/

/-- `c` is the sequence of levels for `Z`, where `c ⟪i, m⟫` is the string of the level `i` at the
stage `m`. -/
private structure IsLevels (B : 𝔐.N → 𝔐.N) (Z : Set 𝔐.N) (c : 𝔐.N → 𝔐.N) : Prop where
  mem : c ∈ 𝔐.funs
  bits : IsBits B
  bits_mem : B ∈ 𝔐.funs
  zero : IsZeroLevel Z fun m ↦ c ⟪0, m⟫
  level (i : 𝔐.N) : IsLevel fun m ↦ c ⟪i, m⟫
  next (i : 𝔐.N) : IsNextLevel (Enum B) (fun m ↦ c ⟪i, m⟫) fun m ↦ c ⟪i + 1, m⟫

variable {c : 𝔐.N → 𝔐.N} {X W : Set 𝔐.N} {n k : 𝔐.N}

/-- A stage that looks true in the level `i + 1` also looks true in the level `i`. -/
private lemma IsLevels.isStage (h : IsLevels B Z c)
    (ht : IsStage (fun m ↦ c ⟪i + 1, m⟫) t m) : IsStage (fun m ↦ c ⟪i, m⟫) t m := by
  have := Model.DefinableFn.of_mem_funs h.mem
  exact (h.next i).isStage (h.level i) (Enum.mono h.bits (h.level i)) (by rm_definability)
    (by rm_definability) (enum_arith h.bits_mem) ht

/-- The function `H` such that `H ⟪k, m⟫` is the element of `ω_k^X` for the stage `m`. For `k = 0`,
it is the string `c ⟪n, m⟫`. For `k + 1`, it is given by `IsPowSeq` from the level `n - k` and the
values `H ⟪k, t⟫`. -/
private lemma IsLevels.exists_rec (h : IsLevels B Z c) (n : 𝔐.N) :
    ∃ H ∈ 𝔐.funs, (∀ m, H ⟪0, m⟫ = c ⟪n, m⟫) ∧
      ∀ k m, IsPowSeq (fun m ↦ c ⟪n - k, m⟫) (fun t ↦ H ⟪k, t⟫) m (H ⟪k + 1, m⟫) := by
  classical
  have := Model.DefinableFn.of_mem_funs h.mem
  have hplace : Model.DefinableFn (𝔐 := 𝔐) (k := 2) fun v ↦ place (v 0) (v 1) := by
    unfold place
    exact DefinableFn.ite ⟨by rm_definability, by rm_definability⟩
      (DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (by rm_definability)
        (by rm_definability)) (by rm_definability)
  -- `w ⟪⟪k + 1, m⟫, s⟫` is the sequence for `m`, if `s` lists the values of `H` before `⟪k + 1, m⟫`
  obtain ⟨w, hw, hws⟩ := RCA₀.exists_seq_fun (𝔐 := 𝔐)
    (l := fun a ↦ lh (c ⟪n - (π₁ (π₁ a) - 1), π₂ (π₁ a)⟫) + 1)
    (g := fun a j ↦ znth (π₂ a) ⟪π₁ (π₁ a) - 1,
      π₁ (znth (c ⟪n - (π₁ (π₁ a) - 1), π₂ (π₁ a)⟫)
        (place (c ⟪n - (π₁ (π₁ a) - 1), π₂ (π₁ a)⟫) j))⟫)
  have := Model.DefinableFn.of_mem_funs hw
  obtain ⟨H, hH, hHs⟩ := RCA₀.exists_rec_history (𝔐 := 𝔐)
    (g := fun p s ↦ if π₁ p = 0 then c ⟪n, π₂ p⟫ else w ⟪p, s⟫)
    (DefinableFn.ite ⟨by rm_definability, by rm_definability⟩ (by rm_definability)
      (by rm_definability))
  refine ⟨H, hH, fun m ↦ ?_, fun k m ↦ ?_⟩
  · obtain ⟨s, -, -, -, h⟩ := hHs ⟪0, m⟫
    simpa using h
  · obtain ⟨s, -, -, hs, hk⟩ := hHs ⟪k + 1, m⟫
    have hk : H ⟪k + 1, m⟫ = w ⟪⟪k + 1, m⟫, s⟫ := by simpa using hk
    obtain ⟨h₁, h₂, h₃⟩ := hws ⟪⟪k + 1, m⟫, s⟫
    simp only [pi₁_pair, pi₂_pair, add_tsub_cancel_right] at h₂ h₃
    rw [hk]
    refine ⟨h₁, h₂, fun j hj ↦ ?_⟩
    have hC := h.level (n - k)
    have hle : π₁ (znth (c ⟪n - k, m⟫) (place (c ⟪n - k, m⟫) j)) ≤ m :=
      hC.le ⟨_, place_lt hC m j, rfl⟩
    rw [h₃ j hj, hs _ ((pair_le_pair_right k hle).trans_lt (pair_lt_pair_left (lt_add_one k) m))]

/-- **The descending sequence**: suppose that the strings `c ⟪n, m⟫` of the level `n` are elements
of `X`, and that `c ⟪n, m⟫ <_X c ⟪n, t⟫` if `t ≠ m` looks true at `m` in this level. Then `ω_n^X` is
not well-founded.

Proof: by induction on `k ≤ n`, `H ⟪k, m⟫ < H ⟪k, t⟫` in `ω_k^X` if `t ≠ m` looks true at `m` in the
level `n - k`. For `k = n` this is the level `0`, where `m` looks true at `m + 1`. So the sequence
`H ⟪n, 0⟫, H ⟪n, 1⟫, …` descends. -/
private lemma IsLevels.not_wf (h : IsLevels B Z c) (hX : LO X) (hW : W ∈ 𝔐.sets)
    (hseq : IsOmegaPowSeq n X W) (hfield : ∀ m, c ⟪n, m⟫ ∈ field X)
    (hlt : ∀ t m, IsStage (fun m ↦ c ⟪n, m⟫) t m → t ≠ m → OrdLT X (c ⟪n, m⟫) (c ⟪n, t⟫)) :
    ¬WF (column W n) := by
  have hcd := Model.DefinableFn.of_mem_funs h.mem
  obtain ⟨H, hH, hH0, hHs⟩ := h.exists_rec n
  have := Model.DefinableFn.of_mem_funs hH
  have key : n ≤ n → (∀ m, H ⟪n, m⟫ ∈ field (column W n)) ∧
      ∀ t m, IsStage (fun m ↦ c ⟪n - n, m⟫) t m → t ≠ m →
        OrdLT (column W n) (H ⟪n, m⟫) (H ⟪n, t⟫) := by
    refine ACA₀.induction (P := fun k ↦ k ≤ n → (∀ m, H ⟪k, m⟫ ∈ field (column W k)) ∧
      ∀ t m, IsStage (fun m ↦ c ⟪n - k, m⟫) t m → t ≠ m →
        OrdLT (column W k) (H ⟪k, m⟫) (H ⟪k, t⟫)) (fun _ ↦ ?_) (fun k ih hk ↦ ?_) n
      (by unfold IsStage OrdLT; simp only [mem_field, mem_column]; rm_definability)
    · simpa only [hH0, hseq.1, tsub_zero] using ⟨hfield, hlt⟩
    have hkn := succ_le_iff_lt.1 hk
    obtain ⟨hf, hl⟩ := ih hkn.le
    obtain ⟨l, rfl⟩ := exists_add_of_le hk
    have h₁ : k + 1 + l - k = l + 1 := by rw [add_assoc, add_comm 1 l, add_tsub_cancel_left]
    have hk' := hHs k
    rw [hseq.2 k hkn, add_tsub_cancel_left]
    rw [h₁] at hl hk'
    have hcan (m : 𝔐.N) := (hk' m).isCantorSeq (h.level (l + 1)) hf hl
    exact ⟨fun m ↦ mem_field_omegaPow.2 (hcan m), fun t m ht hne ↦
      (h.next l).ordLT_of_isPowSeq (f := fun m ↦ H ⟪k + 1, m⟫) (h.level l)
        (Enum.mono h.bits (h.level l)) (by rm_definability) (by rm_definability)
        (enum_arith h.bits_mem) (RCA₀.column_mem hW k) (hseq.lo hW hX hkn.le) hf hl
        (by rm_definability) hk' ht hne⟩
  refine fun hwf ↦ hwf ⟨fun m ↦ H ⟪n, m⟫, RCA₀.fun_mem, fun m ↦ ?_⟩
  refine (key le_rfl).2 m (m + 1) ?_ (lt_add_one m).ne
  rw [tsub_self]
  obtain ⟨-, hl, hst, -⟩ := h.zero (m + 1)
  have hm : m < m + 1 + 1 := (lt_add_one m).trans (lt_add_one _)
  exact ⟨m, hl ▸ hm, hst m hm⟩

/-! ### The jumps from a path -/

/-- The bits of the strings are `0` or `1`. -/
private lemma IsLevels.bit_eq (h : IsLevels B Z c) {j : 𝔐.N} (hj : j + 1 < lh (c ⟪i, m⟫)) :
    π₂ (znth (c ⟪i, m⟫) (j + 1)) = 1 ∨ π₂ (znth (c ⟪i, m⟫) (j + 1)) = 0 := by
  have := Model.DefinableFn.of_mem_funs h.mem
  rcases eq_zero_or_pos i with rfl | hi
  · obtain ⟨-, hl, -, hb⟩ := h.zero m
    exact (hb j (by simpa [hl] using hj)).imp And.left And.left
  · obtain ⟨i, rfl⟩ := eq_succ_of_pos hi
    exact ((h.next i).bit (h.level i) (Enum.mono h.bits (h.level i)) (by rm_definability)
      (by rm_definability) (enum_arith h.bits_mem) hj).imp And.left And.left

/-- `P` lists different stages `P 0, P 1, …` such that each one looks true at all later ones in the
level `n`. -/
private def IsTrueSeq (c : 𝔐.N → 𝔐.N) (n : 𝔐.N) (P : 𝔐.N → 𝔐.N) : Prop :=
  ∀ a b, a < b → IsStage (fun m ↦ c ⟪n, m⟫) (P a) (P b) ∧ P a ≠ P b

/-- The set that the level `i` approximates along the stages `P 0, P 1, …`: it contains `q` iff the
bit about `q` in some string `c ⟪i, P a⟫` is `1`. -/
private def limitSet (c P : 𝔐.N → 𝔐.N) (i : 𝔐.N) : Set 𝔐.N :=
  {q | ∃ a, q + 1 < lh (c ⟪i, P a⟫) ∧ π₂ (znth (c ⟪i, P a⟫) (q + 1)) = 1}

section Limit

variable {P : 𝔐.N → 𝔐.N} {a b : 𝔐.N}

/-- If each stage `P a` looks true at all later ones in the level `n`, then also in all levels
`i ≤ n`. -/
private lemma IsTrueSeq.of_le (h : IsLevels B Z c) (hP : P ∈ 𝔐.funs)
    (hT : IsTrueSeq c n P) (hi : i ≤ n) : IsTrueSeq c i P := by
  have := Model.DefinableFn.of_mem_funs (𝔐 := 𝔐) hP
  have := Model.DefinableFn.of_mem_funs (𝔐 := 𝔐) h.mem
  obtain ⟨d, rfl⟩ := exists_add_of_le hi
  refine ACA₀.induction (P := fun d ↦ IsTrueSeq c (i + d) P → IsTrueSeq c i P)
    (fun h ↦ by simpa using h) (fun d ih hT ↦ ih fun a b hab ↦ ?_) d
    (by unfold IsTrueSeq IsStage; rm_definability) hT
  obtain ⟨h₁, h₂⟩ := hT a b hab
  rw [← add_assoc] at h₁
  exact ⟨h.isStage h₁, h₂⟩

/-- The string `c ⟪i, P a⟫` is longer than `a`. -/
private lemma IsTrueSeq.lt_lh (h : IsLevels B Z c) (hP : P ∈ 𝔐.funs)
    (hT : IsTrueSeq c i P) (a : 𝔐.N) : a < lh (c ⟪i, P a⟫) := by
  have := Model.DefinableFn.of_mem_funs (𝔐 := 𝔐) hP
  have := Model.DefinableFn.of_mem_funs (𝔐 := 𝔐) h.mem
  refine ACA₀.induction (P := fun a ↦ a < lh (c ⟪i, P a⟫)) ((h.level i).pos _) (fun a ih ↦ ?_) a
  obtain ⟨h₁, h₂⟩ := hT a (a + 1) (lt_add_one a)
  exact (succ_le_iff_lt.2 ih).trans_lt ((h.level i).lt_of_ne h₁ h₂).2

/-- Two of the strings `c ⟪i, P a⟫` agree where both are defined. -/
private lemma IsTrueSeq.agree (h : IsLevels B Z c) (hT : IsTrueSeq c i P) (ha : q < lh (c ⟪i, P a⟫))
    (hb : q < lh (c ⟪i, P b⟫)) : znth (c ⟪i, P a⟫) q = znth (c ⟪i, P b⟫) q := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exact ((h.level i).le_lh (hT a b hab).1).2 q ha
  · rfl
  · exact (((h.level i).le_lh (hT b a hab).1).2 q hb).symm

/-- If the string `c ⟪i, P a⟫` has a bit about `q`, then `q` is in the limit set iff this bit is
`1`. -/
private lemma IsTrueSeq.mem_limitSet (h : IsLevels B Z c) (hT : IsTrueSeq c i P)
    (ha : q + 1 < lh (c ⟪i, P a⟫)) :
    q ∈ limitSet c P i ↔ π₂ (znth (c ⟪i, P a⟫) (q + 1)) = 1 :=
  ⟨fun ⟨_, hb, h'⟩ ↦ hT.agree h ha hb ▸ h', fun h' ↦ ⟨a, ha, h'⟩⟩

/-- The sequences of bits of the strings `c ⟪i, P a⟫` are the initial segments of the limit set. -/
private lemma IsTrueSeq.isInitialSegment (h : IsLevels B Z c) (hT : IsTrueSeq c i P)
    (hq : q < lh (c ⟪i, P a⟫)) :
    IsInitialSegment (B ⟪c ⟪i, P a⟫, q⟫) (limitSet c P i) := by
  obtain ⟨h₁, h₂, h₃⟩ := h.bits (c ⟪i, P a⟫) q
  have hlt {j : 𝔐.N} (hj : j < q) : j + 1 < lh (c ⟪i, P a⟫) := (succ_le_iff_lt.2 hj).trans_lt hq
  refine ⟨⟨h₁, fun j hj ↦ ?_⟩, fun j hj ↦ ?_⟩ <;> rw [h₂] at hj <;> rw [h₃ j hj]
  · exact (h.bit_eq (hlt hj)).symm
  · exact (hT.mem_limitSet h (hlt hj)).symm

/-- A number is in the jump of the limit set iff one of the strings enumerates it. -/
private lemma IsTrueSeq.mem_jump_limitSet (h : IsLevels B Z c) (hP : P ∈ 𝔐.funs)
    (hT : IsTrueSeq c i P) :
    p ∈ jump (limitSet c P i) ↔ ∃ a, Enum B (c ⟪i, P a⟫) p := by
  rw [mem_jump_iff]
  constructor
  · rintro ⟨s, hs, hp⟩
    have hq := hT.lt_lh h hP (lh s)
    have hs' := hT.isInitialSegment h hq
    obtain ⟨h₁, h₂, -⟩ := h.bits (c ⟪i, P (lh s)⟫) (lh s)
    have heq : s = B ⟪c ⟪i, P (lh s)⟫, lh s⟫ := hs.1.1.ext_znth h₁ h₂.symm fun j hj ↦
      AgreesWith.znth_eq hs.1 hs'.1 hs.2 hs'.2 hj (by rwa [h₂])
    exact ⟨lh s, lh s, hq, heq ▸ hp⟩
  · rintro ⟨a, q, hq, hp⟩
    exact ⟨_, hT.isInitialSegment h hq, hp⟩

/-- **The limit sets are the jumps**: the limit set of the level `i + 1` is the jump of the limit
set of the level `i`.

Proof: `p` is in the jump iff some string `c ⟪i, P a⟫` enumerates it
(`IsTrueSeq.mem_jump_limitSet`). Then all later strings `c ⟪i, P b⟫` enumerate it as well. For large
`b`, the string `c ⟪i + 1, P b⟫` has a bit about `p`, which tells whether `c ⟪i, P b⟫` enumerates
`p`. -/
private lemma IsTrueSeq.limitSet_succ (h : IsLevels B Z c) (hP : P ∈ 𝔐.funs)
    (hT : IsTrueSeq c i P) (hT' : IsTrueSeq c (i + 1) P) :
    limitSet c P (i + 1) = jump (limitSet c P i) := by
  have := Model.DefinableFn.of_mem_funs (𝔐 := 𝔐) h.mem
  have hbit {a p : 𝔐.N} (hp : p + 1 < lh (c ⟪i + 1, P a⟫)) :=
    (h.next i).bit (h.level i) (Enum.mono h.bits (h.level i)) (by rm_definability)
      (by rm_definability) (enum_arith h.bits_mem) hp
  ext p
  rw [hT.mem_jump_limitSet h hP]
  constructor
  · rintro ⟨a, ha, hp⟩
    exact ⟨a, ((hbit ha).resolve_right fun h0 ↦ zero_ne_one (h0.1.symm.trans hp)).2⟩
  · rintro ⟨a, ha⟩
    -- a later stage `P b` with a string of length greater than `p + 1`
    obtain ⟨b, hab, hpb⟩ : ∃ b, a < b ∧ p + 1 < b :=
      ⟨max (a + 1) (p + 1 + 1), (lt_add_one a).trans_le (le_max_left _ _),
        (lt_add_one _).trans_le (le_max_right _ _)⟩
    have hp := hpb.trans (hT'.lt_lh h hP b)
    refine ⟨b, hp, ((hbit hp).resolve_right fun h0 ↦ h0.2 ?_).1⟩
    exact Enum.mono h.bits (h.level i) _ _ p (hT a b hab).1 ha

/-- If each stage `P a` looks true at all later ones in the level `n`, then the first `n` jumps of
`Z` exist: they are the limit sets of the levels `0, …, n`. -/
private lemma IsTrueSeq.exists_isJumpSeq (h : IsLevels B Z c) (hP : P ∈ 𝔐.funs)
    (hT : IsTrueSeq c n P) :
    ∃ Y ∈ 𝔐.sets, IsJumpSeq n Z Y := by
  have := Model.DefinableFn.of_mem_funs (𝔐 := 𝔐) hP
  have := Model.DefinableFn.of_mem_funs (𝔐 := 𝔐) h.mem
  have hcol (i : 𝔐.N) : column {r | π₂ r ∈ limitSet c P (π₁ r)} i = limitSet c P i := by
    ext
    simp
  refine ⟨{r | π₂ r ∈ limitSet c P (π₁ r)}, ?_, ?_, fun i hi ↦ ?_⟩
  · unfold limitSet
    exact ACA₀.setOf_mem
  · have hT₀ := hT.of_le h hP (i := 0) zero_le
    ext q
    have hq := (succ_le_iff_lt.2 (lt_add_one q)).trans_lt (hT₀.lt_lh h hP (q + 1))
    obtain ⟨-, hl, -, hb⟩ := h.zero (P (q + 1))
    rw [hcol, hT₀.mem_limitSet h (hT₀.lt_lh h hP (q + 1))]
    have hb := hb q (by simpa [hl] using hT₀.lt_lh h hP (q + 1))
    exact ⟨fun h1 ↦ (hb.resolve_right fun h0 ↦ zero_ne_one (h0.1.symm.trans h1)).2,
      fun hZ ↦ (hb.resolve_right fun h0 ↦ h0.2 hZ).1⟩
  · rw [hcol, hcol]
    exact (hT.of_le h hP hi.le).limitSet_succ h hP (hT.of_le h hP (succ_le_iff_lt.2 hi))

end Limit

/-! ### The equivalences -/

/-- **If every `ω_n^X` is a well-ordering, then the first `n` jumps of every set exist**, in `ACA₀`
([MarconeMontalban2011], Theorem 5.22).

Proof: let `X` be the Kleene–Brouwer ordering of the tree `T` of the strings `c ⟪n, m⟫`. Then
`ω_n^X` has a descending sequence (`IsLevels.not_wf`), so `X` is not a well-ordering, and `T` has an
infinite path. Its initial segment of length `a + 1` is the string for a stage `P a`, and each `P a`
looks true at all later ones in the level `n`. So `IsTrueSeq.exists_isJumpSeq` gives the jumps. -/
private theorem exists_isJumpSeq_of_iterOmegaPowWO (h : IterOmegaPowWO 𝔐) (hZ : Z ∈ 𝔐.sets)
    (n : 𝔐.N) : ∃ Y ∈ 𝔐.sets, IsJumpSeq n Z Y := by
  obtain ⟨B, hB, hBb⟩ := exists_isBits (𝔐 := 𝔐)
  obtain ⟨c, hc, hc0, hcl⟩ := exists_levels hB hBb hZ
  have hL : IsLevels B Z c := ⟨hc, hBb, hB, hc0, fun i ↦ (hcl i).1, fun i ↦ (hcl i).2⟩
  have hC := hL.level n
  have := Model.DefinableFn.of_mem_funs hc
  let T : Set 𝔐.N := {s | s = ∅ ∨ ∃ m, s = c ⟪n, m⟫}
  have hT : T ∈ 𝔐.sets := ACA₀.setOf_mem
  have hTt : IsTree T := by
    refine ⟨?_, ?_⟩
    · rintro s (rfl | ⟨m, rfl⟩)
      exacts [seq_empty, hC.seq m]
    · rintro s hs t ht hts
      rcases eq_zero_or_pos (lh t) with hl | hl
      · exact .inl (ht.ext_znth seq_empty (by simpa using hl) fun i hi ↦ absurd hi (by simp [hl]))
      obtain ⟨l, hl⟩ := eq_succ_of_pos hl
      rcases hs with rfl | ⟨m, rfl⟩
      · have := ((ht.subset_iff seq_empty).1 hts).1
        simp [hl] at this
      obtain ⟨hle, hag⟩ := (ht.subset_iff (hC.seq m)).1 hts
      obtain ⟨h₁, h₂⟩ := hC.coherent m l ((lt_add_one l).trans_le (hl ▸ hle))
      refine .inr ⟨_, ht.ext_znth (hC.seq _) (hl.trans h₁.symm) fun i hi ↦ ?_⟩
      rw [hag i hi]
      exact (h₂ i (hl ▸ hi)).symm
  have hmem (m : 𝔐.N) : c ⟪n, m⟫ ∈ T := .inr ⟨m, rfl⟩
  have hlo := lo_kleeneBrouwer hTt
  have hKB : ¬WO (kleeneBrouwer T) := fun hwo ↦ by
    obtain ⟨W, hW, hWs⟩ := RCA₀.exists_isOmegaPowSeq (RCA₀.kleeneBrouwer_mem hT)
    refine hL.not_wf hlo hW (hWs n) (fun m ↦ by rw [field_kleeneBrouwer]; exact hmem m)
      (fun t m ht hne ↦ ?_) (h _ (RCA₀.kleeneBrouwer_mem hT) hwo n W hW (hWs n)).wf
    have hlt : KBLT (c ⟪n, m⟫) (c ⟪n, t⟫) :=
      .inl ⟨(hC.lt_of_ne ht hne).2, fun i hi ↦ ((hC.le_lh ht).2 i hi).symm⟩
    exact ⟨pair_mem_kleeneBrouwer.2 ⟨hmem m, hmem t, .inr hlt⟩,
      fun he ↦ KBLT.irrefl (c ⟪n, t⟫) (by rwa [he] at hlt)⟩
  obtain ⟨f, hf, hp⟩ := not_not.1 ((ACA₀.wo_kleeneBrouwer_iff hT hTt).not.1 hKB)
  have := Model.DefinableFn.of_mem_funs hf
  -- the initial segment of length `a + 1` of the path is the string for the stage `π₁ (f a)`
  have hpath (a : 𝔐.N) : lh (c ⟪n, π₁ (f a)⟫) = a + 1 ∧
      ∀ i < a + 1, znth (c ⟪n, π₁ (f a)⟫) i = f i := by
    obtain ⟨s, rfl | ⟨m, rfl⟩, hl, hs⟩ := hp (a + 1)
    · simp at hl
    · have hm : π₁ (f a) = m := by rw [← hs a (lt_add_one a), hC.last m a hl]
      rw [hm]
      exact ⟨hl, hs⟩
  refine IsTrueSeq.exists_isJumpSeq (P := fun a ↦ π₁ (f a)) hL RCA₀.fun_mem fun a b hab ↦ ?_
  obtain ⟨hlb, hsb⟩ := hpath b
  have hab' : a < b + 1 := hab.trans (lt_add_one b)
  refine ⟨⟨a, hlb ▸ hab', by rw [hsb a hab']⟩, fun he ↦ ?_⟩
  have h₁ := (hpath a).1
  have he : π₁ (f a) = π₁ (f b) := he
  rw [he, hlb] at h₁
  exact hab.ne' (by simpa using h₁)

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-- If `ω_n^X` is a well-ordering for every well-ordering `X` and every `n`, then `ACA₀′`. The case
`n = 1` gives `ACA` ([`RCA₀.aca_of_omegaPowWO`](##ReverseMath.RCA₀.aca_of_omegaPowWO)), and the rest
of the proof takes place in `ACA₀`. -/
theorem aca₀Prime_of_iterOmegaPowWO (h : IterOmegaPowWO 𝔐) : ACA₀Prime 𝔐 := by
  have : ACA₀ 𝔐 :=
    (aca₀_iff 𝔐).2 ⟨inferInstance, aca_of_omegaPowWO (omegaPowWO_of_iterOmegaPowWO h)⟩
  exact ⟨fun _ hZ n ↦ exists_isJumpSeq_of_iterOmegaPowWO h hZ n⟩

/-- **Over `RCA₀`, the statement that `ω_n^X` is a well-ordering for every well-ordering `X` and
every `n` is equivalent to Ramsey's theorem for all exponents** ([MarconeMontalban2011], Theorem
5.22, with `ACA₀′` instead of Ramsey's theorem). -/
theorem iterOmegaPowWO_iff_rtAll : IterOmegaPowWO 𝔐 ↔ RTAll 𝔐 :=
  ⟨fun h ↦ rtAll_iff_aca₀Prime.2 (aca₀Prime_of_iterOmegaPowWO h),
    fun h ↦ iterOmegaPowWO_of_goodArrays (goodArrays_of_rtAll h)⟩

/-- **Over `RCA₀`, the statement that all arrays `[ℕ]ⁿ⁺¹ → ℕⁿ × X` are good, for all well-orderings
`X` and all `n`, is equivalent to Ramsey's theorem for all exponents.** If all arrays are good, then
all `ω_n^X` are well-orderings ([Freund2024], Theorem 6), and this implies Ramsey's theorem
(`RCA₀.iterOmegaPowWO_iff_rtAll`). -/
theorem goodArrays_iff_rtAll : GoodArrays 𝔐 ↔ RTAll 𝔐 :=
  ⟨fun h ↦ iterOmegaPowWO_iff_rtAll.1 (iterOmegaPowWO_of_goodArrays h), goodArrays_of_rtAll⟩

end RCA₀

/-- "`ω_n^X` is a well-ordering for every well-ordering `X` and every `n`" implies `ACA₀′`, as a
`⊨ₛ` statement. -/
theorem iterOmegaPowWO_entails_aca₀Prime :
    (fun 𝔐 ↦ ∃ _ : RCA₀ 𝔐, IterOmegaPowWO 𝔐) ⊨ₛ ACA₀Prime :=
  fun _ ⟨_, h⟩ ↦ RCA₀.aca₀Prime_of_iterOmegaPowWO h

end ReverseMath
