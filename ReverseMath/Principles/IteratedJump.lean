module

public import ReverseMath.Principles.ATR
public import ReverseMath.Principles.TuringJump

/-!
# Iterated Turing jumps: `ACA₀′` and `ACA₀⁺`

Over [`RCA₀`](##ReverseMath.RCA₀), arithmetical comprehension says that every set `X` has a Turing
jump `X′` ([`RCA₀.aca_iff_jump_mem`](##ReverseMath.RCA₀.aca_iff_jump_mem)). Hence
[`ACA₀`](##ReverseMath.ACA₀) proves that the `n`-th jump `X⁽ⁿ⁾` exists for each *standard* `n`, that
is, for each of the numbers `0, 1, 2, …`. It does not prove "for every `n`, `X⁽ⁿ⁾` exists", because
in a nonstandard model `n` ranges over further numbers. Two systems between `ACA₀` and
[`ATR₀`](##ReverseMath.ATR₀) add such a statement:

* **`ACA₀′`**: for every set `X` and every number `n` of the model, the first `n` jumps
  `X, X′, X″, …, X⁽ⁿ⁾` exist together, as the columns of one set.
* **`ACA₀⁺`**: for every set `X` the *`ω`-jump* exists, the set whose columns are all the jumps
  `X⁽ⁱ⁾`.

This file defines the two systems and proves `ATR₀ ⊢ ACA₀⁺ ⊢ ACA₀′`.

* **`ATR₀` proves `ACA₀⁺`.** Arithmetical transfinite recursion along the ordering `(ℕ, ≤)` iterates
  every arithmetical operator, in particular the jump.
* **Post's theorem.** A set that is arithmetical in `X`, that is, defined from `X` by a formula
  without set quantifiers, is Turing reducible to `X⁽𝑞⁾` for some standard `q`. The proof is by
  induction on the formula: each number quantifier costs at most one jump. Since `X⁽𝑞⁺¹⁾` is not
  Turing reducible to `X⁽𝑞⁾`, a set that contains all standard jumps of `X` is not arithmetical in
  `X`. The separations of the two systems rest on this fact.

## Main definitions

* `Model.IsJumpSeq n X Y`: the columns `0, …, n` of `Y` are `X, X′, …, X⁽ⁿ⁾`.
* `Model.IsOmegaJump X Y`: column `i` of `Y` is `X⁽ⁱ⁾`, for every number `i` of the model.
* `ACA₀Prime`, `ACA₀Plus`: the systems `ACA₀′` and `ACA₀⁺`.
* `Model.JumpReducible Θ q`: `Θ X` is `Δ⁰₁` in `X⁽𝑞⁾`, uniformly in `X`, that is, by the same
  formulas for all `X`.

## Main results

* `ATR₀.exists_iterate`: `ATR₀` iterates every arithmetical operator along all numbers of the model.
* `ATR₀` implies `ACA₀⁺` ([Simpson2009], proof of Theorem VIII.1.13), and `ACA₀⁺` implies `ACA₀′`.
  Both implications are instances.
* `RCA₀.aca₀Prime_iff`, `RCA₀.aca₀Plus_iff`: over `RCA₀`, the axiom on jumps alone axiomatizes each
  system, because it implies `ACA`.
* `ACA₀.exists_isJumpSeq_natCast`: `ACA₀` proves that the first `n` jumps exist, for every standard
  `n`.
* `Model.exists_jumpReducible`, `RCA₀.exists_turingLE_column_of_arith`: Post's theorem, for families
  and for sets. The form is qualitative: it does not say how `q` depends on the complexity of the
  formula.
* `RCA₀.not_arith_of_isJumpSeq`: a set whose columns include all standard jumps of `X` is not
  arithmetical in `X`.

## Implementation notes

* **Same ω-models.** In an ω-model every number is standard, and for standard `n` the axiom of
  `ACA₀′` is a theorem of `ACA₀`. So `ACA₀` and `ACA₀′` have the same ω-models.
* **Another form of the `ω`-jump.** In Simpson's `ω`-jump ([Simpson2009], Definition VIII.3.5)
  column `0` is `X`, and column `b + 1` is the jump of all columns `≤ b` together, not of column `b`
  alone.

## See also

* [`Principles.ArithIteration`](##ReverseMath.Principles.ArithIteration): `ACA₀′` and `ACA₀⁺`
  iterate every arithmetical operator.
* [`NonstandardModel.IteratedJump`](##ReverseMath.NonstandardModel.IteratedJump): the separations
  `ACA₀ ⊬ ACA₀′` and `ACA₀′ ⊬ ACA₀⁺`.

## References

* [DzhafarovMummert2022]
* [Hirschfeldt2014]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

section Definitions

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {X Y : Set 𝔐.N} {m n i j : 𝔐.N}

/-- The columns `0, …, n` of `Y` are the jumps `X, X′, …, X⁽ⁿ⁾`: column `0` is `X`, and column
`i + 1` is the jump of column `i`, for `i < n`. -/
def IsJumpSeq (n : 𝔐.N) (X Y : Set 𝔐.N) : Prop :=
  column Y 0 = X ∧ ∀ i < n, column Y (i + 1) = jump (column Y i)

/-- `Y` is the `ω`-jump of `X`: column `i` of `Y` is the `i`-th jump `X⁽ⁱ⁾`, for every number `i` of
the model. -/
def IsOmegaJump (X Y : Set 𝔐.N) : Prop :=
  column Y 0 = X ∧ ∀ i, column Y (i + 1) = jump (column Y i)

/-- A sequence of `n` jumps contains every shorter one. -/
lemma IsJumpSeq.mono (h : IsJumpSeq n X Y) (hmn : m ≤ n) : IsJumpSeq m X Y :=
  ⟨h.1, fun i hi ↦ h.2 i (hi.trans_le hmn)⟩

/-- The `ω`-jump contains the sequence of the first `n` jumps. -/
lemma IsOmegaJump.isJumpSeq (h : IsOmegaJump X Y) (n : 𝔐.N) : IsJumpSeq n X Y :=
  ⟨h.1, fun i _ ↦ h.2 i⟩

/-- The columns of `Y` from column `i` on are the jumps of column `i`: shifted by `i`, they form a
sequence of `j` jumps if `i + j ≤ n`. -/
lemma IsJumpSeq.shift (h : IsJumpSeq n X Y) (hij : i + j ≤ n) :
    IsJumpSeq j (column Y i) {p | ⟪i + π₁ p, π₂ p⟫ ∈ Y} := by
  have hc (a) : column {p | ⟪i + π₁ p, π₂ p⟫ ∈ Y} a = column Y (i + a) := by ext; simp
  refine ⟨by simp [hc], fun a ha ↦ ?_⟩
  rw [hc, hc, ← add_assoc]
  exact h.2 _ ((add_lt_add_right ha i).trans_le hij)

end Definitions

end Model

/-! ## The systems -/

open Model

section Systems

variable (𝔐 : Model.{u})

/-- `𝔐` is a model of **`ACA₀′`** ([Hirschfeldt2014], p. 90; [DzhafarovMummert2022], Definition
5.6.5): `ACA₀`, and for every set `X` and every number `n` of the model, standard or not, some set
has the columns `X, X′, …, X⁽ⁿ⁾`. -/
class ACA₀Prime : Prop extends ACA₀ 𝔐 where
  /-- The first `n` jumps of every set exist. -/
  exists_isJumpSeq : ∀ X ∈ 𝔐.sets, ∀ n, ∃ Y ∈ 𝔐.sets, IsJumpSeq n X Y

/-- `𝔐` is a model of **`ACA₀⁺`** ([Simpson2009], Definition X.3.2; [DzhafarovMummert2022],
Definition 5.6.8): `ACA₀`, and every set has an `ω`-jump. -/
class ACA₀Plus : Prop extends ACA₀ 𝔐 where
  /-- The `ω`-jump of every set exists. -/
  exists_isOmegaJump : ∀ X ∈ 𝔐.sets, ∃ Y ∈ 𝔐.sets, IsOmegaJump X Y

variable {𝔐}

/-- Column `i` of a set of the model is a set of the model. -/
lemma RCA₀.column_mem [RCA₀ 𝔐] {Y : Set 𝔐.N} (hY : Y ∈ 𝔐.sets) (i : 𝔐.N) :
    column Y i ∈ 𝔐.sets := RCA₀.setOf_mem

/-- Over `RCA₀`, the existence of the first `n` jumps for all `n` axiomatizes `ACA₀′`: it implies
`ACA`, because for `n = 1` it gives the jump of every set. -/
theorem RCA₀.aca₀Prime_iff [RCA₀ 𝔐] :
    ACA₀Prime 𝔐 ↔ ∀ X ∈ 𝔐.sets, ∀ n, ∃ Y ∈ 𝔐.sets, IsJumpSeq n X Y := by
  refine ⟨fun h ↦ h.exists_isJumpSeq, fun h ↦ ?_⟩
  have : ACA₀ 𝔐 := (aca₀_iff 𝔐).2 ⟨inferInstance, RCA₀.aca_iff_jump_mem.2 fun X hX ↦ by
    obtain ⟨Y, hY, h0, hs⟩ := h X hX 1
    rw [← h0, ← hs 0 one_pos]
    exact RCA₀.column_mem hY _⟩
  exact ⟨h⟩

/-- **`ACA₀⁺` implies `ACA₀′`**: the `ω`-jump contains the first `n` jumps. -/
instance (priority := 100) [ACA₀Plus 𝔐] : ACA₀Prime 𝔐 := ⟨fun X hX n ↦
  let ⟨Y, hY, h⟩ := ACA₀Plus.exists_isOmegaJump X hX
  ⟨Y, hY, h.isJumpSeq n⟩⟩

/-- Over `RCA₀`, the existence of `ω`-jumps axiomatizes `ACA₀⁺`: it implies the axiom of `ACA₀′`,
and so `ACA`. -/
theorem RCA₀.aca₀Plus_iff [RCA₀ 𝔐] :
    ACA₀Plus 𝔐 ↔ ∀ X ∈ 𝔐.sets, ∃ Y ∈ 𝔐.sets, IsOmegaJump X Y := by
  refine ⟨fun h ↦ h.exists_isOmegaJump, fun h ↦ ?_⟩
  have : ACA₀Prime 𝔐 := RCA₀.aca₀Prime_iff.2 fun X hX n ↦
    let ⟨Y, hY, h⟩ := h X hX
    ⟨Y, hY, h.isJumpSeq n⟩
  exact ⟨h⟩

end Systems

variable {𝔐 : Model.{u}}

/-! ## `ATR₀` proves `ACA₀⁺` -/

/-- **Iteration in `ATR₀`**: for every arithmetical operator `Φ` and every set `X` there is a set
`Y` with column `0` equal to `X` and column `i + 1` equal to `Φ(Yᵢ) = {n | Φ Yᵢ n}`, where `Yᵢ` is
column `i`.

Proof: arithmetical transfinite recursion along `(ℕ, ≤)`. At step `j` the recursion has the set of
all pairs in the columns below `j`, but not the number `j`, and an empty column leaves no trace in
this set. So column `j` is stored as `{0} ∪ {x + 1 | x ∈ Yⱼ}`, which is never empty. The last column
below `j` is then the largest `i` such that `⟪i, 0⟫` is in the set, and if there is none, then
`j = 0` and the new column is `X`. -/
theorem ATR₀.exists_iterate [ATR₀ 𝔐] {Φ : Set 𝔐.N → 𝔐.N → Prop} {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets)
    (hΦ : 𝔐.UDefinablePred .arith Φ := by rm_definability) :
    ∃ Y ∈ 𝔐.sets, column Y 0 = X ∧ ∀ i, column Y (i + 1) = {n | Φ (column Y i) n} := by
  let Θ : Set 𝔐.N → 𝔐.N → Prop := fun Z n ↦ n = 0 ∨ ∃ m, n = m + 1 ∧
    (((∀ p, p ∉ Z) ∧ m ∈ X) ∨
      ∃ i, ⟪i, 0⟫ ∈ Z ∧ (∀ i', ⟪i', 0⟫ ∈ Z → i' ≤ i) ∧ Φ {x | ⟪i, x + 1⟫ ∈ Z} m)
  obtain ⟨H, hH, h⟩ := ATR₀.exists_isHierarchy (Θ := Θ) RCA₀.leSet_mem RCA₀.wo_leSet (by
    simp only [Θ]; rm_definability)
  have h0 (j : 𝔐.N) : ⟪j, 0⟫ ∈ H := (h j 0).2 ⟨by simp, .inl rfl⟩
  have hb (j p : 𝔐.N) : p ∈ colsBelow (OrdLT leSet) H j ↔ π₁ p < j ∧ p ∈ H := by
    rw [mem_colsBelow, ordLT_leSet]
  -- the recursion equation, with the columns below `j` written out
  have hs (j m : 𝔐.N) : ⟪j, m + 1⟫ ∈ H ↔
      (((∀ p, ¬(π₁ p < j ∧ p ∈ H)) ∧ m ∈ X) ∨
      ∃ i, (i < j ∧ ⟪i, 0⟫ ∈ H) ∧ (∀ i', (i' < j ∧ ⟪i', 0⟫ ∈ H) → i' ≤ i) ∧
        Φ {x | i < j ∧ ⟪i, x + 1⟫ ∈ H} m) := by
    rw [h]
    simp [Θ, hb]
  refine ⟨{p | ⟪π₁ p, π₂ p + 1⟫ ∈ H}, RCA₀.setOf_mem, ?_, fun i ↦ ?_⟩
  · ext m
    rw [mem_column, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair, hs]
    simp
  · ext m
    rw [mem_column, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair, hs, Set.mem_ofPred_eq]
    simp only [h0, and_true]
    have hno : ¬∀ p, ¬(π₁ p < i + 1 ∧ p ∈ H) := fun h' ↦ h' ⟪i, 0⟫ ⟨by simp, h0 i⟩
    simp only [hno, false_and, false_or]
    have heq : {x | i < i + 1 ∧ ⟪i, x + 1⟫ ∈ H} = column {p | ⟪π₁ p, π₂ p + 1⟫ ∈ H} i := by
      ext x; simp
    constructor
    · rintro ⟨i', hi', hmax, hΦ'⟩
      obtain rfl : i' = i := le_antisymm (lt_succ_iff_le.1 hi') (hmax i (lt_add_one i))
      rwa [heq] at hΦ'
    · exact fun hΦ' ↦ ⟨i, lt_add_one i, fun i' hi' ↦ lt_succ_iff_le.1 hi', by rwa [heq]⟩

/-- **`ATR₀` implies `ACA₀⁺`** ([Simpson2009], proof of Theorem VIII.1.13): the jump is an
arithmetical operator, so `ATR₀` iterates it. -/
instance (priority := 100) [ATR₀ 𝔐] : ACA₀Plus 𝔐 :=
  ⟨fun _ hX ↦ ATR₀.exists_iterate (Φ := fun Z p ↦ p ∈ jump Z) hX jump_udefinable⟩

/-! ## Finitely many jumps in `ACA₀` -/

/-- `ACA₀` proves the existence of the first `n` jumps for every standard `n`.

Proof: induction on `n` outside the model. Each step adds the jump of the last column, which exists
by `ACA`. -/
theorem ACA₀.exists_isJumpSeq_natCast [ACA₀ 𝔐] {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (n : ℕ) :
    ∃ Y ∈ 𝔐.sets, IsJumpSeq (n : 𝔐.N) X Y := by
  induction n with
  | zero => exact ⟨{p | π₂ p ∈ X}, RCA₀.setOf_mem, by ext; simp, by simp⟩
  | succ n ih =>
    obtain ⟨Y, hY, h0, hJ⟩ := ih
    have hj : jump (column Y n) ∈ 𝔐.sets :=
      RCA₀.aca_iff_jump_mem.1 ((aca₀_iff 𝔐).1 inferInstance).2 _ (RCA₀.column_mem hY n)
    -- replace all columns of `Y` after column `n` by the jump of column `n`
    let Z : Set 𝔐.N := {p | (π₁ p ≤ n ∧ p ∈ Y) ∨ (n < π₁ p ∧ π₂ p ∈ jump (column Y n))}
    have hle {i : 𝔐.N} (hi : i ≤ n) : column Z i = column Y i := by
      ext x; simp [Z, hi, not_lt.2 hi]
    refine ⟨Z, RCA₀.setOf_mem, by rw [hle (by simp), h0], fun i hi ↦ ?_⟩
    have hi : i ≤ n := lt_succ_iff_le.1 (by simpa using hi)
    rw [hle hi]
    rcases hi.eq_or_lt with rfl | hi
    · ext x; simp [Z]
    · rw [hle (succ_le_iff_lt.2 hi), hJ i hi]

/-! ## Post's theorem -/

namespace Model

section Post

variable [RCA₀ 𝔐] {k : ℕ}

/-- A `Σ⁰₁` family `Θ X v` without set parameters is, for all sets `X` of the model, the same column
`e` of `X′`, when the arguments `v` are coded by one number `tup v`. -/
lemma exists_tup_mem_jump {Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hΘ : (𝔐.withSets ∅).UDefinable (𝚺⁰ 1) Θ) :
    ∃ e, ∀ X ∈ 𝔐.sets, ∀ v, Θ X v ↔ ⟪e, tup v⟫ ∈ jump X := by
  obtain ⟨e, he⟩ := RCA₀.exists_index (𝔐 := 𝔐) (Θ := fun X n ↦ Θ X fun i ↦ untup i n)
    (DefinableFamily.compFn (𝔐 := 𝔐.withSets ∅) one_pos hΘ fun i ↦
      DefinableFn.untup (𝔐 := 𝔐.withSets ∅) i (.var 0))
  refine ⟨e, fun X hX v ↦ ?_⟩
  rw [pair_mem_jump, ← he X hX]
  simp only [untup_tup]

/-- `Θ X` is `Δ⁰₁` in the `q`-th jump of `X`, uniformly in `X`: two `Σ⁰₁` families `Φ` and `Φ'`
without set parameters, the same for all `X`, define `Θ X` and its complement from `X⁽𝑞⁾`. The jump
`X⁽𝑞⁾` is column `q` of any set `Y` of the model that contains the first `q` jumps of `X`. -/
def JumpReducible (Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop) (q : ℕ) : Prop :=
  ∃ Φ Φ' : Set 𝔐.N → (Fin k → 𝔐.N) → Prop,
    (𝔐.withSets ∅).UDefinable (𝚺⁰ 1) Φ ∧ (𝔐.withSets ∅).UDefinable (𝚺⁰ 1) Φ' ∧
    ∀ {X Y : Set 𝔐.N}, Y ∈ 𝔐.sets → IsJumpSeq (q : 𝔐.N) X Y → ∀ v,
      (Θ X v ↔ Φ (column Y q) v) ∧ (¬Θ X v ↔ Φ' (column Y q) v)

namespace JumpReducible

variable {Θ Θ' : Set 𝔐.N → (Fin k → 𝔐.N) → Prop} {q : ℕ}

/-- If `Θ X` is `Σ⁰₁` in `X⁽𝑞⁾`, then it is a column of `X⁽𝑞⁺¹⁾`, hence `Δ⁰₁` in `X⁽𝑞⁺¹⁾`. -/
private lemma of_sigma {Φ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hΦ : (𝔐.withSets ∅).UDefinable (𝚺⁰ 1) Φ)
    (h : ∀ {X Y : Set 𝔐.N}, Y ∈ 𝔐.sets → IsJumpSeq (q : 𝔐.N) X Y → ∀ v,
      (Θ X v ↔ Φ (column Y q) v)) : JumpReducible Θ (q + 1) := by
  obtain ⟨e, he⟩ := exists_tup_mem_jump hΦ
  have hd : DefinableFn (𝔐 := 𝔐.withSets ∅) fun v : Fin k → 𝔐.N ↦ ⟪e, tup v⟫ :=
    (DefinableFn.const (𝔐 := 𝔐.withSets ∅) e).pair (DefinableFn.tup fun i ↦ .var i)
  refine ⟨fun Z v ↦ ⟪e, tup v⟫ ∈ Z, fun Z v ↦ ⟪e, tup v⟫ ∉ Z,
    .memVar_fn (𝔐 := 𝔐.withSets ∅) 0 (by simp) hd,
    .not_sigma (𝔐 := 𝔐.withSets ∅) (.memVar_fn (𝔐 := 𝔐.withSets ∅) 0 (by simp) hd),
    fun {X Y} hY hJ v ↦ ?_⟩
  have : Θ X v ↔ ⟪e, tup v⟫ ∈ column Y ((q + 1 : ℕ) : 𝔐.N) := by
    rw [h hY (hJ.mono (by simp)), Nat.cast_succ, hJ.2 _ (by simp)]
    exact he _ (RCA₀.column_mem hY _) v
  exact ⟨this, this.not⟩

/-- The number `q` can be increased. -/
private lemma mono {q' : ℕ} (h : JumpReducible Θ q) (hq : q ≤ q') : JumpReducible Θ q' :=
  Nat.le_induction h (fun _ _ ⟨_, _, hΦ, _, h⟩ ↦ of_sigma hΦ fun hY hJ v ↦ (h hY hJ v).1) q' hq

/-- Negation keeps `q`: it exchanges the two `Σ⁰₁` families. -/
private lemma not (h : JumpReducible Θ q) : JumpReducible (fun X v ↦ ¬Θ X v) q :=
  let ⟨Φ, Φ', hΦ, hΦ', h⟩ := h
  ⟨Φ', Φ, hΦ', hΦ, fun hY hJ v ↦ ⟨(h hY hJ v).2, not_not.trans (h hY hJ v).1⟩⟩

/-- Conjunction keeps `q`. -/
private lemma and (h : JumpReducible Θ q) (h' : JumpReducible Θ' q) :
    JumpReducible (fun X v ↦ Θ X v ∧ Θ' X v) q :=
  let ⟨Φ, Φ', hΦ, hΦ', h⟩ := h
  let ⟨Ψ, Ψ', hΨ, hΨ', h'⟩ := h'
  ⟨fun X v ↦ Φ X v ∧ Ψ X v, fun X v ↦ Φ' X v ∨ Ψ' X v,
    hΦ.and (𝔐 := 𝔐.withSets ∅) hΨ, hΦ'.or (𝔐 := 𝔐.withSets ∅) hΨ', fun hY hJ v ↦
    ⟨and_congr (h hY hJ v).1 (h' hY hJ v).1,
      not_and_or.trans (or_congr (h hY hJ v).2 (h' hY hJ v).2)⟩⟩

/-- A number quantifier costs one jump: `∃ x, Θ X (x, v)` is `Σ⁰₁` in `X⁽𝑞⁾`, hence `Δ⁰₁` in
`X⁽𝑞⁺¹⁾`. -/
private lemma exs {Θ : Set 𝔐.N → (Fin (k + 1) → 𝔐.N) → Prop} (h : JumpReducible Θ q) :
    JumpReducible (fun X v ↦ ∃ x, Θ X (x :> v)) (q + 1) := by
  obtain ⟨Φ, _, hΦ, _, h⟩ := h
  refine of_sigma (Φ := fun X v ↦ ∃ x, Φ X (x :> v)) ?_ fun hY hJ v ↦
    exists_congr fun x ↦ (h hY hJ _).1
  refine DefinableFamily.exs (𝔐 := 𝔐.withSets ∅) one_pos (P' := fun V x v ↦ Φ (V 0) (x :> v))
    (hΦ.of_iff fun V w ↦ iff_of_eq (congrArg _ (funext fun i ↦ ?_)))
  cases i using Fin.cases <;> rfl

/-- `JumpReducible` respects equivalence of families. -/
private lemma of_iff (h : JumpReducible Θ q) (e : ∀ X v, Θ X v ↔ Θ' X v) : JumpReducible Θ' q :=
  (funext₂ fun X v ↦ propext (e X v) : Θ = Θ') ▸ h

/-- A family that is `Δ⁰₁` in `X` needs no jump. -/
private lemma of_delta (h : (𝔐.withSets ∅).UDefinable (𝚺⁰ 1) Θ)
    (h' : (𝔐.withSets ∅).UDefinable (𝚷⁰ 1) Θ) : JumpReducible Θ 0 :=
  ⟨_, fun X v ↦ ¬Θ X v, h, .not_sigma (𝔐 := 𝔐.withSets ∅) h', fun hY hJ v ↦ by simp [hJ.1]⟩

/-- The conjunction of two families needs the larger of the two numbers `q`. -/
private lemma exists_and (h : ∃ q, JumpReducible Θ q) (h' : ∃ q, JumpReducible Θ' q) :
    ∃ q, JumpReducible (fun X v ↦ Θ X v ∧ Θ' X v) q :=
  let ⟨q, h⟩ := h
  let ⟨q', h'⟩ := h'
  ⟨max q q', (h.mono (le_max_left ..)).and (h'.mono (le_max_right ..))⟩

end JumpReducible

/-- The induction on the formula for `exists_jumpReducible`: an atomic formula is `Δ⁰₁` in `X`
itself, conjunction and disjunction need the larger of two numbers `q`, and a quantifier adds one
jump. -/
private lemma exists_jumpReducible_srealize {φ : (𝔐.withSets ∅).SFormula 1 k} (hφ : IsArith φ) :
    ∃ q, JumpReducible (𝔐 := 𝔐) (fun X v ↦ (𝔐.withSets ∅).SRealize φ ![X] v) q := by
  have atom {k : ℕ} {φ : (𝔐.withSets ∅).SFormula 1 k} (hφ : IsBounded φ) :
      ∃ q, JumpReducible (𝔐 := 𝔐) (fun X v ↦ (𝔐.withSets ∅).SRealize φ ![X] v) q :=
    have this (Γ : Polarity) : (𝔐.withSets ∅).UDefinable (.arithHier Γ 1)
        (fun X v ↦ (𝔐.withSets ∅).SRealize φ ![X] v) :=
      ⟨φ, .bounded _ _ hφ, fun V v ↦ by
        rw [show V = ![V 0] from funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl]; rfl⟩
    ⟨0, .of_delta (this _) (this _)⟩
  induction hφ with
  | rel R v => exact atom (.rel R v)
  | nrel R v => exact atom (.nrel R v)
  | bvar => exact atom (.bvar _ _)
  | nbvar => exact atom (.nbvar _ _)
  | fvar => exact atom (.fvar _ _)
  | nfvar => exact atom (.nfvar _ _)
  | verum => exact atom .verum
  | falsum => exact atom .falsum
  | and _ _ _ _ ih₁ ih₂ =>
    obtain ⟨q, h⟩ := JumpReducible.exists_and ih₁ ih₂
    exact ⟨q, h.of_iff fun _ _ ↦ (srealize_and (𝔐 := 𝔐.withSets ∅)).symm⟩
  | or _ _ _ _ ih₁ ih₂ =>
    obtain ⟨q, h⟩ := JumpReducible.exists_and (ih₁.imp fun _ h ↦ h.not) (ih₂.imp fun _ h ↦ h.not)
    exact ⟨q, h.not.of_iff fun _ _ ↦ by rw [srealize_or (𝔐 := 𝔐.withSets ∅)]; tauto⟩
  | all₁ _ _ ih =>
    obtain ⟨q, h⟩ := ih
    refine ⟨q + 1, (JumpReducible.exs h.not).not.of_iff fun _ _ ↦ ?_⟩
    rw [srealize_all (𝔐 := 𝔐.withSets ∅)]
    push Not
    rfl
  | exs₁ _ _ ih =>
    obtain ⟨q, h⟩ := ih
    exact ⟨q + 1, h.exs.of_iff fun _ _ ↦ (srealize_exs (𝔐 := 𝔐.withSets ∅)).symm⟩

/-- **Post's theorem**, in a qualitative and uniform form (compare [Simpson2009], Sublemma
VIII.3.11): for an arithmetical family `Θ X v` without set parameters there is a standard `q` such
that `Θ X` is `Δ⁰₁` in `X⁽𝑞⁾`, uniformly in `X`. -/
theorem exists_jumpReducible {Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hΘ : (𝔐.withSets ∅).UDefinable .arith Θ) : ∃ q, JumpReducible Θ q := by
  obtain ⟨φ, hφ, hΘ⟩ := hΘ
  obtain ⟨q, h⟩ := exists_jumpReducible_srealize (𝔐 := 𝔐) hφ
  exact ⟨q, h.of_iff fun X v ↦ (hΘ ![X] v).symm⟩

end Post

end Model

namespace RCA₀

variable [RCA₀ 𝔐] {X Z : Set 𝔐.N}

/-- **Post's theorem** for sets: a set `Z` that is arithmetical in `X` is Turing reducible to a
standard jump `X⁽𝑞⁾`, where `q` depends only on `Z` and `X`, not on the set `Y` that contains the
jumps. -/
theorem exists_turingLE_column_of_arith (h : (𝔐.withSets {X}).DefinablePred .arith (· ∈ Z)) :
    ∃ q : ℕ, ∀ Y ∈ 𝔐.sets, IsJumpSeq (q : 𝔐.N) X Y → TuringLE Z (column Y q) := by
  obtain ⟨φ, hφ, h⟩ := h
  obtain ⟨s, hs⟩ := hφ.exists_isArithHier
  obtain ⟨Θ, hΘ, hZ⟩ := exists_udefinable_of_withSets_singleton (𝔐 := 𝔐) (Γ := 𝚺) ⟨φ, hs, h⟩
  obtain ⟨q, Φ, Φ', hΦ, hΦ', hq⟩ := exists_jumpReducible hΘ.arith_of_arithHier
  have hidx {Φ : Set 𝔐.N → (Fin 1 → 𝔐.N) → Prop} (hΦ : (𝔐.withSets ∅).UDefinable (𝚺⁰ 1) Φ) :
      ∃ e, ∀ W ∈ 𝔐.sets, ∀ n, Φ W ![n] ↔ Sigma01Satisfied W e n :=
    exists_index (Θ := fun W n ↦ Φ W ![n]) (hΦ.of_iff fun V v ↦
      iff_of_eq (congrArg _ (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)))
  obtain ⟨e₁, h₁⟩ := hidx hΦ
  obtain ⟨e₀, h₀⟩ := hidx hΦ'
  refine ⟨q, fun Y hY hJ ↦ ?_⟩
  have hc := RCA₀.column_mem hY (q : 𝔐.N)
  refine (turingLE_iff hc).2 ⟨e₀, e₁, fun n ↦ ?_⟩
  rw [← h₁ _ hc, ← h₀ _ hc]
  exact ⟨(hZ ![n]).trans (hq hY hJ ![n]).1, (hZ ![n]).not.trans (hq hY hJ ![n]).2⟩

/-- A set `Y` of the model whose columns include all standard jumps of `X` is not arithmetical in
`X`.

Proof: otherwise `Y ≤_T X⁽𝑞⁾` for some standard `q` by Post's theorem. The jump `X⁽𝑞⁺¹⁾` is a column
of `Y`, so `X⁽𝑞⁺¹⁾ ≤_T X⁽𝑞⁾`, against
[`RCA₀.not_jump_turingLE`](##ReverseMath.RCA₀.not_jump_turingLE). -/
theorem not_arith_of_isJumpSeq {Y : Set 𝔐.N} (hY : Y ∈ 𝔐.sets)
    (hJ : ∀ q : ℕ, IsJumpSeq (q : 𝔐.N) X Y) :
    ¬(𝔐.withSets {X}).DefinablePred .arith (· ∈ Y) := by
  intro h
  obtain ⟨q, hq⟩ := exists_turingLE_column_of_arith h
  have hc := RCA₀.column_mem hY (q : 𝔐.N)
  refine not_jump_turingLE hc ?_
  rw [← (hJ (q + 1)).2 q (by simp)]
  exact turingLE_trans hc (column_turingLE Y _) (hq Y hY (hJ q))

end RCA₀

end ReverseMath
