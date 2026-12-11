module

public import ReverseMath.Principles.IteratedJump

/-!
# Iterating arithmetical operators in `ACA₀′` and `ACA₀⁺`

The axioms of `ACA₀′` and `ACA₀⁺` ([`ACA₀Prime`](##ReverseMath.ACA₀Prime),
[`ACA₀Plus`](##ReverseMath.ACA₀Plus)) iterate one operator on sets, the Turing jump. This file
proves that the two systems then iterate every arithmetical operator `Φ`: for every set `X`, the
sequence `X, Φ(X), Φ(Φ(X)), …` exists as the columns of one set, up to any number `n` of the model
in `ACA₀′`, and along all numbers of the model in `ACA₀⁺`. In particular they also iterate the jump
defined from any other universal `Σ⁰₁` formula.

For `ACA₀′` this is [Hirschfeldt2014], Exercise 6.26, extended to operators that may also use
parameters and the number of the step.

The sequence `Y₀ = X, Yᵢ₊₁ = Φ(Yᵢ)` cannot be built by induction on `i`, because "there is a set
that contains `Y₀, …, Yᵢ`" is not arithmetical. The proof instead finds all `Yᵢ` at once inside the
jumps of `X`. A set that is `Σ⁰₁` in a set `Z` is given by a number, its *index* `e` for the
universal `Σ⁰₁` formula; let `Wₑ(Z)` be the set with index `e`.

1. **One step costs `q` jumps.** The set `Φ(Wₑ(Z))` is arithmetical in `Z`. By Post's theorem
   ([`Model.exists_jumpReducible`](##ReverseMath.Model.exists_jumpReducible)) there is one standard
   `q` such that `Φ(Wₑ(Z))` is `Δ⁰₁` in `Z⁽𝑞⁾`, uniformly in `Z`, in `e` and in the number `i` of
   the step, on which `Φ` may depend.
2. **The indices are computable.** Suppose that `Yᵢ` is `Σ⁰₁` in the `(q * i)`-th jump of `X`, with
   index `e`. Step 1, with this jump as `Z`, shows that `Yᵢ₊₁` is `Σ⁰₁` in the `(q * i + q)`-th
   jump. Its index is an explicit function of `e` and `i`
   ([`RCA₀.exists_index_param`](##ReverseMath.RCA₀.exists_index_param)).
3. **All steps together.** Primitive recursion gives the function `f` such that `f i` is the index
   of `Yᵢ`. Let the set `J` have the jumps of `X` as its columns. Then `n ∈ Yᵢ` iff the universal
   formula with index `f i` holds at `n` and column `q * i` of `J`. This one arithmetical condition
   defines the whole sequence.

These steps are for an operator `Φ` without set parameters. If `Φ` has some, they are first coded in
one set `A` ([`Model.exists_arith_one_parameter`](##ReverseMath.Model.exists_arith_one_parameter)).
Let `A ⊕ Z` be the *join*, the set with even part `A` and odd part `Z`. The proof then iterates the
operator `A ⊕ Z ↦ A ⊕ Φ(Z)`, which needs no parameters, because it reads `A` from its argument and
passes it on to the next step.

## Main results

* `ACA₀Prime.exists_iterate`: in `ACA₀′`, iteration of an arithmetical operator up to a number `n`.
* `ACA₀Plus.exists_iterate`: in `ACA₀⁺`, iteration along all numbers.

## See also

* [`Principles.IteratedJump`](##ReverseMath.Principles.IteratedJump): the systems, and
  `ATR₀.exists_iterate`, the same theorem for `ATR₀`.

## References

* [Hirschfeldt2014]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

variable {𝔐 : Model.{u}} {k : ℕ}

namespace Model

/-! ## The two halves of a join

The sets `A` and `Z` can be read off from the join `A ⊕ Z` without set parameters. -/

/-- The left half `A` of a join `A ⊕ Z` is arithmetical in the join. -/
private lemma left_udefinable :
    𝔐.UDefinablePred .arith fun Z x ↦ x ∈ {y : 𝔐.N | y + y ∈ Z} := by
  simp only [Set.mem_ofPred_eq]
  rm_definability

/-- The right half `Z` of a join `A ⊕ Z` is arithmetical in the join. -/
private lemma right_udefinable :
    𝔐.UDefinablePred .arith fun Z x ↦ x ∈ {y : 𝔐.N | y + y + 1 ∈ Z} := by
  simp only [Set.mem_ofPred_eq]
  rm_definability

end Model

/-! ## Iteration -/

open Model

/-- The iteration theorem for an operator `Φ` without set parameters, from a set `J` whose columns
are jumps of `X`: there is a standard `q` such that the first `i` iterates of `Φ` need only the
first `q * i` jumps. The module docstring explains the proof. -/
private lemma exists_iterate_lightface [ACA₀ 𝔐] {Φ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hΦ : (𝔐.withSets ∅).UDefinable .arith (k := 2) fun Z v ↦ Φ Z (v 0) (v 1)) :
    ∃ q : ℕ, ∀ X, ∀ J ∈ 𝔐.sets, column J 0 = X → ∃ Y ∈ 𝔐.sets, column Y 0 = X ∧
      ∀ i, IsJumpSeq ((q : 𝔐.N) * (i + 1)) X J →
        column Y (i + 1) = {m | Φ (column Y i) i m} := by
  have hSat := sigma01Satisfied_definableFamily (𝔐 := 𝔐.withSets ∅)
  -- one step: `Φ W i m`, where `W` is the set with index `e` relative to `Z`, is arithmetical in
  -- `Z`, with `e, i, m` as number variables
  have hΘ : (𝔐.withSets ∅).UDefinable .arith (k := 3) fun Z v ↦
      Φ {x | Sigma01Satisfied Z (v 0) x} (v 1) (v 2) := by
    refine DefinableFamily.comp_family (𝔐 := 𝔐.withSets ∅) (Θ := fun V v ↦ Φ (V 0) (v 0) (v 1)) hΦ
      (F := fun _ V v ↦ {x | Sigma01Satisfied (V 0) (v 0) x}) (fun _ ↦ ?_)
      (t := ![fun v ↦ v 1, fun v ↦ v 2]) (Fin.forall_fin_two.2 ⟨.var 1, .var 2⟩)
    exact (DefinableFamily.comp_var (𝔐 := 𝔐.withSets ∅) hSat ![1, 0]).arith_of_arithHier
  -- by Post's theorem the step is `Σ⁰₁` in the `q`-th jump of `Z`; its index is `⟪c, ⟪e, i⟫ ∷ w⟫`
  obtain ⟨q, Ψ, _, hΨ, _, hq⟩ := exists_jumpReducible hΘ
  obtain ⟨c, w, hcw⟩ := RCA₀.exists_index_param (Θ := fun Z u m ↦ Ψ Z ![π₁ u, π₂ u, m])
    ((DefinableFamily.compFn (𝔐 := 𝔐.withSets ∅) one_pos hΨ
      (t := ![fun v ↦ π₁ (v 0), fun v ↦ π₂ (v 0), fun v ↦ v 1])
      (Fin.forall_fin_succ.2 ⟨.pi₁ (.var 0), Fin.forall_fin_two.2 ⟨.pi₂ (.var 0), .var 1⟩⟩)).of_iff
      fun V v ↦ iff_of_eq (congrArg _ (funext fun i ↦ match i with | 0 | 1 | 2 => rfl)))
  obtain ⟨e₀, he₀⟩ := RCA₀.exists_index (𝔐 := 𝔐) (Θ := fun Z n ↦ n ∈ Z)
    (.memVar_fn (𝔐 := 𝔐.withSets ∅) 0 (by simp) (.var 0))
  -- `f i` is the index of the `i`-th iterate, by primitive recursion
  have hadj := adjoin_definableFn (𝔐 := 𝔐)
  obtain ⟨f, hf, hf0, hfs⟩ := RCA₀.primrec e₀ (g := fun i e ↦ ⟪c, ⟪e, i⟫ ∷ w⟫)
  have hfd := DefinableFn.of_mem_funs hf
  refine ⟨q, fun X J hJ h0 ↦ ?_⟩
  have hcol (i : 𝔐.N) : column J i ∈ 𝔐.sets := RCA₀.column_mem hJ i
  have hS := sigma01Satisfied_definableFamily (𝔐 := 𝔐)
  refine ⟨{p | Sigma01Satisfied (column J (q * π₁ p)) (f (π₁ p)) (π₂ p)}, ACA₀.setOf_mem,
    ?_, fun i hJs ↦ ?_⟩
  · ext x
    simp [hf0, ← he₀ _ (hcol 0), ← h0]
  · ext m
    have h1 : (q : 𝔐.N) * i + q ≤ q * (i + 1) := (mul_add_one _ _).ge
    have h2 := (hq (X := column J (q * i)) (Y := {p | ⟪q * i + π₁ p, π₂ p⟫ ∈ J}) RCA₀.setOf_mem
      (hJs.shift h1) ![f i, i, m]).1
    have h3 : column {p | ⟪(q : 𝔐.N) * i + π₁ p, π₂ p⟫ ∈ J} (q : 𝔐.N) =
        column J ((q : 𝔐.N) * (i + 1)) := by
      ext; simp [mul_add_one]
    rw [h3] at h2
    simp only [mem_column, Set.mem_ofPred_eq, pi₁_pair, pi₂_pair, hfs]
    rw [← hcw _ (hcol _), pi₁_pair, pi₂_pair, ← h2]
    simp [column]
    rfl

/-- If `Ξ` is arithmetical, then so is the operator `W ↦ A ⊕ {x | Ξ W i x}`, where `W = A ⊕ Z`. -/
private lemma join_udefinable {Ξ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hΞ : 𝔐.UDefinable .arith (k := 2) fun W v ↦ Ξ W (v 0) (v 1)) :
    𝔐.UDefinable .arith (k := 2) fun W v ↦
      v 1 ∈ RCA₀.join {x | x + x ∈ W} {x | Ξ W (v 0) x} := by
  simp only [RCA₀.join, Set.mem_ofPred_eq]
  rm_definability

/-- The iteration theorem for an operator `Φ` with set parameters, from a set `J` whose columns are
jumps of `A ⊕ X`, where the set `A` codes the parameters of `Φ`.

Proof: one set parameter `A` suffices for `Φ` (`Model.exists_arith_one_parameter`). The operator
`A ⊕ Z ↦ A ⊕ Φ(Z)` has no set parameters. Its iterates from `A ⊕ X` are the sets `A ⊕ Yᵢ`, where the
`Yᵢ` are the iterates of `Φ` from `X`. -/
private lemma exists_iterate_of_jumps [ACA₀ 𝔐] {Φ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop}
    (hΦ : 𝔐.UDefinable .arith (k := 2) fun Z v ↦ Φ Z (v 0) (v 1)) :
    ∃ q : ℕ, ∃ A ∈ 𝔐.sets, ∀ X, ∀ J ∈ 𝔐.sets, column J 0 = RCA₀.join A X →
      ∃ Y ∈ 𝔐.sets, column Y 0 = X ∧ ∀ i, IsJumpSeq ((q : 𝔐.N) * (i + 1)) (RCA₀.join A X) J →
        column Y (i + 1) = {m | Φ (column Y i) i m} := by
  obtain ⟨A, hA, Θ, hΘ, hΦΘ⟩ := exists_arith_one_parameter hΦ
  let L (W : Set 𝔐.N) : Set 𝔐.N := {x | x + x ∈ W}
  let R (W : Set 𝔐.N) : Set 𝔐.N := {x | x + x + 1 ∈ W}
  let Ξ (W : Set 𝔐.N) (i x : 𝔐.N) : Prop := Θ ![L W, R W] ![i, x]
  have hΞ : (𝔐.withSets ∅).UDefinable .arith (k := 2) fun W v ↦ Ξ W (v 0) (v 1) := by
    have hv (v : Fin 2 → 𝔐.N) : ![v 0, v 1] = v := funext fun i ↦ match i with | 0 | 1 => rfl
    simp only [Ξ, hv]
    refine DefinableFamily.comp_family (𝔐 := 𝔐.withSets ∅) hΘ (p := 2) (m := 1)
      (F := fun i V _ ↦ ![L (V 0), R (V 0)] i) (t := fun i v ↦ v i) (fun i ↦ ?_) fun i ↦ .var i
    match i with
    | 0 => exact left_udefinable.comp_var (𝔐 := 𝔐.withSets ∅) (fun _ ↦ (0 : Fin 3))
    | 1 => exact right_udefinable.comp_var (𝔐 := 𝔐.withSets ∅) (fun _ ↦ (0 : Fin 3))
  obtain ⟨q, hq⟩ := exists_iterate_lightface (𝔐 := 𝔐)
    (Φ := fun W i m ↦ m ∈ RCA₀.join (L W) {x | Ξ W i x})
    (join_udefinable (𝔐 := 𝔐.withSets ∅) hΞ)
  refine ⟨q, A, hA, fun X J hJ h0 ↦ ?_⟩
  obtain ⟨C, hC, hC0, hCs⟩ := hq _ J hJ h0
  refine ⟨{p | ⟪π₁ p, π₂ p + π₂ p + 1⟫ ∈ C}, RCA₀.setOf_mem, ?_, fun i hi ↦ ?_⟩
  · ext x
    rw [← RCA₀.double_add_one_mem_join (X := A) (Y := X), ← hC0]
    simp
  -- the left half of every column up to `i` is `A`
  have hL : ∀ j, j ≤ i → ∀ x, ⟪j, x + x⟫ ∈ C ↔ x ∈ A := by
    refine ACA₀.induction (P := fun j ↦ j ≤ i → ∀ x, ⟪j, x + x⟫ ∈ C ↔ x ∈ A) ?_ fun j ih hj x ↦ ?_
    · intro _ x
      rw [← mem_column, hC0, RCA₀.double_mem_join]
    · have hj' : j ≤ i := (lt_add_one j).le.trans hj
      rw [← mem_column, hCs j (hi.mono (mul_le_mul_of_nonneg_left (by gcongr) (by simp))),
        Set.mem_ofPred_eq, RCA₀.double_mem_join]
      exact ih hj' x
  have hcol : column {p | ⟪π₁ p, π₂ p + π₂ p + 1⟫ ∈ C} i = R (column C i) := by ext; simp [R]
  have hLA : L (column C i) = A := by ext x; simpa [L] using hL i le_rfl x
  ext m
  rw [hcol]
  refine Iff.trans ?_ (hΦΘ (R (column C i)) ![i, m]).symm
  rw [← hLA]
  have : m + m + 1 ∈ column C (i + 1) ↔ Ξ (column C i) i m := by
    rw [hCs i hi, Set.mem_ofPred_eq, RCA₀.double_add_one_mem_join]
    rfl
  simpa using this

/-- **Iteration in `ACA₀′`** (compare [Hirschfeldt2014], Exercise 6.26): for every arithmetical
operator `Φ`, every set `X` and every number `n` of the model there is a set `Y` with column `0`
equal to `X` and column `i + 1` equal to `{m | Φ Yᵢ i m}`, where `Yᵢ` is column `i`, for `i < n`.
The operator may use parameters and the number `i` of the step. -/
theorem ACA₀Prime.exists_iterate [ACA₀Prime 𝔐] {Φ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop} {X : Set 𝔐.N}
    (hX : X ∈ 𝔐.sets) (n : 𝔐.N)
    (hΦ : 𝔐.UDefinable .arith (k := 2) fun Z v ↦ Φ Z (v 0) (v 1) := by rm_definability) :
    ∃ Y ∈ 𝔐.sets, column Y 0 = X ∧ ∀ i < n, column Y (i + 1) = {m | Φ (column Y i) i m} := by
  obtain ⟨q, A, hA, h⟩ := exists_iterate_of_jumps hΦ
  obtain ⟨J, hJ, hJs⟩ :=
    ACA₀Prime.exists_isJumpSeq _ (RCA₀.join_mem hA hX) ((q : 𝔐.N) * n)
  obtain ⟨Y, hY, h0, hs⟩ := h X J hJ hJs.1
  exact ⟨Y, hY, h0, fun i hi ↦ hs i (hJs.mono
    (mul_le_mul_of_nonneg_left (succ_le_iff_lt.2 hi) (by simp)))⟩

/-- **Iteration in `ACA₀⁺`**: for every arithmetical operator `Φ` and every set `X` there is a set
`Y` with column `0` equal to `X` and column `i + 1` equal to `{m | Φ Yᵢ i m}`, where `Yᵢ` is column
`i`, for every number `i` of the model. The operator may use parameters and the number `i` of the
step. -/
theorem ACA₀Plus.exists_iterate [ACA₀Plus 𝔐] {Φ : Set 𝔐.N → 𝔐.N → 𝔐.N → Prop} {X : Set 𝔐.N}
    (hX : X ∈ 𝔐.sets)
    (hΦ : 𝔐.UDefinable .arith (k := 2) fun Z v ↦ Φ Z (v 0) (v 1) := by rm_definability) :
    ∃ Y ∈ 𝔐.sets, column Y 0 = X ∧ ∀ i, column Y (i + 1) = {m | Φ (column Y i) i m} := by
  obtain ⟨q, A, hA, h⟩ := exists_iterate_of_jumps hΦ
  obtain ⟨J, hJ, hJs⟩ := ACA₀Plus.exists_isOmegaJump _ (RCA₀.join_mem hA hX)
  obtain ⟨Y, hY, h0, hs⟩ := h X J hJ hJs.1
  exact ⟨Y, hY, h0, fun i ↦ hs i (hJs.isJumpSeq _)⟩

end ReverseMath
