module

public import ReverseMath.Model.Analytical
public import ReverseMath.Principles.ArithIteration
public import ReverseMath.Principles.KleeneBrouwer

/-!
# The `Σ¹₁` normal form

A `Σ¹₁` formula says that there is a set with a given arithmetical property. Over
[`ACA₀`](##ReverseMath.ACA₀), every such formula says that a tree has a path: for a `Σ¹₁` formula
`Φ(X, n)` there is one set `A` that codes a tree `T_A(X)ₙ` of finite sequences for every set `X` and
number `n`, such that `Φ(X, n)` holds iff `T_A(X)ₙ` has a path ([Simpson2009], Lemma V.1.4 and
Theorem V.1.7′). This file proves the normal form and draws two consequences:

* **Linear orderings.** A tree has no path iff its Kleene–Brouwer ordering is a well-ordering
  ([`Principles.KleeneBrouwer`](##ReverseMath.Principles.KleeneBrouwer)). So a `Σ¹₁` formula says
  that a linear ordering is not a well-ordering.
* **Well-orderings are not `Σ¹₁`.** By diagonalization, no `Σ¹₁` formula says "`X` is a
  well-ordering" ([Simpson2009], Theorem V.1.9).

## Main definitions

* `Model.sectionTree A X n`: the tree `T_A(X)ₙ` of the code `A` at the set `X` and the number `n`.
* `Model.pathSet f`: the set `Y` that a path `f` through `T_A(X)ₙ` describes.

## Main results

* `ACA₀.exists_sectionTree`: the `Σ¹₁` normal form.
* `ACA₀.exists_sectionTree_of_arith`: the normal form of `∃ Y, Θ(Y, X, n)` for an arithmetical `Θ`.
  A path gives a solution `Y`, and one code `A` serves all families of sets that satisfy `ACA₀` and
  contain the parameters. So it compares the truth of the formula in a model and in a submodel.
* `ACA₀.exists_lo_iff_not_wo`: for a `Σ¹₁` predicate of numbers there is a sequence of linear
  orderings `Lₙ` such that the predicate holds at `n` iff `Lₙ` is not a well-ordering.
* `ACA₀.not_sigma11_wo`: no `Σ¹₁` formula defines the well-orderings.
* `Model.exists_one_set_quantifier`, `Model.DefinableFamily.exists_one_set_quantifier`: a `Σ¹₁`
  formula is equivalent to one with a single set quantifier, in front of an arithmetical formula.

## Implementation notes

**The trees.** A sequence `t` is in `T_A(X)ₙ` iff `⟪n, ⟪s, t'⟫⟫ ∈ A` for every initial segment `t'`
of `t`, where `s` is the initial segment of `X` of the same length as `t'`. This is a tree for every
set `A`. A function `f` is a path through it iff `⟪n, ⟪X[m], f[m]⟫⟫ ∈ A` for every `m`, where `X[m]`
and `f[m]` are the initial segments of length `m`. So the normal form asks for functions `h` such
that `Φ(X, n)` holds iff some `h` exists, and such that an arithmetical condition on the finite
initial segments of `h` and `X` recognizes these `h`.

**From the formula to a jump.** Simpson brings the formula into the form `∃ f ∀ m, θ(X[m], f[m])` by
replacing the number quantifiers of a prenex formula with Skolem functions. The proof here uses the
Turing jump. Write `Φ(X, n)` as `∃ Y, Θ(Y, X, n)` with `Θ` arithmetical. By Post's theorem
([`exists_jumpReducible`](##ReverseMath.Model.exists_jumpReducible)) there are numbers `e`, `r` and
a set parameter `P` such that `Θ(Y, X, n)` holds iff `⟪e, n⟫` is in the `r`-th jump `Z⁽ʳ⁾` of
`Z = P ⊕ (Y ⊕ X)`.

**What `h` records.** The function `h` describes `Z = Z⁽⁰⁾` and its jumps `Z⁽¹⁾, …, Z⁽ʳ⁾`.
Membership in a jump has finite evidence: `p ∈ Z⁽ⁱ⁺¹⁾` iff some initial segment `a` of `Z⁽ⁱ⁾` and
some number `y` witness it. The function `h` stores this evidence:

* `h⟪0, p⟫ ≠ 0` iff `p ∈ Z`. The parts `P` and `X` of `Z` are given, and the part `Y` is free.
* `h⟪i + 1, p⟫ = ⟪a, y⟫ + 1` for such a witness `⟪a, y⟫` if `p ∈ Z⁽ⁱ⁺¹⁾`.
* `h⟪i + 1, p⟫ = 0` if `p ∉ Z⁽ⁱ⁺¹⁾`.
* `h⟪r, ⟪e, n⟫⟫ ≠ 0`, which says that `Θ(Y, X, n)` holds.

**Why finite initial segments suffice.** If `h` violates one of these conditions, a finite initial
segment of `h` (and of `X`) shows it. For example, let `p ∈ Z⁽¹⁾` say that `Z` is not empty, where
the witnesses are the initial segments `a` of `Z` with an entry `1`, and `y` is arbitrary.

* The claim `h⟪1, p⟫ = 0`, "`Z` is empty", is refuted by a single `m` with `h⟪0, m⟫ ≠ 0`.
* The claim `h⟪1, p⟫ = ⟪a, y⟫ + 1` with `a = ⟨0, 0, 1⟩` says `0 ∉ Z`, `1 ∉ Z` and `2 ∈ Z`. If it is
  wrong, one of the values `h⟪0, 0⟫`, `h⟪0, 1⟫`, `h⟪0, 2⟫` refutes it.

Without the witness this fails. If `h` recorded only "`Z` is not empty" and `Z` were empty, no
finite initial segment of `h` would refute the claim, because an element of `Z` could still follow.

So `h` satisfies the conditions iff none of its finite initial segments violates them, and these `h`
are the paths through `T_A(X)ₙ` for the set `A` of all `⟪n, ⟪s, t⟫⟫` such that the segments `s` of
`X` and `t` of `h` show no violation. This set is arithmetical, so it exists in `ACA₀`.

## See also

* [`Principles.KleeneBrouwer`](##ReverseMath.Principles.KleeneBrouwer): `T` has no path iff `KB(T)`
  is a well-ordering.
* [`Principles.ArithIteration`](##ReverseMath.Principles.ArithIteration): Post's theorem for
  formulas with a set variable.
* [`Principles.Pseudohierarchy`](##ReverseMath.Principles.Pseudohierarchy): what follows from
  "`X` is a well-ordering" not being `Σ¹₁`.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Model

/-! ## One set quantifier -/

section OneQuantifier

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

private lemma exists_one_set_quantifier_srealize {Γ : Polarity} {s N k : ℕ} {φ : 𝔐.SFormula N k}
    (hφ : IsAnalHier Γ s φ) (hs : s = 0 ∨ Γ = 𝚺 ∧ s = 1) :
    ∃ Θ : (Fin (N + 1) → Set 𝔐.N) → (Fin k → 𝔐.N) → Prop, 𝔐.DefinableFamily .arith Θ ∧
      ∀ V v, 𝔐.SRealize φ V v ↔ ∃ Y ∈ 𝔐.sets, Θ (Y :> V) v := by
  have harith {N k : ℕ} {φ : 𝔐.SFormula N k} (hφ : IsArith φ) :
      ∃ Θ : (Fin (N + 1) → Set 𝔐.N) → (Fin k → 𝔐.N) → Prop, 𝔐.DefinableFamily .arith Θ ∧
        ∀ V v, 𝔐.SRealize φ V v ↔ ∃ Y ∈ 𝔐.sets, Θ (Y :> V) v :=
    ⟨fun W v ↦ 𝔐.SRealize φ (fun i ↦ W i.succ) v,
      DefinableFamily.comp_sets (c := .arith) (R := 𝔐.SRealize φ) ⟨φ, hφ, fun _ _ ↦ Iff.rfl⟩
        Fin.succ,
      fun V v ↦ by simpa using fun _ ↦ ⟨∅, RCA₀.empty_mem⟩⟩
  induction hφ with
  | arith _ _ h => exact harith h
  | @exs s N k φ _ ih =>
    obtain ⟨Θ, hΘ, h⟩ := ih hs
    -- the two sets `Y` and `X` become the halves of one set
    refine ⟨fun W v ↦ Θ ({x | x + x ∈ W 0} :> {x | x + x + 1 ∈ W 0} :> fun i ↦ W i.succ) v, ?_,
      fun V v ↦ ?_⟩
    · refine DefinableFamily.comp_family hΘ (p := k) (m := N + 1)
        (F := fun i W _ ↦ ({x | x + x ∈ W 0} :> {x | x + x + 1 ∈ W 0} :> fun i ↦ W i.succ :
          Fin (N + 2) → Set 𝔐.N) i) (t := fun i v ↦ v i) (fun i ↦ ?_) fun i ↦ .var i
      refine Fin.cases ?_ (fun i ↦ Fin.cases ?_ (fun i ↦ ?_) i) i
      · change 𝔐.DefinableFamily .arith fun V u ↦ u 0 + u 0 ∈ V 0
        rm_definability
      · change 𝔐.DefinableFamily .arith fun V u ↦ u 0 + u 0 + 1 ∈ V 0
        rm_definability
      · exact .memVar_fn i.succ trivial (.var 0)
    · rw [srealize_exs₂]
      simp only [h]
      constructor
      · rintro ⟨X, hX, Y, hY, hΘ⟩
        refine ⟨RCA₀.join Y X, RCA₀.join_mem hY hX, ?_⟩
        simpa using hΘ
      · rintro ⟨W, hW, hΘ⟩
        exact ⟨{x | x + x + 1 ∈ W}, RCA₀.setOf_mem, {x | x + x ∈ W}, RCA₀.setOf_mem, by
          simpa using hΘ⟩
  | all _ _ => simp at hs
  | @sigma s N k φ hφ _ =>
    obtain rfl : s = 0 := by simpa using hs
    exact ⟨_, ⟨φ, hφ.isArith_of_zero, fun _ _ ↦ Iff.rfl⟩, fun V v ↦ srealize_exs₂⟩
  | pi _ _ => simp at hs
  | @lift Γ Γ' s N k φ hφ _ =>
    obtain rfl : s = 0 := by simp only [Nat.add_eq_right, Nat.add_eq_zero_iff] at hs; omega
    exact harith hφ.isArith_of_zero

/-- **One set quantifier suffices**: a `Σ¹₁` family `Φ V v`, with a list `V` of set variables and a
list `v` of number variables, is `∃ Y, Θ (Y, V) v` for an arithmetical `Θ`. -/
lemma DefinableFamily.exists_one_set_quantifier {N k : ℕ}
    {Φ : (Fin N → Set 𝔐.N) → (Fin k → 𝔐.N) → Prop} (hΦ : 𝔐.DefinableFamily (𝚺¹ 1) Φ) :
    ∃ Θ : (Fin (N + 1) → Set 𝔐.N) → (Fin k → 𝔐.N) → Prop, 𝔐.DefinableFamily .arith Θ ∧
      ∀ V v, Φ V v ↔ ∃ Y ∈ 𝔐.sets, Θ (Y :> V) v := by
  obtain ⟨φ, hφ, hΦ⟩ := hΦ
  obtain ⟨Θ, hΘ, h⟩ := exists_one_set_quantifier_srealize hφ (.inr ⟨rfl, rfl⟩)
  exact ⟨Θ, hΘ, fun V v ↦ (hΦ V v).trans (h _ _)⟩

/-- The case of one set variable and one number variable: a `Σ¹₁` family `Φ X n` is `∃ Y, Θ Y X n`
for an arithmetical `Θ`. Two quantifiers `∃ Y₁ ∃ Y₂` become one, over the set with the halves `Y₁`
and `Y₂`. -/
lemma exists_one_set_quantifier {Φ : Set 𝔐.N → 𝔐.N → Prop} (hΦ : 𝔐.UDefinablePred (𝚺¹ 1) Φ) :
    ∃ Θ : (Fin 2 → Set 𝔐.N) → (Fin 1 → 𝔐.N) → Prop, 𝔐.DefinableFamily .arith Θ ∧
      ∀ X n, Φ X n ↔ ∃ Y ∈ 𝔐.sets, Θ ![Y, X] ![n] := by
  obtain ⟨Θ, hΘ, h⟩ := DefinableFamily.exists_one_set_quantifier hΦ
  exact ⟨Θ, hΘ, fun X n ↦ h ![X] ![n]⟩

end OneQuantifier

/-! ## Arithmetical families and jumps -/

section Jumps

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- The left half `{x | 2x ∈ Z}` of a set. -/
private def lhalf (Z : Set 𝔐.N) : Set 𝔐.N := {x | x + x ∈ Z}

/-- The right half `{x | 2x + 1 ∈ Z}` of a set. -/
private def rhalf (Z : Set 𝔐.N) : Set 𝔐.N := {x | x + x + 1 ∈ Z}

omit [ACA₀ 𝔐] in
private lemma lhalf_udef : 𝔐.UDefinablePred .arith fun Z x ↦ x ∈ lhalf Z := by
  simp only [lhalf, Set.mem_ofPred_eq]
  rm_definability

omit [ACA₀ 𝔐] in
private lemma rhalf_udef : 𝔐.UDefinablePred .arith fun Z x ↦ x ∈ rhalf Z := by
  simp only [rhalf, Set.mem_ofPred_eq]
  rm_definability

omit [ACA₀ 𝔐] in
/-- If `Θ ![X, Y] v` is arithmetical in `X` and `Y`, then `Θ ![Z₀, Z₁] v` is arithmetical in `Z`,
where `Z₀` and `Z₁` are the halves of `Z`. -/
private lemma halves_udef {k : ℕ} {Θ : (Fin 2 → Set 𝔐.N) → (Fin k → 𝔐.N) → Prop}
    (hΘ : 𝔐.DefinableFamily .arith Θ) :
    𝔐.UDefinable .arith fun Z v ↦ Θ ![lhalf Z, rhalf Z] v := by
  refine DefinableFamily.comp_family hΘ (p := k) (m := 1)
    (F := fun i V _ ↦ ![lhalf (V 0), rhalf (V 0)] i) (t := fun i v ↦ v i) (fun i ↦ ?_)
    fun i ↦ .var i
  match i with
  | 0 => exact lhalf_udef.comp_var (fun _ ↦ (0 : Fin (k + 1)))
  | 1 => exact rhalf_udef.comp_var (fun _ ↦ (0 : Fin (k + 1)))

/-- For an arithmetical `Θ(Y, X, n)` there are a set `P` and numbers `e`, `r` such that `Θ(Y, X, n)`
holds iff `⟪e, n⟫` is in the `r`-th jump of `P ⊕ (Y ⊕ X)`. The set `P` holds the set parameters of
`Θ`. By Post's theorem `Θ` is `Σ⁰₁` in some jump, and `e` is an index of this `Σ⁰₁` formula. In the
statement the jumps are the columns of a set `J`, and `Y` and `X` are read off from column `0`. The
set parameters come from a family `𝓢` of sets of the model, and then `P` is in `𝓢` too. -/
private lemma exists_mem_jumpSeq {𝓢 : Set (Set 𝔐.N)} [ACA₀ (𝔐.withSets 𝓢)]
    {Θ : (Fin 2 → Set 𝔐.N) → (Fin 1 → 𝔐.N) → Prop}
    (hΘ : (𝔐.withSets 𝓢).DefinableFamily .arith Θ) :
    ∃ P ∈ 𝓢, ∃ e, ∃ r : ℕ, ∀ J ∈ 𝔐.sets, lhalf (column J 0) = P →
      IsJumpSeq (r : 𝔐.N) (column J 0) J → ∀ n,
        Θ ![lhalf (rhalf (column J 0)), rhalf (rhalf (column J 0))] ![n] ↔
          ⟪(r : 𝔐.N), ⟪e, n⟫⟫ ∈ J := by
  obtain ⟨P, hP, Ξ, hΞ, h⟩ := exists_arith_one_parameter (𝔐 := 𝔐.withSets 𝓢)
    (halves_udef (𝔐 := 𝔐.withSets 𝓢) hΘ)
  obtain ⟨q, Ψ, _, hΨ, _, hq⟩ := exists_jumpReducible (halves_udef (𝔐 := 𝔐.withSets ∅) hΞ)
  obtain ⟨e, he⟩ := RCA₀.exists_index (𝔐 := 𝔐) (Θ := fun Z n ↦ Ψ Z ![n]) (hΨ.of_iff fun V v ↦
    iff_of_eq (congrArg _ (funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl)))
  refine ⟨P, hP, e, q + 1, fun J hJ hJP hJs n ↦ ?_⟩
  have h1 : Ξ ![lhalf (𝔐 := 𝔐) (column J 0), rhalf (𝔐 := 𝔐) (column J 0)] ![n] ↔
      Ψ (column J q) ![n] := (hq hJ (hJs.mono (by simp)) ![n]).1
  rw [hJP] at h1
  refine (h (rhalf (column J 0)) ![n]).trans (h1.trans ?_)
  rw [he _ (RCA₀.column_mem hJ _), ← pair_mem_jump, ← hJs.2 q (by simp)]
  simp

/-- **Finite evidence for the jump**: `p ∈ Z′` iff some initial segment `a` of `Z` and some number
`y` witness it, that is, `⟪⟪a, p⟫, y⟫ ∈ C`, for a set `C` that does not depend on `Z`. -/
private lemma exists_jump_witness : ∃ C ∈ 𝔐.sets, ∀ Z p,
    p ∈ jump Z ↔ ∃ a y, IsInitialSegment a Z ∧ ⟪⟪a, p⟫, y⟫ ∈ C := by
  have := prenexSatisfied_definable (𝔐 := 𝔐)
  have := adjoin_definableFn (𝔐 := 𝔐)
  obtain ⟨C, hC, h⟩ := RCA₀.exists_set_proj (𝔐 := 𝔐) (P := fun u ↦
    PrenexSatisfied 𝚺 1 (π₂ (π₂ u) ∷ π₁ u ∷ π₂ (π₁ (π₂ u))) (π₁ (π₁ (π₂ u))))
  refine ⟨C, hC, fun Z p ↦ exists_congr fun a ↦ ?_⟩
  rw [exists_and_left, ← h]
  simp

end Jumps

/-! ## The witness function -/

section Witness

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {C P X : Set 𝔐.N} {e r n : 𝔐.N} {h : 𝔐.N → 𝔐.N}

/-- `h` witnesses that `⟪e, n⟫` is in the `r`-th jump of a set `Z` of the form `P ⊕ (Y ⊕ X)`. The
set `{z | h ⟪i, z⟫ ≠ 0}` is the `i`-th jump of `Z`, and `h ⟪i + 1, p⟫ = ⟪a, y⟫ + 1` says that the
initial segment `a` of the `i`-th jump and the number `y` witness that `p` is in the next one. The
set `C` says which `a`, `y` are witnesses for `p` (`exists_jump_witness`). -/
private structure IsWitness (C P : Set 𝔐.N) (e r : 𝔐.N) (X : Set 𝔐.N) (h : 𝔐.N → 𝔐.N) (n : 𝔐.N) :
    Prop where
  /-- The left half of `Z` is `P`. -/
  left (x : 𝔐.N) : h ⟪0, x + x⟫ ≠ 0 ↔ x ∈ P
  /-- The right half of the right half of `Z` is `X`. -/
  right (x : 𝔐.N) : h ⟪0, (x + x + 1) + (x + x + 1) + 1⟫ ≠ 0 ↔ x ∈ X
  /-- If `h` says that `p` is not in the jump `i + 1`, there is no witness for `p`. -/
  none (i : 𝔐.N) (hi : i < r) (p : 𝔐.N) (h0 : h ⟪i + 1, p⟫ = 0) (a y : 𝔐.N)
    (hC : ⟪⟪a, p⟫, y⟫ ∈ C) : ¬IsInitialSegment a {z | h ⟪i, z⟫ ≠ 0}
  /-- If `h` says that `p` is in the jump `i + 1`, the stored `a`, `y` are a witness for `p`. -/
  some (i : 𝔐.N) (hi : i < r) (p a y : 𝔐.N) (hs : h ⟪i + 1, p⟫ = ⟪a, y⟫ + 1) :
    ⟪⟪a, p⟫, y⟫ ∈ C ∧ IsInitialSegment a {z | h ⟪i, z⟫ ≠ 0}
  /-- `h` says that `⟪e, n⟫` is in the `r`-th jump. -/
  accept : h ⟪r, ⟪e, n⟫⟫ ≠ 0

/-- A witness `h` describes the jumps correctly: for `i ≤ r`, the set `{z | h ⟪i, z⟫ ≠ 0}` is the
`i`-th jump of `{z | h ⟪0, z⟫ ≠ 0}`. -/
private lemma IsWitness.isJumpSeq (hC : ∀ Z p, p ∈ jump Z ↔
    ∃ a y, IsInitialSegment a Z ∧ ⟪⟪a, p⟫, y⟫ ∈ C) (H : IsWitness C P e r X h n) :
    IsJumpSeq r (column {k | h k ≠ 0} 0) {k | h k ≠ 0} := by
  refine ⟨rfl, fun i hi ↦ ?_⟩
  ext p
  rw [hC]
  constructor
  · intro hp
    obtain ⟨v, hv⟩ : ∃ v, h ⟪i + 1, p⟫ = v + 1 :=
      ⟨h ⟪i + 1, p⟫ - 1, (sub_add_self_of_le (one_le_of_zero_lt _ (pos_iff_ne_zero.2 hp))).symm⟩
    rw [← pair_unpair v] at hv
    exact ⟨π₁ v, π₂ v, (H.some i hi p _ _ hv).2, (H.some i hi p _ _ hv).1⟩
  · rintro ⟨a, y, ha, hy⟩ h0
    exact H.none i hi p h0 a y hy ha

/-- If `⟪e, n⟫` is in the `r`-th jump, there is a witness `h`. The jumps are the columns of `J`.
The value `h ⟪i + 1, p⟫` is `0` if `p` is not in column `i + 1`, and otherwise `⟪a, y⟫ + 1` for the
least witness `⟪a, y⟫`. In the proof, `R k v` says that `v` is a correct value of `h` at `k`. -/
private lemma exists_isWitness (hCs : C ∈ 𝔐.sets) (hC : ∀ Z p, p ∈ jump Z ↔
    ∃ a y, IsInitialSegment a Z ∧ ⟪⟪a, p⟫, y⟫ ∈ C) {J : Set 𝔐.N} (hJ : J ∈ 𝔐.sets)
    (hJs : IsJumpSeq r (column J 0) J) (hr : ⟪r, ⟪e, n⟫⟫ ∈ J) :
    ∃ h ∈ 𝔐.funs, IsWitness C (lhalf (column J 0)) e r (rhalf (rhalf (column J 0))) h n := by
  let R (k v : 𝔐.N) : Prop := (π₁ k = 0 ∧ k ∈ J ∧ v = 1) ∨
    (∃ i < r, π₁ k = i + 1 ∧ k ∈ J ∧ ∃ a y, v = ⟪a, y⟫ + 1 ∧ ⟪⟪a, π₂ k⟫, y⟫ ∈ C ∧
      IsInitialSegment a (column J i)) ∨ ((k ∉ J ∨ r < π₁ k) ∧ v = 0)
  have hex (k : 𝔐.N) : ∃ v, R k v := by
    by_cases hk : k ∈ J
    · rcases eq_or_ne (π₁ k) 0 with h0 | h0
      · exact ⟨1, .inl ⟨h0, hk, rfl⟩⟩
      · obtain ⟨i, hi⟩ : ∃ i, π₁ k = i + 1 :=
          ⟨π₁ k - 1, (sub_add_self_of_le (one_le_of_zero_lt _ (pos_iff_ne_zero.2 h0))).symm⟩
        by_cases hir : i < r
        · have : π₂ k ∈ column J (i + 1) := by rw [mem_column, ← hi, pair_unpair]; exact hk
          rw [hJs.2 i hir, hC] at this
          obtain ⟨a, y, ha, hy⟩ := this
          exact ⟨_, .inr (.inl ⟨i, hir, hi, hk, a, y, rfl, hy, ha⟩)⟩
        · exact ⟨0, .inr (.inr ⟨.inr (hi ▸ lt_succ_iff_le.2 (not_lt.1 hir)), rfl⟩)⟩
    · exact ⟨0, .inr (.inr ⟨.inl hk, rfl⟩)⟩
  obtain ⟨h, hh, hR⟩ := ACA₀.exists_fun_least hex (by
    simp only [R, IsInitialSegment, IsBinarySeq, AgreesWith, mem_column]
    rm_definability)
  have hne (k : 𝔐.N) (hk : π₁ k ≤ r) : h k ≠ 0 ↔ k ∈ J := by
    rcases (hR k).1 with ⟨-, h1, h2⟩ | ⟨i, -, -, h1, a, y, h2, -⟩ | ⟨h1, h2⟩
    · simp [h1, h2]
    · simp [h1, h2]
    · simp [h2, h1.resolve_right (not_lt.2 hk)]
  have hcol (i : 𝔐.N) (hi : i ≤ r) : {z | h ⟪i, z⟫ ≠ 0} = column J i := by
    ext z
    exact hne _ (by simpa using hi)
  refine ⟨h, hh, fun x ↦ hne _ (by simp), fun x ↦ hne _ (by simp), fun i hi p h0 a y hy ha ↦ ?_,
    fun i hi p a y hv ↦ ?_, (hne _ (by simp)).2 hr⟩
  · rw [hcol i hi.le] at ha
    refine (hne ⟪i + 1, p⟫ (by simpa using succ_le_iff_lt.2 hi)).2 ?_ h0
    rw [← mem_column, hJs.2 i hi, hC]
    exact ⟨a, y, ha, hy⟩
  · rw [hcol i hi.le]
    rcases (hR ⟪i + 1, p⟫).1 with ⟨h1, -⟩ | ⟨i', -, h1, -, a', y', h2, h3, h4⟩ | ⟨-, h2⟩
    · simp at h1
    · simp only [pi₁_pair, pi₂_pair, add_left_inj] at h1 h3
      rw [hv, add_left_inj, pair_ext_iff] at h2
      rw [h2.1, h2.2, h1]
      exact ⟨h3, h4⟩
    · simp [hv] at h2

end Witness

/-! ## The tree of a code at a set -/

section SectionTree

variable {𝔐 : Model.{u}}

/-- The tree `T_A(X)ₙ` of the code `A` at the set `X` and the number `n`: the finite sequences `t`
such that `⟪n, ⟪s, t'⟫⟫ ∈ A` for every initial segment `t'` of `t`, where `s` is the initial segment
of `X` of the same length as `t'` ([Simpson2009], §V.1). -/
def sectionTree [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (A X : Set 𝔐.N) (n : 𝔐.N) : Set 𝔐.N :=
  {t | Seq t ∧ ∀ t' s : 𝔐.N, Seq t' → t' ⊆ t → IsInitialSegment s X → lh s = lh t' →
    ⟪n, ⟪s, t'⟫⟫ ∈ A}

/-- `T_A(X)ₙ` is a tree, for every set `A`. -/
lemma isTree_sectionTree [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (A X : Set 𝔐.N) (n : 𝔐.N) :
    IsTree (sectionTree A X n) :=
  ⟨fun _ ht ↦ ht.1, fun _ ht _ ht' htt' ↦
    ⟨ht', fun t'' s h1 h2 ↦ ht.2 t'' s h1 (subset_trans h2 htt')⟩⟩

/-- Membership in `T_A(X)ₙ` is arithmetical in `A`, `X` and `n`. -/
lemma sectionTree_definableFamily [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    𝔐.DefinableFamily .arith (m := 2) (k := 2)
      fun V v ↦ v 1 ∈ sectionTree (V 0) (V 1) (v 0) := by
  simp only [sectionTree, Set.mem_ofPred_eq, IsInitialSegment, IsBinarySeq, AgreesWith]
  rm_definability

/-- `f` is a path through `T_A(X)ₙ` iff `⟪n, ⟪X[m], f[m]⟫⟫ ∈ A` for every `m`, where `X[m]` and
`f[m]` are the initial segments of length `m`. In the statement they are `s` and `t`. -/
lemma isFunPath_sectionTree_iff [RCA₀ 𝔐] {A X : Set 𝔐.N} {n : 𝔐.N} {f : 𝔐.N → 𝔐.N}
    (hf : f ∈ 𝔐.funs) : IsFunPath (sectionTree A X n) f ↔
      ∀ t s : 𝔐.N, Seq t → (∀ i < lh t, znth t i = f i) → IsInitialSegment s X → lh s = lh t →
        ⟪n, ⟪s, t⟫⟫ ∈ A := by
  constructor
  · intro h t s ht htf hs hst
    obtain ⟨t', ht', hl, htf'⟩ := h (lh t)
    obtain rfl := ht.ext_znth ht'.1 hl.symm fun i hi ↦ (htf i hi).trans (htf' i hi).symm
    exact ht'.2 t s ht (subset_refl t) hs hst
  · intro h m
    have := DefinableFn.of_mem_funs hf
    obtain ⟨t, ht, hl, htf⟩ := RCA₀.exists_seq (f := f) m
    refine ⟨t, ⟨ht, fun t' s ht' htt' hs hst ↦ h t' s ht' (fun i hi ↦ ?_) hs hst⟩, hl, htf⟩
    obtain ⟨hl', hz⟩ := (ht'.subset_iff ht).1 htt'
    rw [hz i hi, htf i (hl ▸ hi.trans_le hl')]

/-- The set described by a path `f` through a tree of the normal form: it contains `x` iff the value
of `f` at `⟪0, 4x + 1⟫` is not `0`. The reason is that `f` describes a set `P ⊕ (Y ⊕ X)`, and
`x ∈ Y` iff `4x + 1 ∈ P ⊕ (Y ⊕ X)`. If `f` is a path through the tree for `∃ Y, Θ(Y, X, n)`, then
`Y = pathSet f` is such a set
([`exists_sectionTree_of_arith`](##ReverseMath.ACA₀.exists_sectionTree_of_arith)). -/
def pathSet [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (f : 𝔐.N → 𝔐.N) : Set 𝔐.N := {x | f ⟪0, (x + x) + (x + x) + 1⟫ ≠ 0}

end SectionTree

/-! ## Witness functions as paths -/

section Tree

variable {𝔐 : Model.{u}} [ACA₀ 𝔐] {C P X : Set 𝔐.N} {e r n : 𝔐.N} {h : 𝔐.N → 𝔐.N}

/-- The conditions of `IsWitness` as far as an initial segment `t` of `h` and the initial segment
`s` of `X` of the same length decide them: each condition is required only where the values of `h`
that it mentions are entries of `t`. -/
private structure IsWitnessOn (C P : Set 𝔐.N) (e r n s t : 𝔐.N) : Prop where
  left (x : 𝔐.N) : ⟪0, x + x⟫ < lh t → (znth t ⟪0, x + x⟫ ≠ 0 ↔ x ∈ P)
  right (x : 𝔐.N) : ⟪0, (x + x + 1) + (x + x + 1) + 1⟫ < lh t →
    (znth t ⟪0, (x + x + 1) + (x + x + 1) + 1⟫ ≠ 0 ↔ znth s x = 1)
  none (i : 𝔐.N) : i < r → ∀ p, ⟪i + 1, p⟫ < lh t → znth t ⟪i + 1, p⟫ = 0 → ∀ a y,
    ⟪⟪a, p⟫, y⟫ ∈ C → IsBinarySeq a → (∀ z < lh a, ⟪i, z⟫ < lh t) →
      ¬∀ z < lh a, znth a z = 1 ↔ znth t ⟪i, z⟫ ≠ 0
  some (i : 𝔐.N) : i < r → ∀ p a y, ⟪i + 1, p⟫ < lh t → znth t ⟪i + 1, p⟫ = ⟪a, y⟫ + 1 →
    ⟪⟪a, p⟫, y⟫ ∈ C ∧ IsBinarySeq a ∧ ∀ z < lh a, ⟪i, z⟫ < lh t →
      (znth a z = 1 ↔ znth t ⟪i, z⟫ ≠ 0)
  accept : ⟪r, ⟪e, n⟫⟫ < lh t → znth t ⟪r, ⟪e, n⟫⟫ ≠ 0

/-- `IsWitnessOn` as a conjunction, the form in which `rm_definability` proves it arithmetical. -/
private lemma isWitnessOn_iff {s t : 𝔐.N} : IsWitnessOn C P e r n s t ↔
    (∀ x, ⟪0, x + x⟫ < lh t → (znth t ⟪0, x + x⟫ ≠ 0 ↔ x ∈ P)) ∧
    (∀ x, ⟪0, (x + x + 1) + (x + x + 1) + 1⟫ < lh t →
      (znth t ⟪0, (x + x + 1) + (x + x + 1) + 1⟫ ≠ 0 ↔ znth s x = 1)) ∧
    (∀ i < r, ∀ p, ⟪i + 1, p⟫ < lh t → znth t ⟪i + 1, p⟫ = 0 → ∀ a y,
      ⟪⟪a, p⟫, y⟫ ∈ C → IsBinarySeq a → (∀ z < lh a, ⟪i, z⟫ < lh t) →
        ¬∀ z < lh a, znth a z = 1 ↔ znth t ⟪i, z⟫ ≠ 0) ∧
    (∀ i < r, ∀ p a y, ⟪i + 1, p⟫ < lh t → znth t ⟪i + 1, p⟫ = ⟪a, y⟫ + 1 →
      ⟪⟪a, p⟫, y⟫ ∈ C ∧ IsBinarySeq a ∧ ∀ z < lh a, ⟪i, z⟫ < lh t →
        (znth a z = 1 ↔ znth t ⟪i, z⟫ ≠ 0)) ∧
    (⟪r, ⟪e, n⟫⟫ < lh t → znth t ⟪r, ⟪e, n⟫⟫ ≠ 0) :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3, h.4, h.5⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩

/-- `h` is a witness iff all its finite initial segments satisfy the conditions.

From left to right, the entries of `t` are values of `h`. From right to left, each condition on `h`
follows from the condition on an initial segment that is long enough to contain the values in
question. -/
private lemma isWitness_iff (hX : X ∈ 𝔐.sets) (hh : h ∈ 𝔐.funs) : IsWitness C P e r X h n ↔
    ∀ t s : 𝔐.N, Seq t → (∀ i < lh t, znth t i = h i) → IsInitialSegment s X → lh s = lh t →
      IsWitnessOn C P e r n s t := by
  have hx (x : 𝔐.N) : x < ⟪0, (x + x + 1) + (x + x + 1) + 1⟫ := by
    refine lt_of_lt_of_le ?_ (le_pair_right 0 _)
    calc x < x + 1 := lt_add_one x
      _ ≤ x + x + 1 := by gcongr; exact le_self_add
      _ ≤ (x + x + 1) + (x + x + 1) + 1 := le_self_add.trans le_self_add
  constructor
  · intro H t s _ ht hs hst
    refine ⟨fun x hl ↦ ?_, fun x hl ↦ ?_, fun i hi p hl h0 a y hC ha hal hag ↦ ?_,
      fun i hi p a y hl hv ↦ ?_, fun hl ↦ ?_⟩
    · rw [ht _ hl, H.left]
    · rw [ht _ hl, H.right, hs.2 x (hst ▸ (hx x).trans hl)]
    · rw [ht _ hl] at h0
      exact H.none i hi p h0 a y hC ⟨ha, fun z hz ↦ by rw [hag z hz, ht _ (hal z hz)]; rfl⟩
    · rw [ht _ hl] at hv
      obtain ⟨h1, h2, h3⟩ := H.some i hi p a y hv
      exact ⟨h1, h2, fun z hz hl' ↦ by rw [h3 z hz, ht _ hl']; rfl⟩
    · rw [ht _ hl]
      exact H.accept
  · intro H
    have hd := DefinableFn.of_mem_funs hh
    -- the conditions for initial segments of any length `m`
    have key (m : 𝔐.N) : ∃ t s, lh t = m ∧ (∀ i < m, znth t i = h i) ∧ IsInitialSegment s X ∧
        lh s = m ∧ IsWitnessOn C P e r n s t := by
      obtain ⟨t, ht, hl, hth⟩ := RCA₀.exists_seq (f := h) m
      obtain ⟨s, hs, hsl⟩ := exists_isInitialSegment hX m
      exact ⟨t, s, hl, hth, hs, hsl, H t s ht (fun i hi ↦ hth i (hl ▸ hi)) hs (hsl.trans hl.symm)⟩
    refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun i hi p h0 a y hC ha ↦ ?_, fun i hi p a y hv ↦ ?_, ?_⟩
    · obtain ⟨t, s, hl, hth, -, -, W⟩ := key (⟪0, x + x⟫ + 1)
      rw [← W.left x (hl ▸ lt_add_one _), hth _ (lt_add_one _)]
    · obtain ⟨t, s, hl, hth, hs, hsl, W⟩ := key (⟪0, (x + x + 1) + (x + x + 1) + 1⟫ + 1)
      rw [← hth _ (lt_add_one _), W.right x (hl ▸ lt_add_one _),
        hs.2 x (hsl ▸ (hx x).trans (lt_add_one _))]
    · obtain ⟨t, s, hl, hth, -, -, W⟩ := key (⟪i, lh a⟫ + ⟪i + 1, p⟫ + 1)
      have h1 : ⟪i + 1, p⟫ < ⟪i, lh a⟫ + ⟪i + 1, p⟫ + 1 := lt_succ_iff_le.2 le_add_self
      have h2 (z : 𝔐.N) (hz : z < lh a) : ⟪i, z⟫ < ⟪i, lh a⟫ + ⟪i + 1, p⟫ + 1 :=
        (pair_lt_pair_right i hz).trans (lt_succ_iff_le.2 le_self_add)
      refine W.none i hi p (hl ▸ h1) (by rw [hth _ h1, h0]) a y hC ha.1
        (fun z hz ↦ hl ▸ h2 z hz) fun z hz ↦ ?_
      rw [hth _ (h2 z hz)]
      exact ha.2 z hz
    · have h1 (m : 𝔐.N) (hm : ⟪i + 1, p⟫ < m) : ⟪⟪a, p⟫, y⟫ ∈ C ∧ IsBinarySeq a ∧
          ∀ z < lh a, ⟪i, z⟫ < m → (znth a z = 1 ↔ h ⟪i, z⟫ ≠ 0) := by
        obtain ⟨t, s, rfl, hth, -, -, W⟩ := key m
        obtain ⟨h1, h2, h3⟩ := W.some i hi p a y hm (by rw [hth _ hm, hv])
        exact ⟨h1, h2, fun z hz hl ↦ by rw [h3 z hz hl, hth _ hl]⟩
      refine ⟨(h1 _ (lt_add_one _)).1, (h1 _ (lt_add_one _)).2.1, fun z hz ↦ ?_⟩
      exact (h1 (⟪i, z⟫ + ⟪i + 1, p⟫ + 1) (lt_succ_iff_le.2 le_add_self)).2.2 z hz
        (lt_succ_iff_le.2 le_self_add)
    · obtain ⟨t, s, hl, hth, -, -, W⟩ := key (⟪r, ⟪e, n⟫⟫ + 1)
      rw [← hth _ (lt_add_one _)]
      exact W.accept (hl ▸ lt_add_one _)

end Tree

end Model

/-! ## The normal form -/

namespace ACA₀

open Model

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- The set of triples of `n`, `s` and `t` that satisfy `IsWitnessOn`: the code of the normal form
for "`⟪e, n⟫` is in the `r`-th jump of `P ⊕ (Y ⊕ X)` for some `Y`". The conditions are written out,
so that the set visibly depends only on the numbers of the model. -/
private def witnessCode (C P : Set 𝔐.N) (e r : 𝔐.N) : Set 𝔐.N :=
  {p | (∀ x, ⟪0, x + x⟫ < lh (π₂ (π₂ p)) → (znth (π₂ (π₂ p)) ⟪0, x + x⟫ ≠ 0 ↔ x ∈ P)) ∧
    (∀ x, ⟪0, (x + x + 1) + (x + x + 1) + 1⟫ < lh (π₂ (π₂ p)) →
      (znth (π₂ (π₂ p)) ⟪0, (x + x + 1) + (x + x + 1) + 1⟫ ≠ 0 ↔ znth (π₁ (π₂ p)) x = 1)) ∧
    (∀ i < r, ∀ q, ⟪i + 1, q⟫ < lh (π₂ (π₂ p)) → znth (π₂ (π₂ p)) ⟪i + 1, q⟫ = 0 → ∀ a y,
      ⟪⟪a, q⟫, y⟫ ∈ C → IsBinarySeq a → (∀ z < lh a, ⟪i, z⟫ < lh (π₂ (π₂ p))) →
        ¬∀ z < lh a, znth a z = 1 ↔ znth (π₂ (π₂ p)) ⟪i, z⟫ ≠ 0) ∧
    (∀ i < r, ∀ q a y, ⟪i + 1, q⟫ < lh (π₂ (π₂ p)) →
      znth (π₂ (π₂ p)) ⟪i + 1, q⟫ = ⟪a, y⟫ + 1 →
        ⟪⟪a, q⟫, y⟫ ∈ C ∧ IsBinarySeq a ∧ ∀ z < lh a, ⟪i, z⟫ < lh (π₂ (π₂ p)) →
          (znth a z = 1 ↔ znth (π₂ (π₂ p)) ⟪i, z⟫ ≠ 0)) ∧
    (⟪r, ⟪e, π₁ p⟫⟫ < lh (π₂ (π₂ p)) → znth (π₂ (π₂ p)) ⟪r, ⟪e, π₁ p⟫⟫ ≠ 0)}

private lemma witnessCode_mem {C P : Set 𝔐.N} (hC : C ∈ 𝔐.sets) (hP : P ∈ 𝔐.sets) (e r : 𝔐.N) :
    witnessCode C P e r ∈ 𝔐.sets := by
  simp only [witnessCode, IsBinarySeq]
  exact setOf_mem

private lemma isFunPath_witnessCode_iff {C P X : Set 𝔐.N} {e r n : 𝔐.N} {h : 𝔐.N → 𝔐.N}
    (hX : X ∈ 𝔐.sets) (hh : h ∈ 𝔐.funs) :
    IsFunPath (sectionTree (witnessCode C P e r) X n) h ↔ IsWitness C P e r X h n := by
  rw [isFunPath_sectionTree_iff hh, isWitness_iff hX hh]
  simp [witnessCode, isWitnessOn_iff]

/-- If `Θ(Y, X, n)` says that `⟪e, n⟫` is in the `r`-th jump of `P ⊕ (Y ⊕ X)`, then the paths
through the tree of `witnessCode C P e r` describe the sets `Y` with `Θ(Y, X, n)`. -/
private lemma witnessCode_spec {C P : Set 𝔐.N} (hCs : C ∈ 𝔐.sets) (hP : P ∈ 𝔐.sets)
    (hC : ∀ Z p, p ∈ jump Z ↔ ∃ a y, IsInitialSegment a Z ∧ ⟪⟪a, p⟫, y⟫ ∈ C) {e : 𝔐.N} {r : ℕ}
    {Θ : (Fin 2 → Set 𝔐.N) → (Fin 1 → 𝔐.N) → Prop}
    (hr : ∀ J ∈ 𝔐.sets, lhalf (column J 0) = P → IsJumpSeq (r : 𝔐.N) (column J 0) J → ∀ n,
      Θ ![lhalf (rhalf (column J 0)), rhalf (rhalf (column J 0))] ![n] ↔ ⟪(r : 𝔐.N), ⟪e, n⟫⟫ ∈ J)
    {X : Set 𝔐.N} (hX : X ∈ 𝔐.sets) (n : 𝔐.N) :
    ((∃ Y ∈ 𝔐.sets, Θ ![Y, X] ![n]) →
      ∃ f ∈ 𝔐.funs, IsFunPath (sectionTree (witnessCode C P e r) X n) f) ∧
    ∀ f ∈ 𝔐.funs, IsFunPath (sectionTree (witnessCode C P e r) X n) f →
      pathSet f ∈ 𝔐.sets ∧ Θ ![pathSet f, X] ![n] := by
  constructor
  · -- the jumps of `P ⊕ (Y ⊕ X)` have a witness `h`
    rintro ⟨Y, hY, hΘ⟩
    obtain ⟨J, hJ, hJs⟩ := exists_isJumpSeq_natCast
      (RCA₀.join_mem hP (RCA₀.join_mem hY hX)) r
    have hl : lhalf (column J 0) = P := by rw [hJs.1]; ext x; simp [lhalf]
    have hrl : lhalf (rhalf (column J 0)) = Y := by rw [hJs.1]; ext x; simp [lhalf, rhalf]
    have hrr : rhalf (rhalf (column J 0)) = X := by rw [hJs.1]; ext x; simp [rhalf]
    rw [← hJs.1] at hJs
    have := hr J hJ hl hJs n
    rw [hrl, hrr] at this
    obtain ⟨h, hh, H⟩ := exists_isWitness hCs hC hJ hJs (this.1 hΘ)
    rw [hl, hrr] at H
    exact ⟨h, hh, (isFunPath_witnessCode_iff hX hh).2 H⟩
  · -- the set `Y` is read off from the values `h ⟪0, z⟫`
    intro h hh H
    rw [isFunPath_witnessCode_iff hX hh] at H
    have hJ : {k | h k ≠ 0} ∈ 𝔐.sets := RCA₀.setOf_mem
    have hl : lhalf (column {k | h k ≠ 0} 0) = P := by ext x; exact H.left x
    have hrr : rhalf (rhalf (column {k | h k ≠ 0} 0)) = X := by ext x; exact H.right x
    have := (hr _ hJ hl (H.isJumpSeq hC) n).2 H.accept
    rw [hrr] at this
    exact ⟨RCA₀.setOf_mem, this⟩

/-- **The normal form for `∃ Y, Θ(Y, X, n)`, in a model and its submodels.** Let `𝓢` be a family of
sets of the model that itself satisfies `ACA₀`, and let `Θ(Y, X, n)` be arithmetical with set
parameters in `𝓢`. Then there is one code `A ∈ 𝓢` that works for every family `𝓣` of sets between
`𝓢` and the model that satisfies `ACA₀`: for `X ∈ 𝓣`,

* if `Θ(Y, X, n)` holds for some `Y ∈ 𝓣`, then the tree `T_A(X)ₙ` has a path in `𝓣`;
* every path `f ∈ 𝓣` gives such a set `Y`, namely `pathSet f`.

Proof: `Θ(Y, X, n)` says that the number `⟪e, n⟫` is in the `r`-th jump of `P ⊕ (Y ⊕ X)`, with
`P ∈ 𝓢`. The paths through the tree are the functions that describe this set and its first `r`
jumps, with a witness for each element of a jump (`IsWitness`). -/
theorem exists_sectionTree_of_arith {𝓢 : Set (Set 𝔐.N)} [h𝓢 : ACA₀ (𝔐.withSets 𝓢)]
    {Θ : (Fin 2 → Set 𝔐.N) → (Fin 1 → 𝔐.N) → Prop}
    (hΘ : (𝔐.withSets 𝓢).DefinableFamily .arith Θ) :
    ∃ A ∈ 𝓢, ∀ 𝓣 : Set (Set 𝔐.N), 𝓢 ⊆ 𝓣 → 𝓣 ⊆ 𝔐.sets → ACA₀ (𝔐.withSets 𝓣) → ∀ X ∈ 𝓣, ∀ n,
      ((∃ Y ∈ 𝓣, Θ ![Y, X] ![n]) →
        ∃ f ∈ (𝔐.withSets 𝓣).funs, IsFunPath (sectionTree A X n) f) ∧
      ∀ f ∈ (𝔐.withSets 𝓣).funs, IsFunPath (sectionTree A X n) f →
        pathSet f ∈ 𝓣 ∧ Θ ![pathSet f, X] ![n] := by
  obtain ⟨P, hP, e, r, hr⟩ := exists_mem_jumpSeq hΘ
  obtain ⟨C, hCs, hC⟩ := exists_jump_witness (𝔐 := 𝔐.withSets 𝓢)
  exact ⟨witnessCode C P e r, witnessCode_mem (𝔐 := 𝔐.withSets 𝓢) hCs hP e r,
    fun 𝓣 h𝓢𝓣 h𝓣 _ X hX n ↦ witnessCode_spec (𝔐 := 𝔐.withSets 𝓣) (h𝓢𝓣 hCs) (h𝓢𝓣 hP) hC
      (fun J hJ ↦ hr J (h𝓣 hJ)) hX n⟩

/-- **The `Σ¹₁` normal form** ([Simpson2009], Lemma V.1.4 and Theorem V.1.7′): for a `Σ¹₁` formula
`Φ(X, n)` there is a set `A` such that, for all `X` and `n`, `Φ(X, n)` holds iff the tree `T_A(X)ₙ`
has a path.

Proof: with a single set quantifier, `Φ(X, n)` is `∃ Y, Θ(Y, X, n)` with `Θ` arithmetical, and
`exists_sectionTree_of_arith` applies. -/
theorem exists_sectionTree {Φ : Set 𝔐.N → 𝔐.N → Prop}
    (hΦ : 𝔐.UDefinablePred (𝚺¹ 1) Φ := by rm_definability) :
    ∃ A ∈ 𝔐.sets, ∀ X ∈ 𝔐.sets, ∀ n, Φ X n ↔ ∃ f ∈ 𝔐.funs, IsFunPath (sectionTree A X n) f := by
  obtain ⟨Θ, hΘ, hΦΘ⟩ := exists_one_set_quantifier hΦ
  have : ACA₀ (𝔐.withSets 𝔐.sets) := ‹ACA₀ 𝔐›
  obtain ⟨A, hA, h⟩ := exists_sectionTree_of_arith (𝓢 := 𝔐.sets) hΘ
  refine ⟨A, hA, fun X hX n ↦ (hΦΘ X n).trans ?_⟩
  obtain ⟨h1, h2⟩ := h 𝔐.sets subset_rfl subset_rfl this X hX n
  exact ⟨h1, fun ⟨f, hf, hp⟩ ↦ ⟨_, h2 f hf hp⟩⟩

/-- `T_A(X)ₙ` is a set of the model if `A` and `X` are. -/
theorem sectionTree_mem {A X : Set 𝔐.N} (hA : A ∈ 𝔐.sets) (hX : X ∈ 𝔐.sets) (n : 𝔐.N) :
    sectionTree A X n ∈ 𝔐.sets := by
  simp only [sectionTree, IsInitialSegment, IsBinarySeq, AgreesWith]
  exact setOf_mem

/-- **`Σ¹₁` predicates and linear orderings** ([Simpson2009], Lemma V.1.3 and Theorem V.1.7′): for a
`Σ¹₁` predicate `P` of numbers there is a sequence of linear orderings `Lₙ`, the columns of a set
`L`, such that `P n` holds iff `Lₙ` is not a well-ordering. The ordering `Lₙ` is the Kleene–Brouwer
ordering of the tree `T_A(∅)ₙ` of the normal form. -/
theorem exists_lo_iff_not_wo {P : 𝔐.N → Prop}
    (hP : 𝔐.DefinablePred (𝚺¹ 1) P := by rm_definability) :
    ∃ L ∈ 𝔐.sets, ∀ n, LO (column L n) ∧ (P n ↔ ¬WO (column L n)) := by
  obtain ⟨A, hA, h⟩ := exists_sectionTree (𝔐 := 𝔐) (Φ := fun _ n ↦ P n)
  refine ⟨{p | π₂ p ∈ kleeneBrouwer (sectionTree A ∅ (π₁ p))}, ?_, fun n ↦ ?_⟩
  · simp only [kleeneBrouwer, KBLT, sectionTree, IsInitialSegment, IsBinarySeq, AgreesWith,
      Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    exact setOf_mem
  · have hc : column {p | π₂ p ∈ kleeneBrouwer (sectionTree A ∅ (π₁ p))} n =
        kleeneBrouwer (sectionTree A ∅ n) := by ext x; simp
    rw [hc, wo_kleeneBrouwer_iff (sectionTree_mem hA RCA₀.empty_mem n) (isTree_sectionTree _ _ _),
      not_not]
    exact ⟨lo_kleeneBrouwer (isTree_sectionTree _ _ _), h ∅ RCA₀.empty_mem n⟩

/-- **"`X` is a well-ordering" is not `Σ¹₁`** ([Simpson2009], Theorem V.1.9).

The proof is a diagonal argument. Suppose that `Φ` defines the well-orderings. Then
`Φ(KB(T_X(X)₀))`, where the set `X` is also used as a code, is a `Σ¹₁` property of `X`. By the
normal form there is a code `A` such that it holds iff `T_A(X)₀` has a path. For `X = A` this says
that `KB(T_A(A)₀)` is a well-ordering iff `T_A(A)₀` has a path. But a Kleene–Brouwer ordering is a
well-ordering iff its tree has *no* path. -/
theorem not_sigma11_wo {Φ : Set 𝔐.N → Prop}
    (hΦ : 𝔐.UDefinable (𝚺¹ 1) (k := 0) fun X _ ↦ Φ X) : ¬∀ X ∈ 𝔐.sets, Φ X ↔ WO X := by
  intro h
  have hΨ : 𝔐.UDefinablePred (𝚺¹ 1) fun X _ ↦ Φ (kleeneBrouwer (sectionTree X X 0)) := by
    refine DefinableFamily.comp_var (DefinableFamily.analHier_comp_sets
      (G := fun _ V ↦ kleeneBrouwer (sectionTree (V 0) (V 0) 0)) hΦ fun _ ↦ ?_) Fin.elim0
    simp only [kleeneBrouwer, KBLT, sectionTree, IsInitialSegment, IsBinarySeq, AgreesWith,
      Set.mem_ofPred_eq]
    rm_definability
  obtain ⟨A, hA, hAΨ⟩ := exists_sectionTree hΨ
  have hT : IsTree (sectionTree A A 0) := isTree_sectionTree A A 0
  have hTs := sectionTree_mem hA hA 0
  have h1 := hAΨ A hA 0
  rw [h _ (RCA₀.kleeneBrouwer_mem hTs), wo_kleeneBrouwer_iff hTs hT] at h1
  exact iff_not_self h1.symm

end ACA₀

end ReverseMath
