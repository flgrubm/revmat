module

public import ReverseMath.RCA0.Functions
public import ReverseMath.RCA0.NormalForm
public import ReverseMath.Principles.Trees

/-!
# Arithmetical comprehension and the `ACA₀` toolkit

Over [`RCA₀`](##ReverseMath.RCA₀), arithmetical comprehension is equivalent to `Σ⁰₁` comprehension
and to the existence of the range of every injective function ([Simpson2009], Lemma III.1.3). This
is the first reversal in the book, and the pattern for many others: a theorem of ordinary
mathematics that implies "the range of every injection exists" implies
[`ACA₀`](##ReverseMath.ACA₀).

## Main definitions

* `RangeInj`: the range of every injective function of the model exists.

## Main results

* `RCA₀.aca_iff_sigma01CA`: over `RCA₀`, [`ACA`](##ReverseMath.ACA) ↔
  [`Sigma01CA`](##ReverseMath.Sigma01CA) ([Simpson2009], Lemma III.1.3).
* `RCA₀.aca_iff_rangeInj`: over `RCA₀`, `ACA ↔ RangeInj` ([Simpson2009], Lemma III.1.3).
* `aca₀_iff_rangeInj`: `ACA₀ = RCA₀ + RangeInj`.
* `RCA₀.deltaDefinable_of_sigma01CA`: with `Σ⁰₁` comprehension, arithmetical relations are `Δ⁰₁`.
* `ACA₀.induction`, `ACA₀.least_number`, `ACA₀.bounding`, `ACA₀.setOf_mem`: in `ACA₀` every
  arithmetical predicate is `Δ⁰₁` with parameters, so the `RCA₀` toolkit applies to arithmetical
  predicates.
* `ACA₀.exists_fun_least`: if an arithmetical relation `R` satisfies `∀ k, ∃ v, R k v`, the model
  contains the function that maps `k` to the least such `v`. `ACA₀.exists_fun_of_forall_mem` is the
  version in which `R k v` is only solvable for the `k` in an arithmetical class.
* `ACA₀.exists_greedy`: the greedy construction of a set, which goes through the numbers and takes
  each one that preserves a given arithmetical property of the finite set chosen so far.
* `ACA₀.exists_infinite_color`: pigeonhole for an infinite set and finitely many colors.
* `ACA₀.inductionScheme`, `ACA₀.leastNumberScheme`, `ACA₀.boundingScheme`: the schemes for all
  arithmetical formulas ([Simpson2009], §III.1).
* `iSigma0_of_aca₀`, `iPi0_of_aca₀`, `bSigma0_of_aca₀`, `aca₀_entails_iSigma0`,
  `aca₀_entails_bSigma0`: `ACA₀` proves `IΣ⁰ₙ`, `IΠ⁰ₙ` and `BΣ⁰ₙ` for every `n`, in the
  generalized classes of [`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy).

## Implementation notes

* `ACA → Σ⁰₁-CA` is immediate.
* `Σ⁰₁-CA → ACA` is an induction on arithmetical formulas. With `Σ⁰₁` comprehension every `Σ⁰₁`
  relation `R` is `tup v ∈ Z` for a set `Z` (tuples coded by
  [`Model.tup`](##ReverseMath.Model.tup)), hence `Δ⁰₁`, so quantifiers can be absorbed one at a
  time.
* `Σ⁰₁-CA → RangeInj`: the range of `f` is `Σ⁰₁` in `f`.
* `RangeInj → Σ⁰₁-CA`: for `P n ↔ ∃ m, θ n m` with `θ` bounded (the normal form), the function
  sending `⟪n, m⟫` to `2n + 1` if `m` is the least witness for `n`, and to `2⟪n, m⟫` otherwise,
  is injective, and `P n ↔ 2n + 1 ∈ range f`.

## See also

* [`Theories.Induction`](##ReverseMath.Theories.Induction): the schemes `ISigma0`, `BSigma0`, ….
* [`Principles.KL`](##ReverseMath.Principles.KL): König's lemma, also equivalent to `ACA`.
* [`Principles.WKL`](##ReverseMath.Principles.WKL): weak König's lemma, strictly weaker than `ACA₀`.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- The range of every injective function of the model exists ([Simpson2009], Lemma III.1.3 (3)). -/
def RangeInj (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] : Prop :=
  ∀ f ∈ 𝔐.funs, Function.Injective f → Set.range f ∈ 𝔐.sets

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### `Σ⁰₁` comprehension and arithmetical comprehension -/

/-- The `i`-th entry of the tuple coded by `c` (see `Model.tup`). -/
private noncomputable def tupEntry (i : ℕ) (c : 𝔐.N) : 𝔐.N := π₁ (pi₂^[i] c)

private lemma tupEntry_tup {k : ℕ} (v : Fin k → 𝔐.N) (i : Fin k) :
    tupEntry i (Model.tup v) = v i := by
  induction k with
  | zero => exact i.elim0
  | succ k ih =>
    cases i using Fin.cases with
    | zero => simp [tupEntry]
    | succ i => simpa [tupEntry, Function.iterate_succ_apply] using ih (fun j ↦ v j.succ) i

private lemma definableFn_tupEntry (i : ℕ) :
    Model.DefinableFn fun w : Fin 1 → 𝔐.N ↦ tupEntry i (w 0) := by
  refine .pi₁ ?_
  induction i with
  | zero => exact .var 0
  | succ i ih => simpa only [Function.iterate_succ_apply'] using ih.pi₂

/-- Under `Σ⁰₁` comprehension a `Σ⁰₁` predicate `P` is `Δ⁰₁`: `P v` says that the code `tup v`
belongs to the set `Z` of codes of tuples satisfying `P`. -/
private lemma deltaDefinable_of_sigma (hCA : Sigma01CA 𝔐) {k : ℕ} {P : (Fin k → 𝔐.N) → Prop}
    (h : 𝔐.Definable (𝚺⁰ 1) P) : 𝔐.DeltaDefinable 1 P := by
  have hdec (i : Fin k) := definableFn_tupEntry (𝔐 := 𝔐) i
  obtain ⟨Z, hZ, hPZ⟩ : ∃ Z ∈ 𝔐.sets, ∀ v, Model.tup v ∈ Z ↔ P v := by
    refine ⟨_, hCA (fun c ↦ c = Model.tup (fun i : Fin k ↦ tupEntry i c) ∧
      P fun i ↦ tupEntry i c) ?_, fun v ↦ by simp [tupEntry_tup]⟩
    exact .and (.eq_fn (by simp) (.var 0) (.tup hdec)) (.compFn one_pos h hdec)
  have htup : Model.DefinableFn fun v : Fin k → 𝔐.N ↦ Model.tup v :=
    .tup (t := fun i v ↦ v i) .var
  have hmem (Γ : Polarity) := Model.Definable.mem_fn (c := .arithHier Γ 1) hZ (by simp) htup
  exact ⟨(hmem 𝚺).of_iff hPZ, (hmem 𝚷).of_iff hPZ⟩

/-- Under `Σ⁰₁` comprehension a `Π⁰₁` predicate is `Δ⁰₁`. -/
private lemma deltaDefinable_of_pi (hCA : Sigma01CA 𝔐) {k : ℕ} {P : (Fin k → 𝔐.N) → Prop}
    (h : 𝔐.Definable (𝚷⁰ 1) P) : 𝔐.DeltaDefinable 1 P := by
  obtain ⟨hσ, hπ⟩ := deltaDefinable_of_sigma hCA h.not_sigma
  exact ⟨hπ.not_sigma.of_iff fun _ ↦ not_not, hσ.not_pi.of_iff fun _ ↦ not_not⟩

/-- Under `Σ⁰₁` comprehension every arithmetical formula defines a `Δ⁰₁` predicate. Induction on
the formula: atomic formulas are bounded, connectives preserve `Δ⁰₁`, and a number quantifier
over a `Δ⁰₁` matrix is `Σ⁰₁` or `Π⁰₁`, hence `Δ⁰₁` by `deltaDefinable_of_sigma` or
`deltaDefinable_of_pi`. -/
private lemma deltaDefinable_realize (hCA : Sigma01CA 𝔐) {k : ℕ} {φ : 𝔐.Formula k}
    (hφ : IsArith φ) : 𝔐.DeltaDefinable 1 (𝔐.Realize φ) := by
  have bdd {n : ℕ} {ψ : 𝔐.Formula n} (hψ : IsBounded ψ) : 𝔐.DeltaDefinable 1 (𝔐.Realize ψ) :=
    .of_zero (Γ := 𝚺) ⟨ψ, .bounded _ _ hψ, fun _ ↦ Iff.rfl⟩
  have htail {n : ℕ} {ψ : 𝔐.Formula (n + 1)} :
      ∀ w : Fin (n + 1) → 𝔐.N, 𝔐.Realize ψ w ↔ 𝔐.Realize ψ (w 0 :> fun i ↦ w i.succ) := by
    simp
  induction hφ with
  | rel R v => exact bdd (.rel R v)
  | nrel R v => exact bdd (.nrel R v)
  | bvar => exact bdd (.bvar _ _)
  | nbvar => exact bdd (.nbvar _ _)
  | fvar => exact bdd (.fvar _ _)
  | nfvar => exact bdd (.nfvar _ _)
  | verum => exact bdd .verum
  | falsum => exact bdd .falsum
  | and _ _ _ _ ih₁ ih₂ =>
    exact ⟨(ih₁.1.and ih₂.1).of_iff fun _ ↦ Model.realize_and.symm,
      (ih₁.2.and ih₂.2).of_iff fun _ ↦ Model.realize_and.symm⟩
  | or _ _ _ _ ih₁ ih₂ =>
    exact ⟨(ih₁.1.or ih₂.1).of_iff fun _ ↦ Model.realize_or.symm,
      (ih₁.2.or ih₂.2).of_iff fun _ ↦ Model.realize_or.symm⟩
  | all₁ ψ _ ih =>
    refine deltaDefinable_of_pi hCA ((Model.Definable.all one_pos ?_).of_iff
      fun _ ↦ Model.realize_all.symm)
    exact ih.2.of_iff htail
  | exs₁ ψ _ ih =>
    refine deltaDefinable_of_sigma hCA ((Model.Definable.exs one_pos ?_).of_iff
      fun _ ↦ Model.realize_exs.symm)
    exact ih.1.of_iff htail

/-- Under `Σ⁰₁` comprehension every arithmetical predicate is `Δ⁰₁` with parameters. -/
theorem deltaDefinable_of_sigma01CA (hCA : Sigma01CA 𝔐) {k : ℕ} {P : (Fin k → 𝔐.N) → Prop}
    (h : 𝔐.Definable .arith P) : 𝔐.DeltaDefinable 1 P := by
  obtain ⟨φ, hφ, hP⟩ := h
  obtain ⟨hσ, hπ⟩ := deltaDefinable_realize hCA hφ
  exact ⟨hσ.of_iff fun v ↦ (hP v).symm, hπ.of_iff fun v ↦ (hP v).symm⟩

/-- **[Simpson2009], Lemma III.1.3**, (1) ↔ (2): over `RCA₀`, arithmetical comprehension is
equivalent to `Σ⁰₁` comprehension. -/
theorem aca_iff_sigma01CA : ACA 𝔐 ↔ Sigma01CA 𝔐 :=
  ⟨fun h P hP ↦ h P hP.arith_of_arithHier,
    fun h P hP ↦ h P (deltaDefinable_of_sigma01CA h hP).1⟩

/-! ### Ranges of injections -/

/-- Odd numbers are not even. -/
lemma two_mul_add_one_ne_two_mul (a b : 𝔐.N) : 2 * a + 1 ≠ 2 * b := by
  intro h
  rcases lt_or_ge a b with hab | hab
  · exact (two_mul_add_one_lt_two_mul_of_lt hab).ne h
  · exact (lt_of_le_of_lt (mul_le_mul_left hab) (lt_add_one _)).ne' h

/-- The injection of the reversal `RangeInj → Σ⁰₁-CA`, for a set `Θ` coding a relation `θ`:
`f ⟪n, m⟫ = 2n + 1` if `m` is the least witness of `θ n ·`, and `f p = 2p` otherwise. Then `n`
has a witness iff `2n + 1` is in the range of `f`. -/
private lemma exists_inj_witness {Θ : Set 𝔐.N} (hΘ : Θ ∈ 𝔐.sets) :
    ∃ f ∈ 𝔐.funs, Function.Injective f ∧ ∀ n, (∃ m, ⟪n, m⟫ ∈ Θ) ↔ ∃ p, f p = 2 * n + 1 := by
  classical
  obtain ⟨f, hf, hfdef⟩ : ∃ f ∈ 𝔐.funs, ∀ p,
      f p = if p ∈ Θ ∧ ∀ i < π₂ p, ⟪π₁ p, i⟫ ∉ Θ then 2 * π₁ p + 1 else 2 * p :=
    ⟨_, fun_mem, fun _ ↦ rfl⟩
  refine ⟨f, hf, fun p q hpq ↦ ?_, fun n ↦ ⟨fun ⟨m, hm⟩ ↦ ?_, fun ⟨p, hp⟩ ↦ ?_⟩⟩
  · rw [hfdef, hfdef] at hpq
    split_ifs at hpq with hp hq hq
    · -- both are least witnesses for the same number
      have h₁ : π₁ p = π₁ q := mul_left_cancel₀ two_ne_zero (add_right_cancel hpq)
      have h₂ : π₂ p = π₂ q := by
        rcases lt_trichotomy (π₂ p) (π₂ q) with hlt | heq | hlt
        · exact absurd (by rw [← h₁, pair_unpair]; exact hp.1) (hq.2 _ hlt)
        · exact heq
        · exact absurd (by rw [h₁, pair_unpair]; exact hq.1) (hp.2 _ hlt)
      rw [← pair_unpair p, ← pair_unpair q, h₁, h₂]
    · exact absurd hpq (two_mul_add_one_ne_two_mul _ _)
    · exact absurd hpq.symm (two_mul_add_one_ne_two_mul _ _)
    · exact mul_left_cancel₀ two_ne_zero hpq
  · obtain ⟨m, hm, hmin⟩ := least_number (P := fun m ↦ ⟪n, m⟫ ∈ Θ) hm
    exact ⟨⟪n, m⟫, by rw [hfdef, ite_eq_left (by simpa using ⟨hm, hmin⟩)]; simp⟩
  · rw [hfdef] at hp
    split_ifs at hp with hc
    · obtain rfl : π₁ p = n := mul_left_cancel₀ two_ne_zero (add_right_cancel hp)
      exact ⟨π₂ p, by rw [pair_unpair]; exact hc.1⟩
    · exact absurd hp.symm (two_mul_add_one_ne_two_mul _ _)

/-- `RangeInj → Σ⁰₁-CA`: a `Σ⁰₁` set is `{n | 2n + 1 ∈ range f}` for an injection `f`. -/
private lemma sigma01CA_of_rangeInj (h : RangeInj 𝔐) : Sigma01CA 𝔐 := by
  intro P hP
  obtain ⟨θ, hθ, hPθ⟩ := sigma01_normalForm₁ hP
  obtain ⟨Θ, hΘ, hθΘ⟩ := exists_set_pair hθ
  obtain ⟨f, hf, hinj, hfΘ⟩ := exists_inj_witness hΘ
  have key : {x | P x} = {n | 2 * n + 1 ∈ Set.range f} := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_range, hPθ, ← hθΘ, hfΘ]
  have hR := h f hf hinj
  rw [key]
  exact setOf_mem

/-- **[Simpson2009], Lemma III.1.3**, (1) ↔ (3): over `RCA₀`, arithmetical comprehension is
equivalent to the existence of the range of every injective function. -/
theorem aca_iff_rangeInj : ACA 𝔐 ↔ RangeInj 𝔐 :=
  ⟨fun h f hf _ ↦ h (fun x ↦ ∃ m, f m = x) (by rm_definability),
    fun h ↦ aca_iff_sigma01CA.2 (sigma01CA_of_rangeInj h)⟩

end RCA₀

/-- `ACA₀` is `RCA₀` plus the existence of ranges of injective functions. -/
theorem aca₀_iff_rangeInj (𝔐 : Model.{u}) : ACA₀ 𝔐 ↔ ∃ _ : RCA₀ 𝔐, RangeInj 𝔐 := by
  rw [aca₀_iff]
  exact ⟨fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.aca_iff_rangeInj.1 h⟩,
    fun ⟨hRCA, h⟩ ↦ ⟨hRCA, RCA₀.aca_iff_rangeInj.2 h⟩⟩

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- In `ACA₀` every arithmetical predicate is `Δ⁰₁` with parameters. -/
theorem deltaDefinable {k : ℕ} {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.Definable .arith P) :
    𝔐.DeltaDefinable 1 P :=
  RCA₀.deltaDefinable_of_sigma01CA (RCA₀.aca_iff_sigma01CA.1 arith_comprehension) h

/-- Arithmetical comprehension with the side condition found automatically. -/
theorem setOf_mem {P : 𝔐.N → Prop} (hP : 𝔐.DefinablePred .arith P := by rm_definability) :
    {x | P x} ∈ 𝔐.sets :=
  arith_comprehension P hP

/-- Arithmetical induction. -/
theorem induction {P : 𝔐.N → Prop} (zero : P 0) (succ : ∀ x, P x → P (x + 1)) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred .arith P := by rm_definability) : P x :=
  RCA₀.induction zero succ x (deltaDefinable hP).1

/-- Strong (course-of-values) arithmetical induction. -/
theorem strong_induction {P : 𝔐.N → Prop} (ind : ∀ x, (∀ y < x, P y) → P x) (x : 𝔐.N)
    (hP : 𝔐.DefinablePred .arith P := by rm_definability) : P x :=
  RCA₀.strong_induction ind x (deltaDefinable hP).1

/-- The arithmetical least number principle. -/
theorem least_number {P : 𝔐.N → Prop} {a : 𝔐.N} (ha : P a)
    (hP : 𝔐.DefinablePred .arith P := by rm_definability) : ∃ x, P x ∧ ∀ y < x, ¬P y :=
  RCA₀.least_number ha (deltaDefinable hP).1

/-- Arithmetical bounding. -/
theorem bounding {R : 𝔐.N → 𝔐.N → Prop} {a : 𝔐.N} (h : ∀ x < a, ∃ y, R x y)
    (hR : 𝔐.DefinableRel .arith R := by rm_definability) : ∃ b, ∀ x < a, ∃ y < b, R x y :=
  RCA₀.bounding h (deltaDefinable hR).1

/-- **Functions from least witnesses.** Let `R` be an arithmetical relation such that for every `k`
there is a `v` with `R k v`. Then the function that maps `k` to the least such `v` is a function of
the model. -/
theorem exists_fun_least {R : 𝔐.N → 𝔐.N → Prop} (h : ∀ k, ∃ v, R k v)
    (hR : 𝔐.DefinableRel .arith R := by rm_definability) :
    ∃ f ∈ 𝔐.funs, ∀ k, R k (f k) ∧ ∀ v < f k, ¬R k v := by
  have hl (k : 𝔐.N) : ∃ v, R k v ∧ ∀ w < v, ¬R k w :=
    have ⟨_, hv⟩ := h k
    least_number hv
  choose f hf hmin using hl
  exact ⟨f, RCA₀.fun_mem (RCA₀.definableFn_of_least hf hmin
    (deltaDefinable (by rm_definability)).1), fun k ↦ ⟨hf k, hmin k⟩⟩

/-- **Functions on a class.** Let `D` be an arithmetical class of numbers and `R` an arithmetical
relation such that for every `x` in `D` there is a `y` with `R x y`. Then some function `f` of the
model satisfies `R x (f x)` for every `x` in `D`. This `f` is defined on all numbers, but nothing is
said about its values outside `D`. -/
theorem exists_fun_of_forall_mem {D : 𝔐.N → Prop} {R : 𝔐.N → 𝔐.N → Prop}
    (h : ∀ x, D x → ∃ y, R x y) (hD : 𝔐.DefinablePred .arith D := by rm_definability)
    (hR : 𝔐.DefinableRel .arith R := by rm_definability) :
    ∃ f ∈ 𝔐.funs, ∀ x, D x → R x (f x) := by
  obtain ⟨f, hf, hfR⟩ := exists_fun_least (R := fun x y ↦ D x → R x y) fun x ↦ by
    by_cases hx : D x
    · exact (h x hx).imp fun _ hy _ ↦ hy
    · exact ⟨0, fun hx' ↦ absurd hx' hx⟩
  exact ⟨f, hf, fun x ↦ (hfR x).1⟩

/-- **Greedy construction.** Let `G` be an arithmetical property of finite sets that holds for `∅`.
Go through the numbers `0, 1, …` and put `i` into `X` if `G` still holds after adding `i` to the
numbers chosen so far. `ACA₀` proves that this set `X` exists. In the statement, `t n` is the part
of `X` below `n`, a finite set. It has the property `G` for every `n`, and a number `i` is missing
from `X` only if `t i ∪ {i}` does not have the property `G`. -/
theorem exists_greedy {G : 𝔐.N → Prop} (hG0 : G ∅)
    (hG : 𝔐.DefinablePred .arith G := by rm_definability) :
    ∃ X ∈ 𝔐.sets, ∃ t : 𝔐.N → 𝔐.N, (∀ n i, i ∈ t n ↔ i < n ∧ i ∈ X) ∧ (∀ n, G (t n)) ∧
      ∀ i, i ∉ X → ¬G (insert i (t i)) := by
  classical
  obtain ⟨S, hS, hSG⟩ : ∃ S ∈ 𝔐.sets, ∀ n y, ⟪n, y⟫ ∈ S ↔ G (insert n y) :=
    ⟨{p | G (insert (π₁ p) (π₂ p))}, setOf_mem, fun n y ↦ by simp⟩
  obtain ⟨t, ht, ht0, htS⟩ := RCA₀.primrec (∅ : 𝔐.N) (g := fun n y ↦
    if ⟪n, y⟫ ∈ S then insert n y else y)
  simp only [hSG] at htS
  have hlt (n : 𝔐.N) : ∀ i < t n, i ∈ t n → i < n := by
    refine RCA₀.induction (P := fun n ↦ ∀ i < t n, i ∈ t n → i < n) ?_ (fun n ih i _ hi ↦ ?_) n
    · rw [ht0]
      exact fun i _ hi ↦ absurd hi (by simp)
    · rw [htS] at hi
      split_ifs at hi
      · rcases mem_bitInsert_iff.1 hi with rfl | hi
        · exact lt_add_one _
        · exact (ih i (lt_of_mem hi) hi).trans (lt_add_one _)
      · exact (ih i (lt_of_mem hi) hi).trans (lt_add_one _)
  have hstep (n i : 𝔐.N) (hi : i < n) : i ∈ t (n + 1) ↔ i ∈ t n := by
    rw [htS]
    split_ifs
    · exact mem_bitInsert_iff.trans (or_iff_right hi.ne)
    · rfl
  have hstable (i d : 𝔐.N) : i ∈ t (i + 1 + d) ↔ i ∈ t (i + 1) := by
    refine RCA₀.induction (P := fun d ↦ i ∈ t (i + 1 + d) ↔ i ∈ t (i + 1)) (by simp)
      (fun d ih ↦ ?_) d
    rw [← _root_.add_assoc, hstep _ _ ((lt_add_one i).trans_le (by simp)), ih]
  refine ⟨{i | i ∈ t (i + 1)}, RCA₀.setOf_mem, t, fun n i ↦ ⟨fun hi ↦ ?_, fun ⟨hin, hi⟩ ↦ ?_⟩,
    fun n ↦ ?_, fun i hi h ↦ hi ?_⟩
  · have hin := hlt n i (lt_of_mem hi) hi
    obtain ⟨d, rfl⟩ := le_iff_exists_add.1 (succ_le_iff_lt.2 hin)
    exact ⟨hin, (hstable i d).1 hi⟩
  · obtain ⟨d, rfl⟩ := le_iff_exists_add.1 (succ_le_iff_lt.2 hin)
    exact (hstable i d).2 hi
  · refine induction (P := fun n ↦ G (t n)) (by rwa [ht0]) (fun n ih ↦ ?_) n
    rw [htS]
    split_ifs with h
    exacts [h, ih]
  · rw [Set.mem_ofPred_eq, htS, ite_eq_left h]
    exact mem_bitInsert_iff.2 (.inl rfl)

/-- Pigeonhole in `ACA₀`: if `g` takes values below `k` on the infinite set `Y`, some `x ∈ Y` has
infinitely many larger `z ∈ Y` with `g z = g x`. Otherwise each of the finitely many values `a < k`
is taken on a bounded part of `Y`, and arithmetical bounding bounds all of `Y`. -/
theorem exists_infinite_color {Y : Set 𝔐.N} (hY : Y ∈ 𝔐.sets) (hinf : IsInfinite Y)
    {g : 𝔐.N → 𝔐.N} (hg : g ∈ 𝔐.funs) {k : 𝔐.N} (hk : ∀ y ∈ Y, g y < k) :
    ∃ x ∈ Y, IsInfinite {z | z ∈ Y ∧ x < z ∧ g z = g x} := by
  by_contra! hne
  have hfin : ∀ a < k, ∃ b, ∀ z ∈ Y, g z = a → z < b := by
    intro a _
    by_cases hx : ∃ x ∈ Y, g x = a
    · obtain ⟨x, hxY, rfl⟩ := hx
      have h := hne x hxY
      simp only [IsInfinite, not_forall, not_exists, not_and, not_lt] at h
      obtain ⟨b, hb⟩ := h
      refine ⟨b + x + 1, fun z hz hgz ↦ lt_succ_iff_le.2 ?_⟩
      rcases lt_or_ge x z with hxz | hzx
      · exact (hb z ⟨hz, hxz, hgz⟩).trans le_self_add
      · exact hzx.trans le_add_self
    · exact ⟨0, fun z hz hgz ↦ absurd ⟨z, hz, hgz⟩ hx⟩
  obtain ⟨B, hB⟩ := ACA₀.bounding hfin (R := fun a b ↦ ∀ z ∈ Y, g z = a → z < b)
  obtain ⟨y, hyY, hBy⟩ := hinf B
  obtain ⟨b, hbB, hb⟩ := hB (g y) (hk y hyY)
  exact absurd ((hb y hyY rfl).trans hbB) (not_lt.2 hBy.le)

end ACA₀

/-! ### Schemes for all arithmetical formulas -/

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- Induction for all arithmetical formulas with parameters. -/
theorem inductionScheme : 𝔐.InductionScheme .arith :=
  fun _ hP zero succ x ↦ induction zero succ x hP

/-- The least number principle for all arithmetical formulas with parameters. -/
theorem leastNumberScheme : 𝔐.LeastNumberScheme .arith :=
  fun _ hP ⟨_, ha⟩ ↦ least_number ha hP

/-- Bounding for all arithmetical relations with parameters. -/
theorem boundingScheme : 𝔐.BoundingScheme .arith :=
  fun _ hR _ h ↦ bounding h hR

end ACA₀

/-! ### The fragments of the arithmetical hierarchy

The classes `Σ⁰ₙ`, `Π⁰ₙ` are contained in the arithmetical formulas, so the schemes above give
the fragments `IΣ⁰ₙ`, `IΠ⁰ₙ`, `BΣ⁰ₙ` of [`Theories.Induction`](##ReverseMath.Theories.Induction)
(and `LΣ⁰ₙ`, `LΠ⁰ₙ`, `BΠ⁰ₙ`, by the equivalences there). -/

variable (𝔐 : Model.{u}) [ACA₀ 𝔐] (n : ℕ)

/-- `ACA₀` proves `IΣ⁰ₙ`. -/
theorem iSigma0_of_aca₀ : ISigma0 n 𝔐 :=
  fun P hP ↦ ACA₀.inductionScheme P hP.arith_of_arithHier

/-- `ACA₀` proves `IΠ⁰ₙ`. -/
theorem iPi0_of_aca₀ : IPi0 n 𝔐 :=
  fun P hP ↦ ACA₀.inductionScheme P hP.arith_of_arithHier

/-- `ACA₀` proves `BΣ⁰ₙ`. -/
theorem bSigma0_of_aca₀ : BSigma0 n 𝔐 :=
  fun R hR ↦ ACA₀.boundingScheme R hR.arith_of_arithHier

/-- `ACA₀ ⊨ IΣ⁰ₙ`. -/
theorem aca₀_entails_iSigma0 : ACA₀ ⊨ₛ ISigma0 n := fun _ _ ↦ iSigma0_of_aca₀ _ n

/-- `ACA₀ ⊨ BΣ⁰ₙ`. -/
theorem aca₀_entails_bSigma0 : ACA₀ ⊨ₛ BSigma0 n := fun _ _ ↦ bSigma0_of_aca₀ _ n

end ReverseMath
