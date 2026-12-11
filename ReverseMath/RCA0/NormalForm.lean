module

public import ReverseMath.Model.DefinableFn
public import ReverseMath.Theories.Collection
public import ReverseMath.RCA0.Functions

/-!
# The `Σ⁰₁` normal form

This library's arithmetical hierarchy allows bounded quantifiers anywhere
([`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy)). The strict `Σ⁰₁` formulas of
[Simpson2009] are `∃ m, θ` with `θ` bounded. In a model of `RCA₀` the two agree, with parameters:
every `Σ⁰₁` predicate in the generalized sense is `∃ m, θ` for a bounded `θ`. As a consequence,
`RCA₀` has the same models in both conventions.

## Main definitions

* `Model.StrictSigma01`, `Model.StrictPi01`: `Σ⁰₁` and `Π⁰₁` in Simpson's strict sense.
  `StrictSigma01` is the level-`0` case of
  [`Model.SigmaNormalForm`](##ReverseMath.Model.SigmaNormalForm).
* `StrictRCA₀`: `RCA₀` as defined in [Simpson2009], Definition II.1.5, with strict formula classes.

## Main results

* `RCA₀.sigma01_normalForm`, `RCA₀.pi01_normalForm`: the normal forms.
* `RCA₀.exists_set_pair`: a bounded relation is coded by a set of pairs.
* `RCA₀.exists_set_proj`: a `Σ⁰₁` predicate is the projection of a set of the model.
* `RCA₀.exists_fun_of_sigma01`: a `Σ⁰₁` relation `R` with `∀ n, ∃ m, R n m` contains a function of
  the model.
* `RCA₀.exists_range_eq_of_sigma01`: a nonempty `Σ⁰₁` predicate is the range of a function of the
  model.
* `rca₀_iff_strictRCA₀`: the two definitions of `RCA₀` have the same models.

## Implementation notes

The normal form at level `1` is the case `s = 0` of
[`Model.SigmaNormalForm.of_definable`](##ReverseMath.Model.SigmaNormalForm.of_definable), which
needs only bounding for bounded relations (`BΠ⁰₀`), never induction. So the argument also applies
inside Simpson's `RCA₀`, which proves `BΠ⁰₀` from its strict `Σ⁰₁` induction
(`Model.bounding_of_induction`).

## See also

* [`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy): generalized versus strict classes.
* [`Theories.Collection`](##ReverseMath.Theories.Collection): the normal form at all levels, under
  bounding.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable (𝔐 : Model.{u})

/-- `P` is `Σ⁰₁` in the strict sense of [Simpson2009]: `∃ m, θ` for a bounded `θ` with
parameters (bounded formulas are `Π⁰₀ = Σ⁰₀`). -/
abbrev StrictSigma01 {k : ℕ} (P : (Fin k → 𝔐.N) → Prop) : Prop := 𝔐.SigmaNormalForm 0 P

/-- `P` is `Π⁰₁` in the strict sense of [Simpson2009]: `∀ m, θ` for a bounded `θ` with
parameters. -/
def StrictPi01 {k : ℕ} (P : (Fin k → 𝔐.N) → Prop) : Prop :=
  ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚷⁰ 0) θ ∧ ∀ v, P v ↔ ∀ m, θ (m :> v)

variable {𝔐} {k : ℕ}

/-- Strict `Σ⁰₁` predicates are `Σ⁰₁`. -/
lemma StrictSigma01.definable {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.StrictSigma01 P) :
    𝔐.Definable (𝚺⁰ 1) P :=
  SigmaNormalForm.definable h

/-- Strict `Π⁰₁` predicates are `Π⁰₁`. -/
lemma StrictPi01.definable {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.StrictPi01 P) :
    𝔐.Definable (𝚷⁰ 1) P := by
  obtain ⟨θ, hθ, hP⟩ := h
  refine (Definable.all (P' := fun m v ↦ θ (m :> v)) one_pos ?_).of_iff fun v ↦ (hP v).symm
  exact hθ.arithHier_zero.of_iff fun w ↦ by simp

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- With `BΠ⁰₀`, a `Σ⁰₁` predicate is strict `Σ⁰₁`. -/
lemma strictSigma01_of_definable (hB : BPi0 0 𝔐) {P : (Fin k → 𝔐.N) → Prop}
    (h : 𝔐.Definable (𝚺⁰ 1) P) : 𝔐.StrictSigma01 P :=
  SigmaNormalForm.of_definable hB h

/-- With `BΠ⁰₀`, a `Π⁰₁` predicate is strict `Π⁰₁`. -/
lemma strictPi01_of_definable (hB : BPi0 0 𝔐) {P : (Fin k → 𝔐.N) → Prop}
    (h : 𝔐.Definable (𝚷⁰ 1) P) : 𝔐.StrictPi01 P := by
  obtain ⟨θ, hθ, hP⟩ := strictSigma01_of_definable hB h.not_sigma
  exact ⟨fun w ↦ ¬θ w, hθ.not.arithHier_zero, fun v ↦ by rw [← not_exists, ← hP, not_not]⟩

end Model

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {k : ℕ}

/-- `RCA₀` proves `BΠ⁰₀`, as `BΣ⁰₁ ↔ BΠ⁰₀`. -/
private lemma bPi0_zero : BPi0 0 𝔐 := BSigma0.bPi0_pred (bSigma0_one 𝔐)

/-- **`Σ⁰₁` normal form.** In a model of `RCA₀`, a `Σ⁰₁` predicate (bounded quantifiers allowed
anywhere) is `∃ m, θ` for a bounded `θ`: it is `Σ⁰₁` in the strict sense of [Simpson2009]. -/
theorem sigma01_normalForm {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.Definable (𝚺⁰ 1) P) :
    ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚺⁰ 0) θ ∧ ∀ v, P v ↔ ∃ m, θ (m :> v) :=
  let ⟨θ, hθ, hP⟩ := Model.strictSigma01_of_definable bPi0_zero h
  ⟨θ, hθ.arithHier_zero, hP⟩

/-- **`Π⁰₁` normal form**, dually. -/
theorem pi01_normalForm {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.Definable (𝚷⁰ 1) P) :
    ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚷⁰ 0) θ ∧ ∀ v, P v ↔ ∀ m, θ (m :> v) :=
  Model.strictPi01_of_definable bPi0_zero h

/-- The normal form for a unary predicate. -/
theorem sigma01_normalForm₁ {P : 𝔐.N → Prop} (h : 𝔐.DefinablePred (𝚺⁰ 1) P) :
    ∃ θ : 𝔐.N → 𝔐.N → Prop, 𝔐.DefinableRel (𝚺⁰ 0) θ ∧ ∀ n, P n ↔ ∃ m, θ n m := by
  obtain ⟨θ, hθ, hP⟩ := sigma01_normalForm h
  refine ⟨fun n m ↦ θ ![m, n], ?_, fun n ↦ hP ![n]⟩
  exact hθ.comp (Model.TermFn.cons (.var 1) (Model.TermFn.cons (.var 0) nofun))

/-- A bounded relation `θ` is coded by a set of pairs: `⟪n, m⟫ ∈ A ↔ θ n m`. -/
theorem exists_set_pair {θ : 𝔐.N → 𝔐.N → Prop} (hθ : 𝔐.DefinableRel (𝚺⁰ 0) θ) :
    ∃ A ∈ 𝔐.sets, ∀ n m, ⟪n, m⟫ ∈ A ↔ θ n m :=
  ⟨{p | θ (π₁ p) (π₂ p)}, setOf_mem, fun n m ↦ by simp⟩

/-- A `Σ⁰₁` predicate is the projection of a set of the model: `P n ↔ ∃ w, ⟪n, w⟫ ∈ A`. -/
theorem exists_set_proj {P : 𝔐.N → Prop} (hP : 𝔐.DefinablePred (𝚺⁰ 1) P := by rm_definability) :
    ∃ A ∈ 𝔐.sets, ∀ n, P n ↔ ∃ w, ⟪n, w⟫ ∈ A := by
  obtain ⟨θ, hθ, h⟩ := sigma01_normalForm₁ hP
  obtain ⟨A, hA, hAθ⟩ := exists_set_pair hθ
  exact ⟨A, hA, fun n ↦ (h n).trans (exists_congr fun w ↦ (hAθ n w).symm)⟩

/-- If a `Σ⁰₁` property `Q` holds for some number `x₀`, the numbers with this property are the range
of a function `e` of the model (compare [Simpson2009], Lemma II.3.7). So the model can enumerate
them, although they need not form a set of the model.

With `Q x ↔ ∃ w, ⟪x, w⟫ ∈ B` for a set `B`, the function `e` maps every pair `⟪x, w⟫ ∈ B` to `x`,
and all other numbers to `x₀`. -/
theorem exists_range_eq_of_sigma01 {Q : 𝔐.N → Prop} (h : ∃ x, Q x)
    (hQ : 𝔐.DefinablePred (𝚺⁰ 1) Q := by rm_definability) :
    ∃ e ∈ 𝔐.funs, ∀ x, Q x ↔ ∃ z, e z = x := by
  classical
  obtain ⟨x₀, hx₀⟩ := h
  obtain ⟨B, hB, hBQ⟩ := exists_set_proj hQ
  refine ⟨fun z ↦ if z ∈ B ∧ Q (π₁ z) then π₁ z else x₀, ?_, fun x ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · have h (z : 𝔐.N) : z ∈ B ∧ Q (π₁ z) ↔ z ∈ B := and_iff_left_of_imp fun hz ↦
      (hBQ _).2 ⟨π₂ z, by simpa using hz⟩
    simp only [h]
    exact fun_mem (.ite ⟨by rm_definability, by rm_definability⟩ (by rm_definability)
      (.const x₀))
  · obtain ⟨w, hw⟩ := (hBQ x).1 hx
    exact ⟨⟪x, w⟫, by simp [hw, hx]⟩
  · rintro ⟨z, rfl⟩
    dsimp only
    split_ifs with hz
    · exact hz.2
    · exact hx₀

/-- **`Σ⁰₁` selection**: if `R` is `Σ⁰₁` and every `n` has some `m` with `R n m`, then a function
`f` of the model has `R n (f n)` for all `n`. With `R n m ↔ ∃ w, ⟪⟪n, m⟫, w⟫ ∈ A` for a set `A`,
the function finds the least pair `⟪m, w⟫` with `⟪⟪n, m⟫, w⟫ ∈ A` and returns `m`. -/
theorem exists_fun_of_sigma01 {R : 𝔐.N → 𝔐.N → Prop} (h : ∀ n, ∃ m, R n m)
    (hR : 𝔐.DefinableRel (𝚺⁰ 1) R := by rm_definability) : ∃ f ∈ 𝔐.funs, ∀ n, R n (f n) := by
  obtain ⟨A, hA, hAR⟩ := exists_set_proj (P := fun p ↦ R (π₁ p) (π₂ p))
  have hl (n : 𝔐.N) : ∃ p, ⟪⟪n, π₁ p⟫, π₂ p⟫ ∈ A ∧ ∀ p' < p, ¬⟪⟪n, π₁ p'⟫, π₂ p'⟫ ∈ A := by
    obtain ⟨m, hm⟩ := h n
    obtain ⟨w, hw⟩ := (hAR ⟪n, m⟫).1 (by simpa using hm)
    exact least_number (P := fun p ↦ ⟪⟪n, π₁ p⟫, π₂ p⟫ ∈ A) (a := ⟪m, w⟫) (by simpa using hw)
  choose g hg hgmin using hl
  have hgf : g ∈ 𝔐.funs := fun_mem (hf := definableFn_of_least
    (P := fun n p ↦ ⟪⟪n, π₁ p⟫, π₂ p⟫ ∈ A) hg hgmin)
  exact ⟨fun n ↦ π₁ (g n), fun_mem, fun n ↦ by simpa using (hAR ⟪n, π₁ (g n)⟫).2 ⟨_, hg n⟩⟩

end RCA₀

/-- `RCA₀` as in [Simpson2009], Definition II.1.5, with its strict formula classes: induction for
strict `Σ⁰₁` predicates and comprehension for predicates both strict `Σ⁰₁` and strict `Π⁰₁`. The
basic axioms are Foundation's `𝗣𝗔⁻`, as for `RCA₀`. -/
class StrictRCA₀ (𝔐 : Model.{u}) : Prop where
  /-- The first-order part satisfies the basic axioms `𝗣𝗔⁻`. -/
  basic : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻
  /-- Induction for strict `Σ⁰₁` predicates. -/
  sigma01_induction : ∀ P : 𝔐.N → Prop, 𝔐.StrictSigma01 (k := 1) (fun v ↦ P (v 0)) →
    P 0 → (∀ x, P x → P (x + 1)) → ∀ x, P x
  /-- Comprehension for predicates that are both strict `Σ⁰₁` and strict `Π⁰₁`. -/
  delta01_comprehension : ∀ P : 𝔐.N → Prop, 𝔐.StrictSigma01 (k := 1) (fun v ↦ P (v 0)) →
    𝔐.StrictPi01 (k := 1) (fun v ↦ P (v 0)) → {x | P x} ∈ 𝔐.sets

/-- The first-order part of a model of `RCA₀` in the sense of [Simpson2009] satisfies the basic
axioms. -/
instance (𝔐 : Model.{u}) [StrictRCA₀ 𝔐] : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := StrictRCA₀.basic

namespace StrictRCA₀

variable {𝔐 : Model.{u}} [StrictRCA₀ 𝔐]

/-- `BΠ⁰₀` from strict `Σ⁰₁` induction: the induction formula of `Model.bounding_of_induction`,
`∃ b, c ≤ a → ∀ x < c, ∃ y < b, R x y`, is strict `Σ⁰₁` for a bounded `R`. -/
private lemma bPi0_zero : BPi0 0 𝔐 := by
  intro R hR a h
  refine Model.bounding_of_induction h fun Q hQ zero succ ↦ ?_
  have hθ : 𝔐.Definable (𝚷⁰ 0) fun w : Fin 2 → 𝔐.N ↦ w 1 ≤ a → ∀ x < w 1, ∃ y < w 0, R x y :=
    .imp_pi (.le (.var 1) (.const a)) hR.ball_bexs
  exact sigma01_induction Q ⟨_, hθ, fun v ↦ hQ (v 0)⟩ zero succ

end StrictRCA₀

/-- The library's `RCA₀` (generalized hierarchy) and that of [Simpson2009] (strict hierarchy)
have the same models. -/
theorem rca₀_iff_strictRCA₀ (𝔐 : Model.{u}) : RCA₀ 𝔐 ↔ StrictRCA₀ 𝔐 := by
  refine ⟨fun _ ↦ ⟨RCA₀.basic, fun P hP ↦ RCA₀.sigma01_induction P hP.definable,
    fun P hσ hπ ↦ RCA₀.delta01_comprehension P hσ.definable hπ.definable⟩, fun _ ↦ ?_⟩
  have hB : BPi0 0 𝔐 := StrictRCA₀.bPi0_zero
  exact ⟨StrictRCA₀.basic,
    fun P hP ↦ StrictRCA₀.sigma01_induction P (Model.strictSigma01_of_definable hB hP),
    fun P hσ hπ ↦ StrictRCA₀.delta01_comprehension P (Model.strictSigma01_of_definable hB hσ)
      (Model.strictPi01_of_definable hB hπ)⟩

end ReverseMath
