module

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
* `StrictRCA₀`: `RCA₀` as defined in [Simpson2009], Definition II.1.5, with strict formula
  classes.

## Main results

* `RCA₀.sigma01_normalForm`, `RCA₀.pi01_normalForm`: the normal forms.
* `rca₀_iff_strictRCA₀`: the two definitions of `RCA₀` have the same models.

## Implementation notes

The proof of the normal form is an induction on the formula. A block of existential quantifiers
is contracted into one, whose witness bounds the witnesses of the block, and bounding moves a
bounded universal quantifier inside an existential one. Only bounding for bounded relations
(`BΣ⁰₀`) is used, never induction, so the argument also applies inside Simpson's `RCA₀`, which
proves `BΣ⁰₀` from its strict `Σ⁰₁` induction.

## See also

* [`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy): generalized versus strict classes.
* [`Theories.Collection`](##ReverseMath.Theories.Collection): the same normal form at higher
  levels, under bounding.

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
parameters. -/
def StrictSigma01 {k : ℕ} (P : (Fin k → 𝔐.N) → Prop) : Prop :=
  ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚺⁰ 0) θ ∧ ∀ v, P v ↔ ∃ m, θ (m :> v)

/-- `P` is `Π⁰₁` in the strict sense of [Simpson2009]: `∀ m, θ` for a bounded `θ` with
parameters. -/
def StrictPi01 {k : ℕ} (P : (Fin k → 𝔐.N) → Prop) : Prop :=
  ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚷⁰ 0) θ ∧ ∀ v, P v ↔ ∀ m, θ (m :> v)

/-- Bounding for bounded relations (`BΣ⁰₀`), with parameters: the witnesses of a bounded
relation that is total on `[0, a)` are bounded. -/
private def BoundedCollection : Prop :=
  ∀ R : 𝔐.N → 𝔐.N → Prop, 𝔐.DefinableRel (𝚺⁰ 0) R →
    ∀ a, (∀ x < a, ∃ y, R x y) → ∃ b, ∀ x < a, ∃ y < b, R x y

variable {𝔐} {c : FormulaClass} {k m : ℕ}

/-- A term function in front of a vector of term functions. -/
private lemma TermFn.cons {f : (Fin k → 𝔐.N) → 𝔐.N} {g : Fin m → (Fin k → 𝔐.N) → 𝔐.N}
    (hf : TermFn f) (hg : ∀ i, TermFn (g i)) : ∀ i, TermFn fun v ↦ (f v :> fun j ↦ g j v) i :=
  Fin.cases hf hg

/-- A term function read at the tail of the variables. -/
private lemma TermFn.tail {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : TermFn f) :
    TermFn fun w : Fin (k + 1) → 𝔐.N ↦ f fun i ↦ w i.succ := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨Rew.bShift t, fun w ↦ by simp [ht, Semiterm.val_bShift']⟩

/-- A definable relation read at two term functions. -/
private lemma DefinableRel.comp_termFn {R : 𝔐.N → 𝔐.N → Prop} (hR : 𝔐.DefinableRel c R)
    {f g : (Fin k → 𝔐.N) → 𝔐.N} (hf : TermFn f) (hg : TermFn g) :
    𝔐.Definable c fun v ↦ R (f v) (g v) := by
  refine hR.comp (t := ![f, g]) fun i ↦ ?_
  match i with
  | 0 => exact hf
  | 1 => exact hg

/-- Strict `Σ⁰₁` predicates are `Σ⁰₁`. -/
lemma StrictSigma01.definable {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.StrictSigma01 P) :
    𝔐.Definable (𝚺⁰ 1) P := by
  obtain ⟨θ, hθ, hP⟩ := h
  refine (Definable.exs (P' := fun m v ↦ θ (m :> v)) one_pos ?_).of_iff fun v ↦ (hP v).symm
  exact hθ.arithHier_zero.of_iff fun w ↦ by simp

/-- Strict `Π⁰₁` predicates are `Π⁰₁`. -/
lemma StrictPi01.definable {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.StrictPi01 P) :
    𝔐.Definable (𝚷⁰ 1) P := by
  obtain ⟨θ, hθ, hP⟩ := h
  refine (Definable.all (P' := fun m v ↦ θ (m :> v)) one_pos ?_).of_iff fun v ↦ (hP v).symm
  exact hθ.arithHier_zero.of_iff fun w ↦ by simp

namespace StrictSigma01

variable {P Q : (Fin k → 𝔐.N) → Prop}

private lemma of_iff (h : 𝔐.StrictSigma01 P) (e : ∀ v, P v ↔ Q v) : 𝔐.StrictSigma01 Q := by
  obtain ⟨θ, hθ, hP⟩ := h
  exact ⟨θ, hθ, fun v ↦ (e v).symm.trans (hP v)⟩

/-- Bounded predicates are strict `Σ⁰₁`, with a dummy witness. -/
private lemma of_definable (h : 𝔐.Definable (𝚺⁰ 0) P) : 𝔐.StrictSigma01 P :=
  ⟨fun w ↦ P fun i ↦ w i.succ, h.comp_var Fin.succ, fun v ↦ by simp⟩

private lemma or (hP : 𝔐.StrictSigma01 P) (hQ : 𝔐.StrictSigma01 Q) :
    𝔐.StrictSigma01 fun v ↦ P v ∨ Q v := by
  obtain ⟨θ₁, hθ₁, hP⟩ := hP
  obtain ⟨θ₂, hθ₂, hQ⟩ := hQ
  exact ⟨fun w ↦ θ₁ w ∨ θ₂ w, hθ₁.or hθ₂, fun v ↦ by simp [hP, hQ, exists_or]⟩

/-- A bounded universal quantifier is moved inside the existential one by bounding. -/
private lemma ball (hB : 𝔐.BoundedCollection) {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : TermFn f)
    {Q : (Fin (k + 1) → 𝔐.N) → Prop} (h : 𝔐.StrictSigma01 Q) :
    𝔐.StrictSigma01 fun v ↦ ∀ x < f v, Q (x :> v) := by
  obtain ⟨θ, hθ, hQ⟩ := h
  refine ⟨fun w ↦ ∀ x < f (fun i ↦ w i.succ), ∃ y < w 0, θ (y :> x :> fun i ↦ w i.succ), ?_,
    fun v ↦ ?_⟩
  · refine .ball hf.tail <| .bexs (.var _) ?_
    exact hθ.comp (TermFn.cons (.var 0) <| TermFn.cons (.var 1) fun i ↦ .var i.succ.succ.succ)
  · simp only [hQ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · refine hB _ ?_ _
      exact hθ.comp (TermFn.cons (.var 1) <| TermFn.cons (.var 0) fun i ↦ .const (v i))
    · rintro ⟨b, hb⟩ x hx
      obtain ⟨y, -, hy⟩ := hb x hx
      exact ⟨y, hy⟩

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- Two witnesses are contracted into one, which bounds both. -/
private lemma and (hP : 𝔐.StrictSigma01 P) (hQ : 𝔐.StrictSigma01 Q) :
    𝔐.StrictSigma01 fun v ↦ P v ∧ Q v := by
  obtain ⟨θ₁, hθ₁, hP⟩ := hP
  obtain ⟨θ₂, hθ₂, hQ⟩ := hQ
  refine ⟨fun w ↦ ∃ a < w 0, ∃ b < w 0,
    θ₁ (a :> fun i ↦ w i.succ) ∧ θ₂ (b :> fun i ↦ w i.succ), ?_, fun v ↦ ?_⟩
  · refine .bexs (.var 0) <| .bexs (.var _) <| .and ?_ ?_
    · exact hθ₁.comp (TermFn.cons (.var 1) fun i ↦ .var i.succ.succ.succ)
    · exact hθ₂.comp (TermFn.cons (.var 0) fun i ↦ .var i.succ.succ.succ)
  · simp only [hP, hQ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      exact ⟨a + b + 1, a, lt_succ_iff_le.mpr le_self_add, b, lt_succ_iff_le.mpr le_add_self,
        ha, hb⟩
    · rintro ⟨-, a, -, b, -, ha, hb⟩
      exact ⟨⟨a, ha⟩, ⟨b, hb⟩⟩

/-- An unbounded existential quantifier is absorbed into the witness. -/
private lemma exs {Q : (Fin (k + 1) → 𝔐.N) → Prop} (h : 𝔐.StrictSigma01 Q) :
    𝔐.StrictSigma01 fun v ↦ ∃ x, Q (x :> v) := by
  obtain ⟨θ, hθ, hQ⟩ := h
  refine ⟨fun w ↦ ∃ x < w 0, ∃ y < w 0, θ (y :> x :> fun i ↦ w i.succ), ?_, fun v ↦ ?_⟩
  · refine .bexs (.var 0) <| .bexs (.var _) ?_
    exact hθ.comp (TermFn.cons (.var 0) <| TermFn.cons (.var 1) fun i ↦ .var i.succ.succ.succ)
  · simp only [hQ, Matrix.cons_val_zero, Matrix.cons_val_succ]
    constructor
    · rintro ⟨x, y, hy⟩
      exact ⟨x + y + 1, x, lt_succ_iff_le.mpr le_self_add, y, lt_succ_iff_le.mpr le_add_self, hy⟩
    · rintro ⟨-, x, -, y, -, hy⟩
      exact ⟨x, y, hy⟩

end StrictSigma01

/-- Bounded formulas define bounded predicates. -/
private lemma definable_realize_of_isBounded {φ : 𝔐.Formula k} (h : IsBounded φ) :
    𝔐.Definable (𝚺⁰ 0) (𝔐.Realize φ) :=
  ⟨φ, .bounded _ _ h, fun _ ↦ Iff.rfl⟩

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- The induction behind the normal form. The levels and polarities reachable from `Σ⁰₁` are
`Σ⁰₁` itself and `Π⁰₀`, whose formulas are bounded. -/
private lemma strictSigma01_realize_aux (hB : 𝔐.BoundedCollection) {Γ : Polarity} {s n : ℕ}
    {φ : 𝔐.Formula n} (h : IsArithHier Γ s φ) :
    (s = 0 → IsBounded φ) ∧ (Γ = 𝚺 → s = 1 → 𝔐.StrictSigma01 (𝔐.Realize φ)) := by
  induction h with
  | bounded _ _ h =>
    exact ⟨fun _ ↦ h, fun _ _ ↦ .of_definable (definable_realize_of_isBounded h)⟩
  | and _ _ ih₁ ih₂ =>
    refine ⟨fun hs ↦ .and (ih₁.1 hs) (ih₂.1 hs), fun hΓ hs ↦ ?_⟩
    exact ((ih₁.2 hΓ hs).and (ih₂.2 hΓ hs)).of_iff fun v ↦ realize_and.symm
  | or _ _ ih₁ ih₂ =>
    refine ⟨fun hs ↦ .or (ih₁.1 hs) (ih₂.1 hs), fun hΓ hs ↦ ?_⟩
    exact ((ih₁.2 hΓ hs).or (ih₂.2 hΓ hs)).of_iff fun v ↦ realize_or.symm
  | ball ht _ ih =>
    refine ⟨fun hs ↦ .ball ht (ih.1 hs), fun hΓ hs ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    exact (StrictSigma01.ball hB ⟨t, fun _ ↦ rfl⟩ (ih.2 hΓ hs)).of_iff fun v ↦ by simp
  | @bexs _ _ n _ t ht _ ih =>
    refine ⟨fun hs ↦ .bexs ht (ih.1 hs), fun hΓ hs ↦ ?_⟩
    have hlt : 𝔐.StrictSigma01 fun w : Fin (n + 1) → 𝔐.N ↦ w 0 < termVal t w :=
      .of_definable (.lt (.var 0) ⟨t, fun _ ↦ rfl⟩)
    exact (hlt.and (ih.2 hΓ hs)).exs.of_iff fun v ↦ by simp
  | exs _ ih => exact ⟨nofun, fun _ hs ↦ (ih.2 rfl hs).exs.of_iff fun v ↦ realize_exs.symm⟩
  | sigma _ ih =>
    refine ⟨nofun, fun _ hs ↦ ?_⟩
    exact ⟨_, definable_realize_of_isBounded (ih.1 (by omega)), fun v ↦ realize_exs⟩
  | dummy_sigma => exact ⟨nofun, fun _ hs ↦ by omega⟩
  | all | pi | dummy_pi => exact ⟨nofun, nofun⟩

/-- With `BΣ⁰₀`, a `Σ⁰₁` predicate is strict `Σ⁰₁`. -/
private lemma strictSigma01_of_definable (hB : 𝔐.BoundedCollection)
    {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.Definable (𝚺⁰ 1) P) : 𝔐.StrictSigma01 P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ((strictSigma01_realize_aux hB hφ).2 rfl rfl).of_iff fun v ↦ (hP v).symm

/-- With `BΣ⁰₀`, a `Π⁰₁` predicate is strict `Π⁰₁`. -/
private lemma strictPi01_of_definable (hB : 𝔐.BoundedCollection)
    {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.Definable (𝚷⁰ 1) P) : 𝔐.StrictPi01 P := by
  obtain ⟨θ, hθ, hP⟩ := strictSigma01_of_definable hB h.not_sigma
  exact ⟨fun w ↦ ¬θ w, hθ.not, fun v ↦ by rw [← not_exists, ← hP, not_not]⟩

end Model

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {k : ℕ}

/-- `BΣ⁰₀` is a special case of `BΣ⁰₁`. -/
private lemma boundedCollection : 𝔐.BoundedCollection :=
  fun _ hR _ h ↦ bounding h hR.arithHier_zero

/-- **`Σ⁰₁` normal form.** In a model of `RCA₀`, a `Σ⁰₁` predicate (bounded quantifiers allowed
anywhere) is `∃ m, θ` for a bounded `θ`: it is `Σ⁰₁` in the strict sense of [Simpson2009]. -/
theorem sigma01_normalForm {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.Definable (𝚺⁰ 1) P) :
    ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚺⁰ 0) θ ∧ ∀ v, P v ↔ ∃ m, θ (m :> v) :=
  Model.strictSigma01_of_definable boundedCollection h

/-- **`Π⁰₁` normal form**, dually. -/
theorem pi01_normalForm {P : (Fin k → 𝔐.N) → Prop} (h : 𝔐.Definable (𝚷⁰ 1) P) :
    ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚷⁰ 0) θ ∧ ∀ v, P v ↔ ∀ m, θ (m :> v) :=
  Model.strictPi01_of_definable boundedCollection h

/-- The normal form for a unary predicate. -/
theorem sigma01_normalForm₁ {P : 𝔐.N → Prop} (h : 𝔐.DefinablePred (𝚺⁰ 1) P) :
    ∃ θ : 𝔐.N → 𝔐.N → Prop, 𝔐.DefinableRel (𝚺⁰ 0) θ ∧ ∀ n, P n ↔ ∃ m, θ n m := by
  obtain ⟨θ, hθ, hP⟩ := sigma01_normalForm h
  refine ⟨fun n m ↦ θ ![m, n], ?_, fun n ↦ hP ![n]⟩
  exact hθ.comp (Model.TermFn.cons (.var 1) (Model.TermFn.cons (.var 0) nofun))

end RCA₀

/-- `RCA₀` as in [Simpson2009], Definition II.1.5, with its strict formula classes: induction
for strict `Σ⁰₁` predicates and comprehension for predicates both strict `Σ⁰₁` and strict `Π⁰₁`. The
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

/-- `BΣ⁰₀` from strict `Σ⁰₁` induction, on `∃ b, c ≤ a → ∀ x < c, ∃ y < b, R x y`. -/
private lemma boundedCollection : 𝔐.BoundedCollection := by
  intro R hR a h
  have hind : 𝔐.StrictSigma01 (k := 1) fun v ↦ ∃ b, v 0 ≤ a → ∀ x < v 0, ∃ y < b, R x y :=
    ⟨fun w ↦ w 1 ≤ a → ∀ x < w 1, ∃ y < w 0, R x y,
      .imp_sigma (.le (.var 1) (.const a))
        (.ball (.var 1) (.bexs (.var _) (hR.comp_termFn (.var 1) (.var 0)))),
      fun _ ↦ Iff.rfl⟩
  have key : ∀ c, ∃ b, c ≤ a → ∀ x < c, ∃ y < b, R x y := by
    refine sigma01_induction _ hind ⟨0, fun _ x hx ↦ absurd hx (by simp)⟩ ?_
    rintro c ⟨b, hb⟩
    by_cases hca : c < a
    · obtain ⟨y, hy⟩ := h c hca
      refine ⟨b + (y + 1), fun _ x hx ↦ ?_⟩
      rcases (lt_succ_iff_le.mp hx).lt_or_eq with hx | rfl
      · obtain ⟨z, hz, hRz⟩ := hb hca.le x hx
        exact ⟨z, hz.trans_le le_self_add, hRz⟩
      · exact ⟨y, (lt_add_one y).trans_le le_add_self, hy⟩
    · exact ⟨0, fun hc ↦ absurd (succ_le_iff_lt.mp hc) hca⟩
  obtain ⟨b, hb⟩ := key a
  exact ⟨b, hb le_rfl⟩

end StrictRCA₀

/-- The library's `RCA₀` (generalized hierarchy) and that of [Simpson2009] (strict hierarchy)
have the same models. -/
theorem rca₀_iff_strictRCA₀ (𝔐 : Model.{u}) : RCA₀ 𝔐 ↔ StrictRCA₀ 𝔐 := by
  refine ⟨fun _ ↦ ⟨RCA₀.basic, fun P hP ↦ RCA₀.sigma01_induction P hP.definable,
    fun P hσ hπ ↦ RCA₀.delta01_comprehension P hσ.definable hπ.definable⟩, fun _ ↦ ?_⟩
  have hB : 𝔐.BoundedCollection := StrictRCA₀.boundedCollection
  exact ⟨StrictRCA₀.basic,
    fun P hP ↦ StrictRCA₀.sigma01_induction P (Model.strictSigma01_of_definable hB hP),
    fun P hσ hπ ↦ StrictRCA₀.delta01_comprehension P (Model.strictSigma01_of_definable hB hσ)
      (Model.strictPi01_of_definable hB hπ)⟩

end ReverseMath
