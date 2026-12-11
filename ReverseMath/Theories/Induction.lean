module

public import ReverseMath.Theories.Basic
public import ReverseMath.Model.FirstOrder

/-!
# Induction, least number and bounding schemes

The fragments of arithmetical induction, the least number principle and bounding (collection) of the
arithmetical hierarchy, as properties of a model `𝔐` ([HajekPudlak1993], Ch. I.2; [Simpson2009],
Definition II.1.3). All schemes allow parameters (number and set parameters of `𝔐`).

| principle | scheme |
|---|---|
| `ISigma0 n`, `IPi0 n` | induction for `Σ⁰ₙ`, `Π⁰ₙ` formulas (`IΣ⁰ₙ`, `IΠ⁰ₙ`) |
| `LSigma0 n`, `LPi0 n` | least number principle for `Σ⁰ₙ`, `Π⁰ₙ` formulas (`LΣ⁰ₙ`, `LΠ⁰ₙ`) |
| `BSigma0 n`, `BPi0 n` | bounding for `Σ⁰ₙ`, `Π⁰ₙ` relations (`BΣ⁰ₙ`, `BΠ⁰ₙ`) |

The model is the last argument, as for `ACA`, so that `ISigma0 1` is a property of models and
`RCA₀ ⊨ₛ ISigma0 1` makes sense. The schemes `Model.InductionScheme`, `Model.LeastNumberScheme` and
`Model.BoundingScheme` for an arbitrary class are in
[`Theories.Basic`](##ReverseMath.Theories.Basic).

## Main results

* `iSigma0_iff_iPi0`, `iSigma0_iff_lPi0`, `iPi0_iff_lSigma0`, `iSigma0_iff_lSigma0`: over `𝗣𝗔⁻`
  and for every `n` (also `n = 0`),
  `IΣ⁰ₙ ↔ IΠ⁰ₙ ↔ LΣ⁰ₙ ↔ LΠ⁰ₙ` ([HajekPudlak1993], Ch. I.2).
* `Model.InductionScheme.strong`: strong (course-of-values) induction for the same class.
* `ISigma0.bSigma0`: `IΣ⁰ₙ → BΣ⁰ₙ` for `n ≥ 1`. The core, `Model.bounding_of_induction`, is
  reused for Simpson's strict `Σ⁰₁` induction
  ([`StrictRCA₀`](##ReverseMath.StrictRCA₀)).
* `ISigma0.mono`, `IPi0.mono`, `BSigma0.mono`, `BPi0.mono`, `BSigma0.bPi0_pred`: monotonicity
  in `n`.
* `iSigma0_one`, `bSigma0_one`: `RCA₀` proves `IΣ⁰₁` and `BΣ⁰₁`.
* `ISigma0.models_ISigma`: the first-order part of a model of `IΣ⁰ₙ` satisfies Foundation's `𝗜𝚺ₙ`.

## Implementation notes

The classes `Σ⁰ₙ`, `Π⁰ₙ` are the library's generalized ones, with bounded quantifiers anywhere
([`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy)). For `n ≥ 2` they are larger than the
strict classes of [Simpson2009] unless
`BΣ⁰ₙ` holds. All statements below are for the generalized classes. The proofs only use closure
of the classes under `∧`, `∨`, bounded quantifiers and the duality `Σ⁰ₙ ↔ Π⁰ₙ` by negation, so
they are also valid for the strict classes wherever the strict classes have these closure
properties; they do not use any other axiom, which is why the equivalences hold over `𝗣𝗔⁻`.

## See also

* [`Theories.Collection`](##ReverseMath.Theories.Collection): the converse implications and the
  relations between `BΣ⁰ₙ₊₁`, `BΠ⁰ₙ` and `IΣ⁰ₙ`.
* [`Principles.ACA`](##ReverseMath.Principles.ACA): `ACA₀` proves all of these schemes.
* [`Theories.Basic`](##ReverseMath.Theories.Basic): the schemes `InductionScheme`, … and `RCA₀`.

## References

* [HajekPudlak1993]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- `IΣ⁰ₙ`: induction for `Σ⁰ₙ` formulas with parameters. -/
def ISigma0 (n : ℕ) (𝔐 : Model.{u}) : Prop := 𝔐.InductionScheme (𝚺⁰ n)

/-- `IΠ⁰ₙ`: induction for `Π⁰ₙ` formulas with parameters. -/
def IPi0 (n : ℕ) (𝔐 : Model.{u}) : Prop := 𝔐.InductionScheme (𝚷⁰ n)

/-- `LΣ⁰ₙ`: the least number principle for `Σ⁰ₙ` formulas with parameters. -/
def LSigma0 (n : ℕ) (𝔐 : Model.{u}) : Prop := 𝔐.LeastNumberScheme (𝚺⁰ n)

/-- `LΠ⁰ₙ`: the least number principle for `Π⁰ₙ` formulas with parameters. -/
def LPi0 (n : ℕ) (𝔐 : Model.{u}) : Prop := 𝔐.LeastNumberScheme (𝚷⁰ n)

/-- `BΣ⁰ₙ`: bounding for `Σ⁰ₙ` relations with parameters. -/
def BSigma0 (n : ℕ) (𝔐 : Model.{u}) : Prop := 𝔐.BoundingScheme (𝚺⁰ n)

/-- `BΠ⁰ₙ`: bounding for `Π⁰ₙ` relations with parameters. -/
def BPi0 (n : ℕ) (𝔐 : Model.{u}) : Prop := 𝔐.BoundingScheme (𝚷⁰ n)

namespace Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {Γ : Polarity} {n : ℕ}

/-! ### Induction, least number and duality -/

/-- Induction for a class implies induction for the dual class: induct on the distance from a
counterexample, `∃ z ≤ x, z + y = x ∧ ¬P z`. -/
lemma InductionScheme.alt (h : 𝔐.InductionScheme (.arithHier Γ n)) :
    𝔐.InductionScheme (.arithHier Γ.alt n) := by
  intro P hP zero succ x
  by_contra hx
  have h0 : 𝔐.Definable (.arithHier Γ.alt n) fun w : Fin 2 → 𝔐.N ↦ P (w 0) :=
    hP.comp_var fun _ ↦ 0
  have hQ : 𝔐.DefinablePred (.arithHier Γ n) fun y ↦ ∃ z ≤ x, z + y = x ∧ ¬P z :=
    Definable.bexs_le (P' := fun z w ↦ z + w 0 = x ∧ ¬P z) (f := fun _ ↦ x) (.const x)
      (Definable.and (Definable.eq (TermFn.add (TermFn.var 0) (TermFn.var 1)) (TermFn.const x))
        (Definable.not_of_alt h0))
  have key : ∀ y, ∃ z ≤ x, z + y = x ∧ ¬P z := by
    intro y
    refine h _ hQ ⟨x, le_rfl, by simp, hx⟩ ?_ y
    rintro y ⟨z, hzx, hz, hnz⟩
    rcases eq_or_ne z 0 with rfl | hz0
    · exact absurd zero hnz
    · obtain ⟨w, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr hz0)
      refine ⟨w, le_trans le_self_add hzx, by rw [← hz, add_assoc, add_comm 1 y], ?_⟩
      exact fun hw ↦ hnz (succ w hw)
  obtain ⟨z, -, hz, hnz⟩ := key x
  have : z = 0 := by simpa using hz
  exact hnz (this ▸ zero)

/-- Induction for the dual class gives the least number principle: if `P` has a witness but no
least one, induction shows that `∀ y < x, ¬P y` for every `x`. -/
lemma LeastNumberScheme.of_inductionScheme_alt (h : 𝔐.InductionScheme (.arithHier Γ.alt n)) :
    𝔐.LeastNumberScheme (.arithHier Γ n) := by
  intro P hP ⟨a, ha⟩
  by_contra hne
  push Not at hne
  have hQ : 𝔐.DefinablePred (.arithHier Γ.alt n) fun x ↦ ∀ y < x, ¬P y :=
    Definable.ball (P' := fun y v ↦ ¬P y) (f := fun v ↦ v 0) (TermFn.var 0)
      (hP.not.comp_var fun _ ↦ 0)
  have key := h _ hQ (fun y hy ↦ absurd hy (by simp)) (by
    intro x hx y hy
    rcases (lt_succ_iff_le.mp hy).lt_or_eq with hy | rfl
    · exact hx y hy
    · intro hPy
      obtain ⟨z, hz, hPz⟩ := hne y hPy
      exact hx z hz hPz) (a + 1)
  exact key a (lt_add_one a) ha

/-- The least number principle for the dual class gives induction. -/
lemma InductionScheme.of_leastNumberScheme_alt (h : 𝔐.LeastNumberScheme (.arithHier Γ.alt n)) :
    𝔐.InductionScheme (.arithHier Γ n) := by
  intro P hP zero succ a
  by_contra ha
  obtain ⟨x, hx, hmin⟩ := h (fun x ↦ ¬P x) hP.not ⟨a, ha⟩
  rcases eq_or_ne x 0 with rfl | hx0
  · exact hx zero
  · obtain ⟨w, rfl⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr hx0)
    exact hx (succ w (by simpa using hmin w (lt_add_one w)))

/-- **Strong (course-of-values) induction** for a class from induction for the same class:
induct on `∀ y < x, P y`, which is in the class because it is closed under bounded
quantifiers. -/
lemma InductionScheme.strong (h : 𝔐.InductionScheme (.arithHier Γ n)) {P : 𝔐.N → Prop}
    (hP : 𝔐.DefinablePred (.arithHier Γ n) P) (ind : ∀ x, (∀ y < x, P y) → P x) (x : 𝔐.N) :
    P x := by
  have hQ : 𝔐.DefinablePred (.arithHier Γ n) fun x ↦ ∀ y < x, P y :=
    Definable.ball (P' := fun y v ↦ P y) (f := fun v ↦ v 0) (TermFn.var 0)
      (hP.comp_var fun _ ↦ 0)
  have key : ∀ x, ∀ y < x, P y := by
    intro x
    refine h _ hQ (by simp) ?_ x
    intro x hx y hy
    rcases (lt_succ_iff_le.mp hy).lt_or_eq with h | rfl
    · exact hx y h
    · exact ind y hx
  exact ind x (key x)

/-- **The core of `IΣ⁰ₙ → BΣ⁰ₙ`.** If `R` is total on `[0, a)` and induction holds for
`Q c := ∃ b, c ≤ a → ∀ x < c, ∃ y < b, R x y`, then the witnesses of `R` below `a` are bounded.
Induction on `c` ([HajekPudlak1993], Ch. I.2): given a bound `b` for `x < c`, a witness `y` of
`R c ·` gives the bound `b + (y + 1)` for `x < c + 1`.

The statement takes induction for `Q` only, so that it applies to the generalized classes
(`ISigma0.bSigma0`) and to the strict classes of Simpson (`StrictRCA₀`). -/
lemma bounding_of_induction {R : 𝔐.N → 𝔐.N → Prop} {a : 𝔐.N} (h : ∀ x < a, ∃ y, R x y)
    (hind : ∀ Q : 𝔐.N → Prop, (∀ c, Q c ↔ ∃ b, c ≤ a → ∀ x < c, ∃ y < b, R x y) →
      Q 0 → (∀ c, Q c → Q (c + 1)) → ∀ c, Q c) :
    ∃ b, ∀ x < a, ∃ y < b, R x y := by
  have key := hind (fun c ↦ ∃ b, c ≤ a → ∀ x < c, ∃ y < b, R x y) (fun _ ↦ Iff.rfl)
    ⟨0, fun _ x hx ↦ absurd hx (by simp)⟩ ?_ a
  · obtain ⟨b, hb⟩ := key
    exact ⟨b, hb le_rfl⟩
  · rintro c ⟨b, hb⟩
    by_cases hca : c < a
    · obtain ⟨y, hy⟩ := h c hca
      refine ⟨b + (y + 1), fun _ x hx ↦ ?_⟩
      rcases (lt_succ_iff_le.mp hx).lt_or_eq with hx | rfl
      · obtain ⟨z, hz, hRz⟩ := hb hca.le x hx
        exact ⟨z, hz.trans_le le_self_add, hRz⟩
      · exact ⟨y, (lt_add_one y).trans_le le_add_self, hy⟩
    · exact ⟨0, fun hc ↦ absurd (succ_le_iff_lt.mp hc) hca⟩

omit [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] in
/-- If `R` is `Γ⁰ₛ` definable, so is `∀ x < c, ∃ y < b, R x y` as a predicate of `(b, c)`. -/
lemma DefinableRel.ball_bexs {Γ : Polarity} {s : ℕ} {R : 𝔐.N → 𝔐.N → Prop}
    (hR : 𝔐.DefinableRel (.arithHier Γ s) R) :
    𝔐.Definable (.arithHier Γ s) fun w : Fin 2 → 𝔐.N ↦ ∀ x < w 1, ∃ y < w 0, R x y := by
  have h1 : 𝔐.Definable (.arithHier Γ s) fun w : Fin 4 → 𝔐.N ↦ R (w 1) (w 0) :=
    hR.comp_var ![1, 0]
  have h2 : 𝔐.Definable (.arithHier Γ s) fun w : Fin 3 → 𝔐.N ↦ ∃ y < w 1, R (w 0) y :=
    Definable.bexs (P' := fun y w ↦ R (w 0) y) (f := fun w ↦ w 1) (TermFn.var 1) h1
  exact Definable.ball (P' := fun x w ↦ ∃ y < w 0, R x y) (f := fun w ↦ w 1) (TermFn.var 1) h2

end Model

open Model

variable {𝔐 : Model.{u}} {n : ℕ}

/-! ### Monotonicity -/

/-- `IΣ⁰ₘ → IΣ⁰ₙ` for `n ≤ m`. -/
theorem ISigma0.mono {m : ℕ} (h : n ≤ m) : ISigma0 m 𝔐 → ISigma0 n 𝔐 :=
  fun hI P hP ↦ hI P (hP.arithHier_mono h)

/-- `IΠ⁰ₘ → IΠ⁰ₙ` for `n ≤ m`. -/
theorem IPi0.mono {m : ℕ} (h : n ≤ m) : IPi0 m 𝔐 → IPi0 n 𝔐 :=
  fun hI P hP ↦ hI P (hP.arithHier_mono h)

/-- `BΣ⁰ₘ → BΣ⁰ₙ` for `n ≤ m`. -/
theorem BSigma0.mono {m : ℕ} (h : n ≤ m) : BSigma0 m 𝔐 → BSigma0 n 𝔐 :=
  fun hB R hR ↦ hB R (hR.arithHier_mono h)

/-- `BΠ⁰ₘ → BΠ⁰ₙ` for `n ≤ m`. -/
theorem BPi0.mono {m : ℕ} (h : n ≤ m) : BPi0 m 𝔐 → BPi0 n 𝔐 :=
  fun hB R hR ↦ hB R (hR.arithHier_mono h)

/-- `BΣ⁰ₙ₊₁ → BΠ⁰ₙ`: a `Π⁰ₙ` relation is `Σ⁰ₙ₊₁`. -/
theorem BSigma0.bPi0_pred : BSigma0 (n + 1) 𝔐 → BPi0 n 𝔐 :=
  fun hB R hR ↦ hB R (hR.arithHier_of_lt n.lt_succ_self)

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-! ### Equivalences over `𝗣𝗔⁻` -/

/-- `IΣ⁰ₙ ↔ IΠ⁰ₙ`, over `𝗣𝗔⁻` ([Simpson2009], Exercise II.3.12, over `RCA₀`). -/
theorem iSigma0_iff_iPi0 : ISigma0 n 𝔐 ↔ IPi0 n 𝔐 :=
  ⟨fun h ↦ InductionScheme.alt (Γ := 𝚺) h, fun h ↦ InductionScheme.alt (Γ := 𝚷) h⟩

/-- `IΠ⁰ₙ ↔ LΣ⁰ₙ`, over `𝗣𝗔⁻`. -/
theorem iPi0_iff_lSigma0 : IPi0 n 𝔐 ↔ LSigma0 n 𝔐 :=
  ⟨fun h ↦ LeastNumberScheme.of_inductionScheme_alt (Γ := 𝚺) h,
    fun h ↦ InductionScheme.of_leastNumberScheme_alt (Γ := 𝚷) h⟩

/-- `IΣ⁰ₙ ↔ LΠ⁰ₙ`, over `𝗣𝗔⁻`. -/
theorem iSigma0_iff_lPi0 : ISigma0 n 𝔐 ↔ LPi0 n 𝔐 :=
  ⟨fun h ↦ LeastNumberScheme.of_inductionScheme_alt (Γ := 𝚷) h,
    fun h ↦ InductionScheme.of_leastNumberScheme_alt (Γ := 𝚺) h⟩

/-- `IΣ⁰ₙ ↔ LΣ⁰ₙ`, over `𝗣𝗔⁻`. -/
theorem iSigma0_iff_lSigma0 : ISigma0 n 𝔐 ↔ LSigma0 n 𝔐 :=
  iSigma0_iff_iPi0.trans iPi0_iff_lSigma0

/-! ### `IΣ⁰ₙ → BΣ⁰ₙ` -/

/-- **`IΣ⁰ₙ → BΣ⁰ₙ`** for `n ≥ 1` ([ParisKirby1978]; [HajekPudlak1993], Ch. I.2): induction on
`c ≤ a` for the `Σ⁰ₙ` formula `∃ b, c ≤ a → ∀ x < c, ∃ y < b, R x y`, see
`Model.bounding_of_induction`. -/
theorem ISigma0.bSigma0 (hn : 0 < n) (hI : ISigma0 n 𝔐) : BSigma0 n 𝔐 := by
  intro R hR a h
  have h3 := hR.ball_bexs
  have h4 : 𝔐.Definable (𝚺⁰ n) fun w : Fin 2 → 𝔐.N ↦
      w 1 ≤ a → ∀ x < w 1, ∃ y < w 0, R x y :=
    Definable.imp (Γ := 𝚺) (Definable.le (TermFn.var 1) (TermFn.const a)) h3
  have hQ : 𝔐.DefinablePred (𝚺⁰ n) fun c ↦ ∃ b, c ≤ a → ∀ x < c, ∃ y < b, R x y :=
    Definable.exs (P' := fun b w ↦ w 0 ≤ a → ∀ x < w 0, ∃ y < b, R x y) hn h4
  exact bounding_of_induction h fun Q hQiff ↦ hI Q (hQ.of_iff fun v ↦ (hQiff (v 0)).symm)

/-! ### `RCA₀` -/

/-- `RCA₀` proves `IΣ⁰₁`. -/
theorem iSigma0_one (𝔐 : Model.{u}) [RCA₀ 𝔐] : ISigma0 1 𝔐 := RCA₀.sigma01_induction

/-- `RCA₀` proves `BΣ⁰₁`. -/
theorem bSigma0_one (𝔐 : Model.{u}) [RCA₀ 𝔐] : BSigma0 1 𝔐 :=
  (iSigma0_one 𝔐).bSigma0 one_pos

/-! ### The first-order part -/

/-- **`IΣ⁰ₙ` in a model gives Foundation's `𝗜𝚺ₙ` in its first-order part.** A first-order
`Σₙ` formula with parameters is a `Σ⁰ₙ` predicate of `𝔐`. -/
theorem ISigma0.models_ISigma (hI : ISigma0 n 𝔐) : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺 n := by
  simp only [ISigma, InductionOnPrenexHierarchy, Semantics.ModelsSet.union_iff,
    FirstOrder.Arithmetic.InductionScheme]
  refine ⟨inferInstance, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  suffices ∀ f : ℕ → 𝔐.N, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [FirstOrder.models_iff, Semiformula.eval_univCl, succInd,
      Matrix.constant_eq_singleton, Semiformula.eval_substs]
  intro f hzero hsucc
  refine hI (fun x ↦ φ.Eval ![x] f) ?_ hzero hsucc
  refine ⟨(Rew.rewriteMap f ▹ φ).toSecondOrder 𝔐.sets 0,
    Model.isArithHier_toSecondOrder (hφ.hierarchy.rew _), fun v ↦ ?_⟩
  rw [Model.realize_toSecondOrder, Semiformula.eval_rewriteMap, Matrix.fun_eq_vec_one v]
  rfl

/-- The first-order part of a model of `RCA₀` satisfies `𝗜𝚺₁`. -/
instance RCA₀.models_ISigma1 (𝔐 : Model.{u}) [RCA₀ 𝔐] : 𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ :=
  (iSigma0_one 𝔐).models_ISigma

end ReverseMath
