module

public import ReverseMath.RCA0.Basic

/-!
# Induction, least number and bounding schemes

The fragments of arithmetical induction, the least number principle and bounding (collection)
of the arithmetical hierarchy, as properties of a model `𝔐` ([HajekPudlak1993], Ch. I.2;
[Simpson2009], §II.3). All schemes allow parameters (number and set parameters of `𝔐`).

| principle | scheme |
|---|---|
| `ISigma0 n`, `IPi0 n` | induction for `Σ⁰ₙ`, `Π⁰ₙ` formulas (`IΣ⁰ₙ`, `IΠ⁰ₙ`) |
| `LSigma0 n`, `LPi0 n` | least number principle for `Σ⁰ₙ`, `Π⁰ₙ` formulas (`LΣ⁰ₙ`, `LΠ⁰ₙ`) |
| `BSigma0 n`, `BPi0 n` | bounding for `Σ⁰ₙ`, `Π⁰ₙ` relations (`BΣ⁰ₙ`, `BΠ⁰ₙ`) |

The model is the last argument, as for `ACA`, so that `ISigma0 1` is a property of models and
`RCA₀ ⊨ₛ ISigma0 1` makes sense.

## Main results

* `iSigma0_iff_iPi0`, `iSigma0_iff_lPi0`, `iPi0_iff_lSigma0`, `iSigma0_iff_lSigma0`: over `𝗣𝗔⁻`
  and for every `n` (also `n = 0`),
  `IΣ⁰ₙ ↔ IΠ⁰ₙ ↔ LΣ⁰ₙ ↔ LΠ⁰ₙ` ([HajekPudlak1993], Ch. I.2).
* `ISigma0.bSigma0`: `IΣ⁰ₙ → BΣ⁰ₙ` for `n ≥ 1`.
* `ISigma0.mono`, `BSigma0.mono`, `BPi0.mono`, `BSigma0.bPi0_pred`: monotonicity in `n`.
* `iSigma0_one`, `bSigma0_one`: `RCA₀` proves `IΣ⁰₁` and `BΣ⁰₁`.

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
* [`Theories.ACAFragments`](##ReverseMath.Theories.ACAFragments): `ACA₀` proves all of these
  schemes.
* [`Theories.Basic`](##ReverseMath.Theories.Basic): the schemes `InductionScheme`, … and `RCA₀`.

## References

* [HajekPudlak1993]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable (𝔐 : Model.{u})

/-- Bounding (collection) for all relations of class `c`, with parameters: if `R` is total on
`[0, a)`, the witnesses are bounded. -/
def BoundingScheme (c : FormulaClass) : Prop :=
  ∀ R : 𝔐.N → 𝔐.N → Prop, 𝔐.DefinableRel c R →
    ∀ a, (∀ x < a, ∃ y, R x y) → ∃ b, ∀ x < a, ∃ y < b, R x y

/-- The least number principle for all formulas of class `c`, with parameters. -/
def LeastNumberScheme (c : FormulaClass) : Prop :=
  ∀ P : 𝔐.N → Prop, 𝔐.DefinablePred c P → (∃ x, P x) → ∃ x, P x ∧ ∀ y < x, ¬P y

end Model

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

/-- Induction for the dual class gives the least number principle. -/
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

end Model

open Model

variable {𝔐 : Model.{u}} {n : ℕ}

/-! ### Monotonicity -/

/-- Inclusion of classes of different levels: `Γ s ⊆ Γ' s'` for `s < s'`. -/
lemma Model.Definable.arithHier_of_lt {Γ Γ' : Polarity} {s s' k : ℕ}
    {P : (Fin k → 𝔐.N) → Prop} (h : s < s') (hP : 𝔐.Definable (.arithHier Γ s) P) :
    𝔐.Definable (.arithHier Γ' s') P := by
  obtain ⟨t, rfl⟩ : ∃ t, s' = t + 1 := ⟨s' - 1, by omega⟩
  exact (hP.arithHier_mono (Nat.lt_succ_iff.mp h)).arithHier_succ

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

/-- `BΠ⁰ₙ₊₁ → BΣ⁰ₙ`: a `Σ⁰ₙ` relation is `Π⁰ₙ₊₁`. -/
theorem BPi0.bSigma0_pred : BPi0 (n + 1) 𝔐 → BSigma0 n 𝔐 :=
  fun hB R hR ↦ hB R (hR.arithHier_of_lt n.lt_succ_self)

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-! ### Equivalences over `𝗣𝗔⁻` -/

/-- `IΣ⁰ₙ ↔ IΠ⁰ₙ`, over `𝗣𝗔⁻`. -/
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

/-- `LΣ⁰ₙ ↔ LΠ⁰ₙ`, over `𝗣𝗔⁻`. -/
theorem lSigma0_iff_lPi0 : LSigma0 n 𝔐 ↔ LPi0 n 𝔐 :=
  iSigma0_iff_lSigma0.symm.trans iSigma0_iff_lPi0

/-! ### `IΣ⁰ₙ → BΣ⁰ₙ` -/

/-- **`IΣ⁰ₙ → BΣ⁰ₙ`** for `n ≥ 1` ([HajekPudlak1993], Ch. I.2): induction on `c ≤ a` for the
`Σ⁰ₙ` formula `∃ b, ∀ x < c, ∃ y < b, R x y`. -/
theorem ISigma0.bSigma0 (hn : 0 < n) (hI : ISigma0 n 𝔐) : BSigma0 n 𝔐 := by
  intro R hR a h
  have h1 : 𝔐.Definable (𝚺⁰ n) fun w : Fin 4 → 𝔐.N ↦ R (w 1) (w 0) := hR.comp_var ![1, 0]
  have h2 : 𝔐.Definable (𝚺⁰ n) fun w : Fin 3 → 𝔐.N ↦ ∃ y < w 1, R (w 0) y :=
    Definable.bexs (P' := fun y w ↦ R (w 0) y) (f := fun w ↦ w 1) (TermFn.var 1) h1
  have h3 : 𝔐.Definable (𝚺⁰ n) fun w : Fin 2 → 𝔐.N ↦ ∀ x < w 1, ∃ y < w 0, R x y :=
    Definable.ball (P' := fun x w ↦ ∃ y < w 0, R x y) (f := fun w ↦ w 1) (TermFn.var 1) h2
  have h4 : 𝔐.Definable (𝚺⁰ n) fun w : Fin 1 → 𝔐.N ↦ ∃ b, ∀ x < w 0, ∃ y < b, R x y :=
    Definable.exs (P' := fun b w ↦ ∀ x < w 0, ∃ y < b, R x y) hn h3
  have hQ : 𝔐.DefinablePred (𝚺⁰ n) fun c ↦ c ≤ a → ∃ b, ∀ x < c, ∃ y < b, R x y :=
    Definable.imp (Γ := 𝚺) (P := fun w : Fin 1 → 𝔐.N ↦ w 0 ≤ a)
      (Definable.le (TermFn.var 0) (TermFn.const a)) h4
  have key : ∀ c, c ≤ a → ∃ b, ∀ x < c, ∃ y < b, R x y := by
    intro c
    refine hI _ hQ ?_ ?_ c
    · exact fun _ ↦ ⟨0, fun x hx ↦ absurd hx (by simp)⟩
    · intro c ih hc
      have hca : c < a := lt_of_lt_of_le (lt_add_one c) (by simpa using hc)
      obtain ⟨b, hb⟩ := ih (le_of_lt hca)
      obtain ⟨y, hy⟩ := h c hca
      refine ⟨b + (y + 1), fun x hx ↦ ?_⟩
      rcases (lt_succ_iff_le.mp hx).lt_or_eq with hx' | rfl
      · obtain ⟨z, hz, hRz⟩ := hb x hx'
        exact ⟨z, lt_of_lt_of_le hz (le_self_add), hRz⟩
      · exact ⟨y, lt_of_lt_of_le (lt_add_one y) (le_add_self), hy⟩
  exact ⟨(key a le_rfl).choose, (key a le_rfl).choose_spec⟩

/-! ### `RCA₀` -/

/-- `RCA₀` proves `IΣ⁰₁`. -/
theorem iSigma0_one (𝔐 : Model.{u}) [RCA₀ 𝔐] : ISigma0 1 𝔐 := RCA₀.sigma01_induction

/-- `RCA₀` proves `BΣ⁰₁` (`RCA₀.bounding`). -/
theorem bSigma0_one (𝔐 : Model.{u}) [RCA₀ 𝔐] : BSigma0 1 𝔐 :=
  fun _ hR _ h ↦ RCA₀.bounding h hR

/-- `RCA₀ ⊨ IΣ⁰₁`. -/
theorem rca₀_entails_iSigma0_one : RCA₀ ⊨ₛ ISigma0 1 := fun _ _ ↦ iSigma0_one _

/-- `RCA₀ ⊨ BΣ⁰₁`. -/
theorem rca₀_entails_bSigma0_one : RCA₀ ⊨ₛ BSigma0 1 := fun _ _ ↦ bSigma0_one _

end ReverseMath
