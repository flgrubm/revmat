module

public import ReverseMath.Theories.Induction

/-!
# Collection and the induction hierarchy

The relations between bounding and induction in the arithmetical hierarchy
([HajekPudlak1993], Ch. I.2; [Simpson2009], §II.3): `BΣ⁰ₙ₊₁ ↔ BΠ⁰ₙ` and `BΣ⁰ₙ₊₁ → IΣ⁰ₙ`. Together
with [`ISigma0.bSigma0`](##ReverseMath.ISigma0.bSigma0) (`IΣ⁰ₙ → BΣ⁰ₙ`) this gives the chain
`IΣ⁰ₙ₊₁ → BΣ⁰ₙ₊₁ → IΣ⁰ₙ`. That the implications are strict needs nonstandard models and is not
treated here.

## Main results

* `Model.SigmaNormalForm.of_definable`: the normal form of `Σ⁰ₛ₊₁` predicates under `BΠ⁰ₛ`.
* `bSigma0_succ_iff_bPi0`: `BΣ⁰ₙ₊₁ ↔ BΠ⁰ₙ`, over `𝗣𝗔⁻`.
* `ISigma0.of_bSigma0_succ`: `BΣ⁰ₙ₊₁ → IΣ⁰ₙ`, over `RCA₀`.

## Implementation notes

The classes are the generalized ones (see
[`Syntax.Hierarchy`](##ReverseMath.Syntax.Hierarchy)). The key tool is a normal form: with `BΠ⁰ₛ`,
every generalized `Σ⁰ₛ₊₁` predicate is `∃ m, θ` for a generalized `Π⁰ₛ` predicate `θ`
(`Model.SigmaNormalForm.of_definable`). The proof is the one of
[`RCA₀.sigma01_normalForm`](##ReverseMath.RCA₀.sigma01_normalForm), an induction on the formula
where bounding moves a bounded universal quantifier past the unbounded existential one. So
over `BΠ⁰ₛ` (equivalently `BΣ⁰ₛ₊₁`) the generalized `Σ⁰ₛ₊₁` formulas are, up to equivalence, the
strict ones, which is the sense in which the two conventions agree in the presence of bounding.

## See also

* [`Theories.Induction`](##ReverseMath.Theories.Induction): the schemes and `IΣ⁰ₙ → BΣ⁰ₙ`.
* [`RCA0.NormalForm`](##ReverseMath.RCA0.NormalForm): the normal form at level `1`.

## References

* [HajekPudlak1993]
* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}} {k m : ℕ}

/-- `P` is `∃ m, θ` for a `Π⁰ₛ` predicate `θ` with parameters: a `Σ⁰ₛ₊₁` predicate in the strict
form (a single existential quantifier in front of a `Π⁰ₛ` matrix). -/
def SigmaNormalForm (𝔐 : Model.{u}) (s : ℕ) {k : ℕ} (P : (Fin k → 𝔐.N) → Prop) : Prop :=
  ∃ θ : (Fin (k + 1) → 𝔐.N) → Prop, 𝔐.Definable (𝚷⁰ s) θ ∧ ∀ v, P v ↔ ∃ m, θ (m :> v)

/-- A term function in front of a vector of term functions. -/
private lemma TermFn.cons {f : (Fin k → 𝔐.N) → 𝔐.N} {g : Fin m → (Fin k → 𝔐.N) → 𝔐.N}
    (hf : TermFn f) (hg : ∀ i, TermFn (g i)) : ∀ i, TermFn fun v ↦ (f v :> fun j ↦ g j v) i :=
  Fin.cases hf hg

/-- A term function read at the tail of the variables. -/
private lemma TermFn.tail {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : TermFn f) :
    TermFn fun w : Fin (k + 1) → 𝔐.N ↦ f fun i ↦ w i.succ := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨Rew.bShift t, fun w ↦ by simp [ht, Semiterm.val_bShift']⟩

namespace SigmaNormalForm

variable {s : ℕ} {P Q : (Fin k → 𝔐.N) → Prop}

private lemma of_iff (h : 𝔐.SigmaNormalForm s P) (e : ∀ v, P v ↔ Q v) :
    𝔐.SigmaNormalForm s Q := by
  obtain ⟨θ, hθ, hP⟩ := h
  exact ⟨θ, hθ, fun v ↦ (e v).symm.trans (hP v)⟩

/-- `Π⁰ₛ` predicates are in normal form, with a dummy witness. -/
private lemma of_pi (h : 𝔐.Definable (𝚷⁰ s) P) : 𝔐.SigmaNormalForm s P :=
  ⟨fun w ↦ P fun i ↦ w i.succ, h.comp_var Fin.succ, fun v ↦ by simp⟩

private lemma or (hP : 𝔐.SigmaNormalForm s P) (hQ : 𝔐.SigmaNormalForm s Q) :
    𝔐.SigmaNormalForm s fun v ↦ P v ∨ Q v := by
  obtain ⟨θ₁, hθ₁, hP⟩ := hP
  obtain ⟨θ₂, hθ₂, hQ⟩ := hQ
  exact ⟨fun w ↦ θ₁ w ∨ θ₂ w, hθ₁.or hθ₂, fun v ↦ by simp [hP, hQ, exists_or]⟩

/-- A bounded universal quantifier is moved inside the existential one by `BΠ⁰ₛ`. -/
private lemma ball (hB : BPi0 s 𝔐) {f : (Fin k → 𝔐.N) → 𝔐.N} (hf : TermFn f)
    {Q : (Fin (k + 1) → 𝔐.N) → Prop} (h : 𝔐.SigmaNormalForm s Q) :
    𝔐.SigmaNormalForm s fun v ↦ ∀ x < f v, Q (x :> v) := by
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
private lemma and (hP : 𝔐.SigmaNormalForm s P) (hQ : 𝔐.SigmaNormalForm s Q) :
    𝔐.SigmaNormalForm s fun v ↦ P v ∧ Q v := by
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
private lemma exs {Q : (Fin (k + 1) → 𝔐.N) → Prop} (h : 𝔐.SigmaNormalForm s Q) :
    𝔐.SigmaNormalForm s fun v ↦ ∃ x, Q (x :> v) := by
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

end SigmaNormalForm

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻]

/-- The induction behind the normal form: only the derivations ending in `Σ⁰ₛ₊₁` are of
interest, and the premises of `sigma` and `dummy_sigma` are already `Π⁰ₛ`. -/
private lemma sigmaNormalForm_realize_aux {s : ℕ} (hB : BPi0 s 𝔐) {Γ : Polarity} {t n : ℕ}
    {φ : 𝔐.Formula n} (h : IsArithHier Γ t φ) :
    Γ = 𝚺 → t = s + 1 → 𝔐.SigmaNormalForm s (𝔐.Realize φ) := by
  induction h with
  | bounded _ _ h =>
    exact fun _ _ ↦ .of_pi ⟨_, .bounded _ _ h, fun _ ↦ Iff.rfl⟩
  | and _ _ ih₁ ih₂ =>
    exact fun hΓ ht ↦ ((ih₁ hΓ ht).and (ih₂ hΓ ht)).of_iff fun v ↦ realize_and.symm
  | or _ _ ih₁ ih₂ =>
    exact fun hΓ ht ↦ ((ih₁ hΓ ht).or (ih₂ hΓ ht)).of_iff fun v ↦ realize_or.symm
  | ball ht _ ih =>
    intro hΓ hs
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    exact (SigmaNormalForm.ball hB ⟨t, fun _ ↦ rfl⟩ (ih hΓ hs)).of_iff fun v ↦ by simp
  | @bexs _ _ n _ t ht _ ih =>
    intro hΓ hs
    have hlt : 𝔐.SigmaNormalForm s fun w : Fin (n + 1) → 𝔐.N ↦ w 0 < termVal t w :=
      .of_pi (.lt (.var 0) ⟨t, fun _ ↦ rfl⟩)
    exact (hlt.and (ih hΓ hs)).exs.of_iff fun v ↦ by simp
  | exs _ ih => exact fun _ hs ↦ (ih rfl hs).exs.of_iff fun v ↦ realize_exs.symm
  | sigma h' _ =>
    intro _ hs
    obtain rfl : _ = s := Nat.succ_injective hs
    exact ⟨_, ⟨_, h', fun _ ↦ Iff.rfl⟩, fun v ↦ realize_exs⟩
  | dummy_sigma h' _ =>
    intro _ hs
    obtain rfl : _ + 1 = s := Nat.succ_injective hs
    exact .of_pi ⟨_, IsArithHier.all h', fun _ ↦ Iff.rfl⟩
  | all | pi | dummy_pi => exact nofun

/-- **Normal form.** With `BΠ⁰ₛ`, a `Σ⁰ₛ₊₁` predicate (bounded quantifiers allowed anywhere) is
`∃ m, θ` for a `Π⁰ₛ` predicate `θ`. -/
theorem SigmaNormalForm.of_definable {s : ℕ} (hB : BPi0 s 𝔐) {P : (Fin k → 𝔐.N) → Prop}
    (h : 𝔐.Definable (𝚺⁰ (s + 1)) P) : 𝔐.SigmaNormalForm s P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact (sigmaNormalForm_realize_aux hB hφ rfl rfl).of_iff fun v ↦ (hP v).symm

end Model

open Model

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] {n : ℕ}

/-- **`BΣ⁰ₙ₊₁ ↔ BΠ⁰ₙ`**, over `𝗣𝗔⁻` ([HajekPudlak1993], Ch. I.2): a `Σ⁰ₙ₊₁` relation is, by the
normal form, `∃ z, θ` with `θ` a `Π⁰ₙ` relation, and two witnesses are contracted into one. -/
theorem bSigma0_succ_iff_bPi0 : BSigma0 (n + 1) 𝔐 ↔ BPi0 n 𝔐 := by
  refine ⟨BSigma0.bPi0_pred, fun hB R hR a h ↦ ?_⟩
  obtain ⟨θ, hθ, hRθ⟩ := SigmaNormalForm.of_definable hB hR
  have hS : 𝔐.DefinableRel (𝚷⁰ n) fun x m ↦ ∃ y < m, ∃ z < m, θ (z :> x :> fun _ ↦ y) := by
    refine .bexs (f := fun v ↦ v 1) (.var 1) <| .bexs (.var 2) ?_
    exact hθ.comp (TermFn.cons (.var 0) <| TermFn.cons (.var 2) fun _ ↦ .var 1)
  obtain ⟨b, hb⟩ := hB _ hS a fun x hx ↦ by
    obtain ⟨y, hy⟩ := h x hx
    obtain ⟨z, hz⟩ := (hRθ (x :> fun _ ↦ y)).1 hy
    exact ⟨y + z + 1, y, lt_succ_iff_le.mpr le_self_add, z, lt_succ_iff_le.mpr le_add_self, hz⟩
  refine ⟨b, fun x hx ↦ ?_⟩
  obtain ⟨m, hm, y, hy, z, -, hz⟩ := hb x hx
  exact ⟨y, hy.trans hm, (hRθ (x :> fun _ ↦ y)).2 ⟨z, hz⟩⟩

/-- The induction step of `ISigma0.of_bSigma0_succ`: `IΠ⁰ₛ` and `BΣ⁰ₛ₊₂` give `IΣ⁰ₛ₊₁`. Given a
`Σ⁰ₛ₊₁` predicate `∃ y, ψ x y` with `ψ` in `Π⁰ₛ`, bounding for the `Σ⁰ₛ₊₂` relation
`ψ x w ∨ ¬P x` gives a bound `b` with `P x ↔ ∃ w < b, ψ x w` for `x ≤ a`, and the right side is
`Π⁰ₛ`. -/
private theorem iSigma0_succ_of_iPi0 {s : ℕ} (hI : IPi0 s 𝔐) (hB : BSigma0 (s + 2) 𝔐) :
    ISigma0 (s + 1) 𝔐 := by
  intro P hP zero succ a
  obtain ⟨θ, hθ, hPθ⟩ := SigmaNormalForm.of_definable
    (BSigma0.bPi0_pred (BSigma0.mono (n := s + 1) (by omega) hB)) hP
  set ψ : 𝔐.N → 𝔐.N → Prop := fun x y ↦ θ (y :> fun _ ↦ x) with hψdef
  have hPψ : ∀ x, P x ↔ ∃ y, ψ x y := fun x ↦ hPθ fun _ ↦ x
  have hψ : 𝔐.DefinableRel (𝚷⁰ s) ψ :=
    hθ.comp (TermFn.cons (.var 1) fun _ ↦ .var 0)
  have hR : 𝔐.DefinableRel (𝚺⁰ (s + 2)) fun x w ↦ ψ x w ∨ ¬P x :=
    .or (hψ.arithHier_of_lt (by omega)) ((hP.not.comp_var fun _ ↦ 0).arithHier_of_lt (by omega))
  obtain ⟨b, hb⟩ := hB _ hR (a + 1) fun x _ ↦ by
    by_cases hx : P x
    · obtain ⟨y, hy⟩ := (hPψ x).1 hx
      exact ⟨y, Or.inl hy⟩
    · exact ⟨0, Or.inr hx⟩
  have hQ : 𝔐.DefinablePred (𝚷⁰ s) fun x ↦ x ≤ a → ∃ w < b, ψ x w :=
    Definable.imp_pi (P := fun v : Fin 1 → 𝔐.N ↦ v 0 ≤ a)
      (Definable.le (TermFn.var 0) (TermFn.const a))
      (Definable.bexs (P' := fun w v ↦ ψ (v 0) w) (f := fun _ ↦ b) (TermFn.const b)
        (hψ.comp_var ![1, 0]))
  have h₁ : ∀ x ≤ a, P x → ∃ w < b, ψ x w := by
    intro x hx hPx
    obtain ⟨w, hw, hψw | hnP⟩ := hb x (lt_succ_iff_le.mpr hx)
    · exact ⟨w, hw, hψw⟩
    · exact absurd hPx hnP
  have h₂ : ∀ x, (∃ w < b, ψ x w) → P x := fun x ⟨w, _, hw⟩ ↦ (hPψ x).2 ⟨w, hw⟩
  have key := hI _ hQ (fun _ ↦ h₁ 0 (zero_le : (0 : 𝔐.N) ≤ a) zero) (fun x ih hx ↦
    h₁ (x + 1) hx (succ x (h₂ x (ih ((le_self_add).trans hx)))) ) a le_rfl
  exact h₂ a key

/-- **`BΣ⁰ₙ₊₁ → IΣ⁰ₙ`** over `RCA₀` ([HajekPudlak1993], Ch. I.2;
[Simpson2009], §II.3): induction on `n`, the case `n = 1` being `Σ⁰₁` induction of `RCA₀`. -/
theorem ISigma0.of_bSigma0_succ [RCA₀ 𝔐] : ∀ n : ℕ, BSigma0 (n + 1) 𝔐 → ISigma0 n 𝔐
  | 0, _ => ISigma0.mono (Nat.zero_le 1) (iSigma0_one 𝔐)
  | 1, _ => iSigma0_one 𝔐
  | n + 2, hB =>
    iSigma0_succ_of_iPi0 (s := n + 1)
      (iSigma0_iff_iPi0.1 (ISigma0.of_bSigma0_succ (n + 1) (BSigma0.mono (by omega) hB))) hB

/-- Over `RCA₀`, `IΣ⁰ₙ₊₁ → BΣ⁰ₙ₊₁ → IΣ⁰ₙ`. -/
theorem ISigma0.succ_of_bSigma0_succ [RCA₀ 𝔐] (h : ISigma0 (n + 1) 𝔐) : ISigma0 n 𝔐 :=
  ISigma0.of_bSigma0_succ n (h.bSigma0 n.succ_pos)

end ReverseMath
