module

public import ReverseMath.Model.Uniform

/-!
# The analytical hierarchy in models

Closure properties of the predicates and families defined by `Σ¹ₛ` and `Π¹ₛ` formulas
(`Model.Definable (𝚺¹ s)`, `Model.UDefinable (𝚷¹ s)`, …), the analytical counterpart of the
closure lemmas for `Σ⁰ₛ` and `Π⁰ₛ` in [`Model.Definable`](##ReverseMath.Model.Definable). The
tactic [`rm_definability`](##ReverseMath.Meta.Definability) uses them as rules for analytical
goals.

## Main results

Closure of uniformly `Σ¹ₛ` and `Π¹ₛ` families
([`Model.UDefinable`](##ReverseMath.Model.UDefinable)) and of `Σ¹ₛ`, `Π¹ₛ` predicates
([`Model.Definable`](##ReverseMath.Model.Definable)), in models with a set (`ACA₀` and `RCA₀`
give `∅`):

* under `∧`, `∨`, `→`: `sigma1_and`, `sigma1_or`, `sigma1_imp`, `pi1_and`, `pi1_or`, `pi1_imp`
  (the connective moves under the set quantifiers);
* under `¬`: `not_pi1`, `not_sigma1` (swapping `Σ¹ₛ` and `Π¹ₛ`);
* under substituting an arithmetical family of sets for the set variable:
  `UDefinable.analHier_comp_set`, and `Definable.analHier_comp_set` for a fixed set;
* under `∃i` when an arithmetical condition determines `i`: `UDefinable.sigma1_exs_unique`;
* `Definable.analHier_lift`: `Σ¹ₛ` and `Π¹ₛ` predicates are `Σ¹ₛ₊₁` and `Π¹ₛ₊₁`.

## Implementation notes

A formula of the analytical hierarchy is a block of set quantifiers in front of an arithmetical
matrix. To join two such formulas by `∧` or `∨`, the quantifiers of both are moved to the front
(`Eqv`); this is valid when there is a set to range over, and costs one level only when a
quantifier block of one formula starts with `∀²` and the other's with `∃²`. A number quantifier
`∃i` can be moved behind the set quantifiers only when `i` is unique (`Pushed`), since `∃i ∀X`
is stronger than `∀X ∃i`; the general case is `Σ¹ₛ` choice (`Sigma1AC`).

## See also

* [`Model.Uniform`](##ReverseMath.Model.Uniform): uniform definability, and set quantifiers over
  arithmetical families (`Definable.all_sets`, `exs_sets`).
* [`Principles.Choice`](##ReverseMath.Principles.Choice): `Σ¹ₛ` choice.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Closure of `Σ¹ₛ` and `Π¹ₛ` formulas under connectives -/

section Prenex

variable {Ξ ξ : Type u} {N n : ℕ}

/-- The connective `∧` (`b = true`) or `∨` (`b = false`) on propositions. -/
private def semOp (b : Bool) (A B : Prop) : Prop := if b then A ∧ B else A ∨ B

/-- The formula `φ ⋏ ψ` (`b = true`) or `φ ⋎ ψ` (`b = false`). -/
private def comb (b : Bool) (φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n) :
    SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n := if b then φ ⋏ ψ else φ ⋎ ψ

/-- `χ` is equivalent to the connective `b` of `φ` and `ψ` in every Henkin structure whose
second-order part is nonempty. -/
private def Eqv (b : Bool) (χ φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n) : Prop :=
  ∀ {M : Type u} [FirstOrder.Tarski.Structure ℒₒᵣ M] (𝓢 : Set (Set M)), 𝓢.Nonempty →
    ∀ (F : Ξ → Set M) (f : ξ → M) (E : Fin N → Set M) (e : Fin n → M),
      χ.Eval 𝓢 F f E e ↔ semOp b (φ.Eval 𝓢 F f E e) (ψ.Eval 𝓢 F f E e)

private lemma eqv_comb (b : Bool) (φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n) :
    Eqv b (comb b φ ψ) φ ψ := by
  intro M _ 𝓢 _ F f E e
  cases b <;> simp [comb, semOp]

private lemma Eqv.symm {b : Bool} {χ φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : Eqv b χ φ ψ) : Eqv b χ ψ φ := by
  intro M _ 𝓢 hne F f E e
  rw [h 𝓢 hne F f E e]
  cases b <;> simp only [semOp] <;> grind

section Quantifiers

variable {M : Type u} {𝓢 : Set (Set M)}

private lemma semOp_exs {b : Bool} (hne : 𝓢.Nonempty) (P : Set M → Prop) (B : Prop) :
    (∃ X ∈ 𝓢, semOp b (P X) B) ↔ semOp b (∃ X ∈ 𝓢, P X) B := by
  obtain ⟨X₀, h₀⟩ := hne
  cases b <;> simp only [semOp] <;> grind

private lemma semOp_all {b : Bool} (hne : 𝓢.Nonempty) (P : Set M → Prop) (B : Prop) :
    (∀ X ∈ 𝓢, semOp b (P X) B) ↔ semOp b (∀ X ∈ 𝓢, P X) B := by
  obtain ⟨X₀, h₀⟩ := hne
  cases b <;> simp only [semOp] <;> grind

private lemma exs_semOp {b : Bool} (hne : 𝓢.Nonempty) (A : Prop) (P : Set M → Prop) :
    (∃ X ∈ 𝓢, semOp b A (P X)) ↔ semOp b A (∃ X ∈ 𝓢, P X) := by
  obtain ⟨X₀, h₀⟩ := hne
  cases b <;> simp only [semOp] <;> grind

private lemma all_semOp {b : Bool} (hne : 𝓢.Nonempty) (A : Prop) (P : Set M → Prop) :
    (∀ X ∈ 𝓢, semOp b A (P X)) ↔ semOp b A (∀ X ∈ 𝓢, P X) := by
  obtain ⟨X₀, h₀⟩ := hne
  cases b <;> simp only [semOp] <;> grind

end Quantifiers

private lemma comp_succ {M : Type u} (E : Fin N → Set M) (X : Set M) :
    ((X :> E) ∘ Fin.succ) = E := by
  funext i; simp

private lemma Eqv.exs_left {b : Bool} {χ' φ' : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n}
    {ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : Eqv b χ' φ' (SecondOrder.Semiformula.bmap Fin.succ ψ)) :
    Eqv b (∃² χ') (∃² φ') ψ := by
  intro M _ 𝓢 hne F f E e
  simp only [SecondOrder.Semiformula.eval_exs₁]
  rw [← semOp_exs hne]
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ ?_
  rw [h 𝓢 hne F f (X :> E) e, eval_bmap, comp_succ]

private lemma Eqv.exs_right {b : Bool} {χ' ψ' : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n}
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : Eqv b χ' (SecondOrder.Semiformula.bmap Fin.succ φ) ψ') :
    Eqv b (∃² χ') φ (∃² ψ') := by
  intro M _ 𝓢 hne F f E e
  simp only [SecondOrder.Semiformula.eval_exs₁]
  rw [← exs_semOp hne]
  refine exists_congr fun X ↦ and_congr_right fun _ ↦ ?_
  rw [h 𝓢 hne F f (X :> E) e, eval_bmap, comp_succ]

private lemma Eqv.all_right {b : Bool} {χ' ψ' : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n}
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : Eqv b χ' (SecondOrder.Semiformula.bmap Fin.succ φ) ψ') :
    Eqv b (∀² χ') φ (∀² ψ') := by
  intro M _ 𝓢 hne F f E e
  simp only [SecondOrder.Semiformula.eval_fal₁]
  rw [← all_semOp hne]
  refine forall_congr' fun X ↦ imp_congr_right fun _ ↦ ?_
  rw [h 𝓢 hne F f (X :> E) e, eval_bmap, comp_succ]

/-- Duality: `¬(¬A ∘ ¬B)` is the dual connective of `A` and `B`. -/
private lemma Eqv.neg {b : Bool} {χ φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : Eqv b χ (∼φ) (∼ψ)) : Eqv (!b) (∼χ) φ ψ := by
  intro M _ 𝓢 hne F f E e
  have := h 𝓢 hne F f E e
  simp only [LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq] at this ⊢
  cases b <;> simp only [semOp, Bool.not_true, Bool.not_false] at this ⊢ <;> grind

/-- `Σ¹ₛ` (`Γ = 𝚺`) or `Π¹ₛ` (`Γ = 𝚷`) formulas are closed under the connective `b`, up to
equivalence in every Henkin structure with a set. -/
private def Closed (Ξ ξ : Type u) (Γ : Polarity) (s : ℕ) (b : Bool) : Prop :=
  ∀ (N n : ℕ) (φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n), IsAnalHier Γ s φ → IsAnalHier Γ s ψ →
    ∃ χ, IsAnalHier Γ s χ ∧ Eqv b χ φ ψ

private lemma closed_zero (Γ : Polarity) (b : Bool) : Closed Ξ ξ Γ 0 b := by
  intro N n φ ψ hφ hψ
  refine ⟨comb b φ ψ, .arith _ _ ?_, eqv_comb b φ ψ⟩
  have h₁ := hφ.isArith_of_zero
  have h₂ := hψ.isArith_of_zero
  cases b
  · exact .or _ _ h₁ h₂
  · exact .and _ _ h₁ h₂

private lemma Closed.dual {s : ℕ} {b : Bool} (h : Closed Ξ ξ 𝚺 s b) : Closed Ξ ξ 𝚷 s (!b) := by
  intro N n φ ψ hφ hψ
  obtain ⟨χ, hχ, e⟩ := h N n (∼φ) (∼ψ) hφ.neg hψ.neg
  exact ⟨∼χ, hχ.neg, e.neg⟩

/-- An arithmetical formula joined with a formula of the analytical hierarchy: the connective
goes under the set quantifiers. -/
private lemma exists_comb_arith (b : Bool) {Γ : Polarity} {t : ℕ} {N n : ℕ}
    {α ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (hα : IsArith α) (hψ : IsAnalHier Γ t ψ) :
    ∃ χ, IsAnalHier Γ t χ ∧ Eqv b χ α ψ := by
  induction hψ with
  | arith Γ s h =>
    refine ⟨comb b α _, .arith _ _ ?_, eqv_comb b α _⟩
    cases b
    · exact .or _ _ hα h
    · exact .and _ _ hα h
  | exs _ ih =>
    obtain ⟨χ, hχ, e⟩ := ih hα.bmap
    exact ⟨_, .exs hχ, e.exs_right⟩
  | all _ ih =>
    obtain ⟨χ, hχ, e⟩ := ih hα.bmap
    exact ⟨_, .all hχ, e.all_right⟩
  | sigma _ ih =>
    obtain ⟨χ, hχ, e⟩ := ih hα.bmap
    exact ⟨_, .sigma hχ, e.exs_right⟩
  | pi _ ih =>
    obtain ⟨χ, hχ, e⟩ := ih hα.bmap
    exact ⟨_, .pi hχ, e.all_right⟩
  | lift Γ Γ' _ ih =>
    obtain ⟨χ, hχ, e⟩ := ih hα
    exact ⟨_, .lift Γ Γ' hχ, e⟩

/-- Levels `Lvl s Γ t`: `Σ¹ₜ` for `t ≤ s + 1`, `Π¹ₜ` for `t ≤ s`. -/
private def Lvl (s : ℕ) (Γ : Polarity) (t : ℕ) : Prop := t ≤ s + 1 ∧ (Γ = 𝚷 → t ≤ s)

/-- An arithmetical or `Π¹ₛ` formula joined with a `Π¹ₛ` formula, as a `Σ¹ₛ₊₁` formula. -/
private lemma exists_comb_pi {s : ℕ} {b : Bool} (hP : Closed Ξ ξ 𝚷 s b) {N n : ℕ}
    {ψ φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (hψ : IsAnalHier 𝚷 s ψ)
    (hφ : IsArith φ ∨ IsAnalHier 𝚷 s φ) : ∃ χ, IsAnalHier 𝚺 (s + 1) χ ∧ Eqv b χ φ ψ := by
  rcases hφ with hφ | hφ
  · obtain ⟨χ, hχ, e⟩ := exists_comb_arith b hφ hψ
    exact ⟨χ, .lift _ _ hχ, e⟩
  · obtain ⟨χ, hχ, e⟩ := hP N n φ ψ hφ hψ
    exact ⟨χ, .lift _ _ hχ, e⟩

private lemma bmap_arith_or_pi {s N n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : IsArith φ ∨ IsAnalHier 𝚷 s φ) :
    IsArith (SecondOrder.Semiformula.bmap Fin.succ φ) ∨
      IsAnalHier 𝚷 s (SecondOrder.Semiformula.bmap Fin.succ φ) :=
  h.imp IsArith.bmap IsAnalHier.bmap

/-- An arithmetical or `Π¹ₛ` formula joined with a formula of a level below `Σ¹ₛ₊₁`. -/
private lemma exists_comb_right {s : ℕ} {b : Bool} (hP : Closed Ξ ξ 𝚷 s b) {N n : ℕ}
    {Γ : Polarity} {t : ℕ} {ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (hψ : IsAnalHier Γ t ψ)
    (hl : Lvl s Γ t) {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (hφ : IsArith φ ∨ IsAnalHier 𝚷 s φ) : ∃ χ, IsAnalHier 𝚺 (s + 1) χ ∧ Eqv b χ φ ψ := by
  revert hl
  induction hψ with
  | arith Γ s' h =>
    intro _
    rcases hφ with hφ | hφ
    · refine ⟨comb b φ _, .arith _ _ ?_, eqv_comb b φ _⟩
      cases b
      · exact .or _ _ hφ h
      · exact .and _ _ hφ h
    · obtain ⟨χ, hχ, e⟩ := exists_comb_arith b h hφ
      exact ⟨χ, .lift _ _ hχ, e.symm⟩
  | exs hsub ih =>
    intro hl
    obtain ⟨χ, hχ, e⟩ := ih (bmap_arith_or_pi hφ) hl
    exact ⟨_, .exs hχ, e.exs_right⟩
  | sigma hsub ih =>
    intro hl
    obtain ⟨χ, hχ, e⟩ := ih (bmap_arith_or_pi hφ) ⟨by grind [Lvl], fun _ ↦ by grind [Lvl]⟩
    exact ⟨_, .exs hχ, e.exs_right⟩
  | all hsub ih =>
    intro hl
    exact exists_comb_pi hP ((IsAnalHier.all hsub).of_le (hl.2 rfl)) hφ
  | pi hsub ih =>
    intro hl
    exact exists_comb_pi hP ((IsAnalHier.pi hsub).of_le (hl.2 rfl)) hφ
  | lift Γ Γ' hsub ih =>
    intro hl
    exact ih hφ ⟨by grind [Lvl], fun _ ↦ by grind [Lvl]⟩

/-- A formula of a level below `Σ¹ₛ₊₁` joined with a `Σ¹ₛ₊₁` formula. -/
private lemma exists_comb_left {s : ℕ} {b : Bool} (hP : Closed Ξ ξ 𝚷 s b) {N n : ℕ}
    {Γ : Polarity} {t : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (hφ : IsAnalHier Γ t φ)
    (hl : Lvl s Γ t) {ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (hψ : IsAnalHier 𝚺 (s + 1) ψ) : ∃ χ, IsAnalHier 𝚺 (s + 1) χ ∧ Eqv b χ φ ψ := by
  have hl₀ : Lvl s 𝚺 (s + 1) := ⟨le_rfl, fun h ↦ nomatch h⟩
  revert hl
  induction hφ with
  | arith Γ s' h =>
    intro _
    exact exists_comb_arith b h hψ
  | exs hsub ih =>
    intro hl
    obtain ⟨χ, hχ, e⟩ := ih hψ.bmap hl
    exact ⟨_, .exs hχ, e.exs_left⟩
  | sigma hsub ih =>
    intro hl
    obtain ⟨χ, hχ, e⟩ := ih hψ.bmap ⟨by grind [Lvl], fun _ ↦ by grind [Lvl]⟩
    exact ⟨_, .exs hχ, e.exs_left⟩
  | all hsub ih =>
    intro hl
    exact exists_comb_right hP hψ hl₀ (.inr ((IsAnalHier.all hsub).of_le (hl.2 rfl)))
  | pi hsub ih =>
    intro hl
    exact exists_comb_right hP hψ hl₀ (.inr ((IsAnalHier.pi hsub).of_le (hl.2 rfl)))
  | lift Γ Γ' hsub ih =>
    intro hl
    exact ih hψ ⟨by grind [Lvl], fun _ ↦ by grind [Lvl]⟩

private lemma closed_succ {s : ℕ} {b : Bool} (hP : Closed Ξ ξ 𝚷 s b) : Closed Ξ ξ 𝚺 (s + 1) b :=
  fun _ _ _ _ hφ hψ ↦ exists_comb_left hP hφ ⟨le_rfl, fun h ↦ nomatch h⟩ hψ

private lemma closed_sigma (s : ℕ) (b : Bool) : Closed Ξ ξ 𝚺 s b := by
  induction s generalizing b with
  | zero => exact closed_zero _ _
  | succ s ih =>
    have h : Closed Ξ ξ 𝚷 s (!(!b)) := Closed.dual (ih (!b))
    exact closed_succ (Bool.not_not b ▸ h)

end Prenex

/-! ## Moving a uniquely determined number quantifier to the matrix -/

section Push

private lemma all_comm {M : Type u} {𝓢 : Set (Set M)} (hne : 𝓢.Nonempty) {A : M → Prop}
    (hu : ∀ i i', A i → A i' → i = i') (P : Set M → M → Prop) :
    (∀ X ∈ 𝓢, ∃ i, A i ∧ P X i) ↔ ∃ i, A i ∧ ∀ X ∈ 𝓢, P X i := by
  obtain ⟨X₀, h₀⟩ := hne
  constructor
  · intro h
    obtain ⟨i₀, hA₀, -⟩ := h X₀ h₀
    refine ⟨i₀, hA₀, fun X hX ↦ ?_⟩
    obtain ⟨i, hA, hP⟩ := h X hX
    obtain rfl := hu _ _ hA hA₀
    exact hP
  · rintro ⟨i, hA, h⟩ X hX
    exact ⟨i, hA, h X hX⟩

variable {Ξ ξ : Type u} {M : Type u} [FirstOrder.Tarski.Structure ℒₒᵣ M] {𝓢 : Set (Set M)}
  {F : Ξ → Set M} {f : ξ → M} {N n : ℕ}
  {R φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)}

/-- `R` determines its first number variable from the others, whatever the sets. -/
private def Determined (𝓢 : Set (Set M)) (F : Ξ → Set M) (f : ξ → M)
    (R : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)) : Prop :=
  ∀ (E : Fin N → Set M) (e : Fin n → M) (i i' : M),
    R.Eval 𝓢 F f E (i :> e) → R.Eval 𝓢 F f E (i' :> e) → i = i'

/-- Determinacy survives adding an (unused) bound set variable. -/
private lemma Determined.bmap_succ (hu : Determined 𝓢 F f R) :
    Determined 𝓢 F f (SecondOrder.Semiformula.bmap Fin.succ R) :=
  fun E' e i i' h h' ↦ hu (E' ∘ Fin.succ) e i i' ((eval_bmap Fin.succ R E' (i :> e)).1 h)
    ((eval_bmap Fin.succ R E' (i' :> e)).1 h')

/-- `χ` says `∃ i, R ∧ φ`, for `i` the first number variable. -/
private def Pushed (𝓢 : Set (Set M)) (F : Ξ → Set M) (f : ξ → M)
    (R φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)) (χ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n) :
    Prop :=
  ∀ (E : Fin N → Set M) (e : Fin n → M),
    χ.Eval 𝓢 F f E e ↔ ∃ i, R.Eval 𝓢 F f E (i :> e) ∧ φ.Eval 𝓢 F f E (i :> e)

/-- The step under a set quantifier `∃²`: the quantifier commutes with `∃ i` since the
witness `i` is the same for all sets. -/
private lemma Pushed.exs {φ' : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) (n + 1)}
    {χ' : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n}
    (h : Pushed 𝓢 F f (SecondOrder.Semiformula.bmap Fin.succ R) φ' χ') :
    Pushed 𝓢 F f R (∃² φ') (∃² χ') := by
  intro E e
  simp only [SecondOrder.Semiformula.eval_exs₁]
  constructor
  · rintro ⟨X, hX, hχ⟩
    obtain ⟨i, hi, hφ⟩ := (h (X :> E) e).1 hχ
    rw [eval_bmap, comp_succ] at hi
    exact ⟨i, hi, X, hX, hφ⟩
  · rintro ⟨i, hi, X, hX, hφ⟩
    refine ⟨X, hX, (h (X :> E) e).2 ⟨i, ?_, hφ⟩⟩
    rwa [eval_bmap, comp_succ]

/-- The step under a set quantifier `∀²`: the witness `i` is the same for all sets since `R`
determines it, and `𝓢` is nonempty. -/
private lemma Pushed.all (hne : 𝓢.Nonempty) (hu : Determined 𝓢 F f R)
    {φ' : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) (n + 1)}
    {χ' : SecondOrder.Semiformula ℒₒᵣ Ξ ξ (N + 1) n}
    (h : Pushed 𝓢 F f (SecondOrder.Semiformula.bmap Fin.succ R) φ' χ') :
    Pushed 𝓢 F f R (∀² φ') (∀² χ') := by
  intro E e
  have key : ∀ X ∈ 𝓢, χ'.Eval 𝓢 F f (X :> E) e ↔
      ∃ i, R.Eval 𝓢 F f E (i :> e) ∧ φ'.Eval 𝓢 F f (X :> E) (i :> e) := fun X _ ↦ by
    rw [h (X :> E) e]
    simp only [eval_bmap, comp_succ]
  simp only [SecondOrder.Semiformula.eval_fal₁]
  exact (forall₂_congr key).trans
    (all_comm hne (fun i i' h h' ↦ hu E e i i' h h')
      (fun X i ↦ φ'.Eval 𝓢 F f (X :> E) (i :> e)))

/-- A witness determined by an arithmetical condition `R` can be moved from the front of a
formula of the analytical hierarchy to its arithmetical matrix: the result stays in the same
class. The hypothesis `m = n + 1` lets the induction on the formula run over a variable index. -/
private lemma exists_push_aux {Γ : Polarity} {t m : ℕ}
    {φ R : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N m} (hφ : IsAnalHier Γ t φ) (hR : IsArith R)
    {n : ℕ} (hm : m = n + 1) :
    ∃ χ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n, IsAnalHier Γ t χ ∧
      ∀ {M : Type u} [FirstOrder.Tarski.Structure ℒₒᵣ M] (𝓢 : Set (Set M)), 𝓢.Nonempty →
        ∀ (F : Ξ → Set M) (f : ξ → M), Determined 𝓢 F f (hm ▸ R) →
          Pushed 𝓢 F f (hm ▸ R) (hm ▸ φ) χ := by
  induction hφ with
  | arith Γ s h =>
    subst hm
    refine ⟨∃¹ (R ⋏ _), .arith _ _ (.exs₁ _ (.and _ _ hR h)), ?_⟩
    intro M _ 𝓢 hne F f hu E e
    simp
  | @exs _ _ _ φ' _ ih =>
    subst hm
    obtain ⟨χ', hχ', e'⟩ := ih (hR.bmap (g := Fin.succ)) rfl
    exact ⟨∃² χ', .exs hχ', fun 𝓢 hne F f hu ↦ (e' 𝓢 hne F f hu.bmap_succ).exs⟩
  | @sigma _ _ _ φ' _ ih =>
    subst hm
    obtain ⟨χ', hχ', e'⟩ := ih (hR.bmap (g := Fin.succ)) rfl
    exact ⟨∃² χ', .sigma hχ', fun 𝓢 hne F f hu ↦ (e' 𝓢 hne F f hu.bmap_succ).exs⟩
  | @all _ _ _ φ' _ ih =>
    subst hm
    obtain ⟨χ', hχ', e'⟩ := ih (hR.bmap (g := Fin.succ)) rfl
    exact ⟨∀² χ', .all hχ', fun 𝓢 hne F f hu ↦
      Pushed.all hne hu (e' 𝓢 hne F f hu.bmap_succ)⟩
  | @pi _ _ _ φ' _ ih =>
    subst hm
    obtain ⟨χ', hχ', e'⟩ := ih (hR.bmap (g := Fin.succ)) rfl
    exact ⟨∀² χ', .pi hχ', fun 𝓢 hne F f hu ↦
      Pushed.all hne hu (e' 𝓢 hne F f hu.bmap_succ)⟩
  | lift Γ Γ' _ ih =>
    obtain ⟨χ, hχ, e⟩ := ih hR hm
    exact ⟨χ, .lift Γ Γ' hχ, e⟩

/-- A uniquely determined witness `∃ i, R ∧ φ` in front of a formula of the analytical
hierarchy moves to the arithmetical matrix. -/
private lemma exists_push {Γ : Polarity} {t N n : ℕ}
    {φ R : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} (hφ : IsAnalHier Γ t φ) (hR : IsArith R) :
    ∃ χ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n, IsAnalHier Γ t χ ∧
      ∀ {M : Type u} [FirstOrder.Tarski.Structure ℒₒᵣ M] (𝓢 : Set (Set M)), 𝓢.Nonempty →
        ∀ (F : Ξ → Set M) (f : ξ → M), Determined 𝓢 F f R → Pushed 𝓢 F f R φ χ :=
  exists_push_aux hφ hR rfl

end Push

/-! ## Uniformly `Σ¹ₛ` families -/

namespace Model

variable {𝔐 : Model.{u}} {s s' k : ℕ} {P Q : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}

/-! ### Substituting a set for the set variable -/

/-- The rewriting that substitutes the formula `ρ` for the only bound set variable. -/
private abbrev substSet {N₂ : ℕ} (ρ : SecondOrder.Semiformula ℒₒᵣ 𝔐.sets 𝔐.N N₂ 1) :
    SecondOrder.Rew ℒₒᵣ 𝔐.sets 1 𝔐.sets N₂ 𝔐.N :=
  SecondOrder.Rew.subst fun _ ↦ ρ

/-- Substituting an arithmetical formula for the set variable is an arithmetical rewriting. -/
private lemma arithRew_substSet {N₂ : ℕ} {ρ : SecondOrder.Semiformula ℒₒᵣ 𝔐.sets 𝔐.N N₂ 1}
    (hρ : IsArith ρ) : ArithRew (substSet ρ) :=
  ⟨fun _ ↦ hρ, fun X ↦ by simp [substSet]⟩

/-- If `ρ(x)` defines the set `G` (in the structure with the sets `E`), then substituting `ρ`
for the set variable of `φ` evaluates as `φ` at `G`. -/
private lemma eval_comp_set {N₂ k : ℕ} (φ : 𝔐.UFormula k)
    (ρ : SecondOrder.Semiformula ℒₒᵣ 𝔐.sets 𝔐.N N₂ 1) (E : Fin N₂ → Set 𝔐.N) (G : Set 𝔐.N)
    (hG : ∀ x, SecondOrder.Semiformula.Eval 𝔐.sets Subtype.val id E ![x] ρ ↔ x ∈ G)
    (v : Fin k → 𝔐.N) :
    SecondOrder.Semiformula.Eval 𝔐.sets Subtype.val id E v ((substSet ρ).app φ) ↔
      φ.Eval 𝔐.sets Subtype.val id ![G] v := by
  rw [eval_app]
  have h₁ : (fun X : 𝔐.sets ↦ {x | ((substSet ρ).fv X).Eval 𝔐.sets Subtype.val id E ![x]}) =
      Subtype.val := by
    funext X; ext x; simp [substSet]
  have h₂ : (fun X : Fin 1 ↦ {x | ((substSet ρ).bv X).Eval 𝔐.sets Subtype.val id E ![x]}) =
      ![G] := by
    funext X; ext x
    obtain rfl : X = 0 := Subsingleton.elim _ _
    simpa [substSet] using hG x
  rw [h₁, h₂]

namespace UDefinable

/-- Uniformly `Σ¹ₛ` families are uniformly `Σ¹ₛ'` for `s ≤ s'`. -/
lemma sigma1_mono (h : 𝔐.UDefinable (𝚺¹ s) P) (hs : s ≤ s') : 𝔐.UDefinable (𝚺¹ s') P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, hφ.of_le hs, hP⟩

private lemma closed_of_eqv {Γ : Polarity} (hc : ∀ b, Closed 𝔐.sets 𝔐.N Γ s b) (b : Bool)
    (hP : 𝔐.UDefinable (.analHier Γ s) P) (hQ : 𝔐.UDefinable (.analHier Γ s) Q)
    (hne : 𝔐.sets.Nonempty) {R : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hR : ∀ X v, R X v ↔ semOp b (P X v) (Q X v)) : 𝔐.UDefinable (.analHier Γ s) R := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  obtain ⟨χ, hχ, e⟩ := hc b 1 k φ ψ hφ hψ
  refine ⟨χ, hχ, fun X v ↦ ?_⟩
  rw [hR, hP, hQ]
  exact (e 𝔐.sets hne Subtype.val id ![X] v).symm

private lemma closed_pi (s : ℕ) (b : Bool) : Closed 𝔐.sets 𝔐.N 𝚷 s b := by
  have h := Closed.dual (closed_sigma (Ξ := 𝔐.sets) (ξ := 𝔐.N) s (!b))
  rwa [Bool.not_not] at h

/-- **Conjunction** of uniformly `Σ¹ₛ` families, for a model with a set: the quantifiers of
both formulas are moved to the front. -/
lemma sigma1_and (hne : 𝔐.sets.Nonempty) (hP : 𝔐.UDefinable (𝚺¹ s) P)
    (hQ : 𝔐.UDefinable (𝚺¹ s) Q) : 𝔐.UDefinable (𝚺¹ s) fun X v ↦ P X v ∧ Q X v :=
  closed_of_eqv (fun b ↦ closed_sigma s b) true hP hQ hne fun _ _ ↦ Iff.rfl

/-- **Disjunction** of uniformly `Σ¹ₛ` families, for a model with a set. -/
lemma sigma1_or (hne : 𝔐.sets.Nonempty) (hP : 𝔐.UDefinable (𝚺¹ s) P)
    (hQ : 𝔐.UDefinable (𝚺¹ s) Q) : 𝔐.UDefinable (𝚺¹ s) fun X v ↦ P X v ∨ Q X v :=
  closed_of_eqv (fun b ↦ closed_sigma s b) false hP hQ hne fun _ _ ↦ Iff.rfl

/-- **Conjunction** of uniformly `Π¹ₛ` families, for a model with a set. -/
lemma pi1_and (hne : 𝔐.sets.Nonempty) (hP : 𝔐.UDefinable (𝚷¹ s) P)
    (hQ : 𝔐.UDefinable (𝚷¹ s) Q) : 𝔐.UDefinable (𝚷¹ s) fun X v ↦ P X v ∧ Q X v :=
  closed_of_eqv (fun b ↦ closed_pi s b) true hP hQ hne fun _ _ ↦ Iff.rfl

/-- **Disjunction** of uniformly `Π¹ₛ` families, for a model with a set. -/
lemma pi1_or (hne : 𝔐.sets.Nonempty) (hP : 𝔐.UDefinable (𝚷¹ s) P)
    (hQ : 𝔐.UDefinable (𝚷¹ s) Q) : 𝔐.UDefinable (𝚷¹ s) fun X v ↦ P X v ∨ Q X v :=
  closed_of_eqv (fun b ↦ closed_pi s b) false hP hQ hne fun _ _ ↦ Iff.rfl

/-- Substituting a family of sets for the set variable of a uniformly `Σ¹ₛ` or `Π¹ₛ` family: if
membership in `F Z` is uniformly arithmetical in `Z`, then `Θ (F Z)` is uniformly in the same
class. -/
lemma analHier_comp_set {Γ : Polarity} {Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hΘ : 𝔐.UDefinable (.analHier Γ s) Θ) {F : Set 𝔐.N → Set 𝔐.N}
    (hF : 𝔐.UDefinable .arith (k := 1) fun Z u ↦ u 0 ∈ F Z) :
    𝔐.UDefinable (.analHier Γ s) fun Z v ↦ Θ (F Z) v := by
  obtain ⟨φ, hφ, hΘ⟩ := hΘ
  obtain ⟨ρ, hρ, hF⟩ := hF
  refine ⟨_, IsAnalHier.app (arithRew_substSet hρ) hφ, fun Z v ↦ ?_⟩
  change Θ (F Z) v ↔ _
  rw [hΘ]
  exact (eval_comp_set φ ρ ![Z] (F Z) (fun x ↦ (hF Z ![x]).symm) v).symm

/-- **`Σ¹ₛ` and a unique witness.** If an arithmetical condition `R` determines `i` uniquely, then
`∃ i, R(X, i) ∧ Φ(X, i)` is uniformly `Σ¹ₛ` for a uniformly `Σ¹ₛ` family `Φ`: the number
quantifier and the condition `R` move to the arithmetical matrix, where the unique `i` does not
depend on the set quantifiers. -/
lemma sigma1_exs_unique {Φ R : Set 𝔐.N → (Fin (k + 1) → 𝔐.N) → Prop}
    (hne : 𝔐.sets.Nonempty) (hΦ : 𝔐.UDefinable (𝚺¹ s) Φ) (hR : 𝔐.UDefinable .arith R)
    (hu : ∀ X v i i', R X (i :> v) → R X (i' :> v) → i = i') :
    𝔐.UDefinable (𝚺¹ s) fun X v ↦ ∃ i, R X (i :> v) ∧ Φ X (i :> v) := by
  obtain ⟨φ, hφ, hΦ⟩ := hΦ
  obtain ⟨ρ, hρ, hR⟩ := hR
  obtain ⟨χ, hχ, e⟩ := exists_push hφ hρ
  have hu' : ∀ (E : Fin 1 → Set 𝔐.N) (v : Fin k → 𝔐.N) (i i' : 𝔐.N),
      ρ.Eval 𝔐.sets Subtype.val id E (i :> v) → ρ.Eval 𝔐.sets Subtype.val id E (i' :> v) →
        i = i' := by
    intro E v i i' h h'
    have hE : E = ![E 0] := funext fun j ↦ by
      obtain rfl : j = 0 := Subsingleton.elim _ _
      rfl
    rw [hE] at h h'
    exact hu (E 0) v i i' ((hR _ _).2 h) ((hR _ _).2 h')
  refine ⟨χ, hχ, fun X v ↦ ?_⟩
  unfold URealize
  rw [e 𝔐.sets hne Subtype.val id hu' ![X] v]
  refine exists_congr fun i ↦ and_congr ?_ ?_
  · exact hR X (i :> v)
  · exact hΦ X (i :> v)

/-- The negation of a uniformly `Π¹ₛ` family is uniformly `Σ¹ₛ`. -/
lemma not_pi1 (h : 𝔐.UDefinable (𝚷¹ s) P) : 𝔐.UDefinable (𝚺¹ s) fun X v ↦ ¬P X v := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨∼φ, hφ.neg, fun X v ↦ (not_congr (hP X v)).trans urealize_neg.symm⟩

/-- The negation of a uniformly `Σ¹ₛ` family is uniformly `Π¹ₛ`. -/
lemma not_sigma1 (h : 𝔐.UDefinable (𝚺¹ s) P) : 𝔐.UDefinable (𝚷¹ s) fun X v ↦ ¬P X v := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨∼φ, hφ.neg, fun X v ↦ (not_congr (hP X v)).trans urealize_neg.symm⟩

/-- **Implication** from a uniformly `Π¹ₛ` to a uniformly `Σ¹ₛ` family is uniformly `Σ¹ₛ`, for a
model with a set. -/
lemma sigma1_imp (hne : 𝔐.sets.Nonempty) (hP : 𝔐.UDefinable (𝚷¹ s) P)
    (hQ : 𝔐.UDefinable (𝚺¹ s) Q) : 𝔐.UDefinable (𝚺¹ s) fun X v ↦ P X v → Q X v :=
  (sigma1_or hne (not_pi1 hP) hQ).of_iff fun _ _ ↦ imp_iff_not_or.symm

/-- **Implication** from a uniformly `Σ¹ₛ` to a uniformly `Π¹ₛ` family is uniformly `Π¹ₛ`, for a
model with a set. -/
lemma pi1_imp (hne : 𝔐.sets.Nonempty) (hP : 𝔐.UDefinable (𝚺¹ s) P)
    (hQ : 𝔐.UDefinable (𝚷¹ s) Q) : 𝔐.UDefinable (𝚷¹ s) fun X v ↦ P X v → Q X v :=
  (pi1_or hne (not_sigma1 hP) hQ).of_iff fun _ _ ↦ imp_iff_not_or.symm

end UDefinable

namespace Definable

variable {P Q : (Fin k → 𝔐.N) → Prop}

/-- The negation of a `Π¹ₛ` predicate is `Σ¹ₛ`. -/
lemma not_pi1 (h : 𝔐.Definable (𝚷¹ s) P) : 𝔐.Definable (𝚺¹ s) fun v ↦ ¬P v := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨∼φ, hφ.neg, fun v ↦ (not_congr (hP v)).trans realize_neg.symm⟩

/-- The negation of a `Σ¹ₛ` predicate is `Π¹ₛ`. -/
lemma not_sigma1 (h : 𝔐.Definable (𝚺¹ s) P) : 𝔐.Definable (𝚷¹ s) fun v ↦ ¬P v := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨∼φ, hφ.neg, fun v ↦ (not_congr (hP v)).trans realize_neg.symm⟩

/-- A `Γ¹ₛ` predicate is `Γ'¹ₛ₊₁` for either polarity `Γ'`. -/
lemma analHier_lift {Γ Γ' : Polarity} (h : 𝔐.Definable (.analHier Γ s) P) :
    𝔐.Definable (.analHier Γ' (s + 1)) P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, .lift Γ Γ' hφ, hP⟩

/-- Substituting a set `F` for the set variable of a uniformly `Σ¹ₛ` or `Π¹ₛ` family: if
membership in `F` is arithmetical, then `Θ F` is a predicate of the same class. -/
lemma analHier_comp_set {Γ : Polarity} {Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hΘ : 𝔐.UDefinable (.analHier Γ s) Θ) {F : Set 𝔐.N}
    (hF : 𝔐.Definable .arith (k := 1) fun u ↦ u 0 ∈ F) :
    𝔐.Definable (.analHier Γ s) fun v ↦ Θ F v := by
  obtain ⟨φ, hφ, hΘ⟩ := hΘ
  obtain ⟨ρ, hρ, hF⟩ := hF
  refine ⟨_, IsAnalHier.app (arithRew_substSet hρ) hφ, fun v ↦ ?_⟩
  change Θ F v ↔ _
  rw [hΘ]
  exact (eval_comp_set φ ρ ![] F (fun x ↦ (hF ![x]).symm) v).symm

/-- A uniformly `Γ¹ₛ` family that does not depend on its set is a `Γ¹ₛ` predicate. -/
private lemma of_udefinable_analHier {Γ : Polarity}
    (h : 𝔐.UDefinable (.analHier Γ s) fun _ v ↦ P v) : 𝔐.Definable (.analHier Γ s) P :=
  analHier_comp_set (F := ∅) h (const_false.of_iff fun v ↦ by simp)

/-- **Conjunction** of `Σ¹ₛ` predicates, for a model with a set. -/
lemma sigma1_and (hne : 𝔐.sets.Nonempty) (hP : 𝔐.Definable (𝚺¹ s) P)
    (hQ : 𝔐.Definable (𝚺¹ s) Q) : 𝔐.Definable (𝚺¹ s) fun v ↦ P v ∧ Q v :=
  of_udefinable_analHier
    (UDefinable.sigma1_and hne (UDefinable.of_definable hP) (UDefinable.of_definable hQ))

/-- **Disjunction** of `Σ¹ₛ` predicates, for a model with a set. -/
lemma sigma1_or (hne : 𝔐.sets.Nonempty) (hP : 𝔐.Definable (𝚺¹ s) P)
    (hQ : 𝔐.Definable (𝚺¹ s) Q) : 𝔐.Definable (𝚺¹ s) fun v ↦ P v ∨ Q v :=
  of_udefinable_analHier
    (UDefinable.sigma1_or hne (UDefinable.of_definable hP) (UDefinable.of_definable hQ))

/-- **Conjunction** of `Π¹ₛ` predicates, for a model with a set. -/
lemma pi1_and (hne : 𝔐.sets.Nonempty) (hP : 𝔐.Definable (𝚷¹ s) P)
    (hQ : 𝔐.Definable (𝚷¹ s) Q) : 𝔐.Definable (𝚷¹ s) fun v ↦ P v ∧ Q v :=
  of_udefinable_analHier
    (UDefinable.pi1_and hne (UDefinable.of_definable hP) (UDefinable.of_definable hQ))

/-- **Disjunction** of `Π¹ₛ` predicates, for a model with a set. -/
lemma pi1_or (hne : 𝔐.sets.Nonempty) (hP : 𝔐.Definable (𝚷¹ s) P)
    (hQ : 𝔐.Definable (𝚷¹ s) Q) : 𝔐.Definable (𝚷¹ s) fun v ↦ P v ∨ Q v :=
  of_udefinable_analHier
    (UDefinable.pi1_or hne (UDefinable.of_definable hP) (UDefinable.of_definable hQ))

/-- **Implication** from a `Π¹ₛ` to a `Σ¹ₛ` predicate is `Σ¹ₛ`, for a model with a set. -/
lemma sigma1_imp (hne : 𝔐.sets.Nonempty) (hP : 𝔐.Definable (𝚷¹ s) P)
    (hQ : 𝔐.Definable (𝚺¹ s) Q) : 𝔐.Definable (𝚺¹ s) fun v ↦ P v → Q v :=
  (sigma1_or hne (not_pi1 hP) hQ).of_iff fun _ ↦ imp_iff_not_or.symm

/-- **Implication** from a `Σ¹ₛ` to a `Π¹ₛ` predicate is `Π¹ₛ`, for a model with a set. -/
lemma pi1_imp (hne : 𝔐.sets.Nonempty) (hP : 𝔐.Definable (𝚺¹ s) P)
    (hQ : 𝔐.Definable (𝚷¹ s) Q) : 𝔐.Definable (𝚷¹ s) fun v ↦ P v → Q v :=
  (pi1_or hne (not_sigma1 hP) hQ).of_iff fun _ ↦ imp_iff_not_or.symm

end Definable

end Model

end ReverseMath
