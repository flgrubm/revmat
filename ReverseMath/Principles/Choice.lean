module

public import ReverseMath.Principles.ATR
public import ReverseMath.Deduction.Substitution

/-!
# Choice schemes

The schemes of `Σ¹ₖ` choice and dependent choice, the systems `Σ¹ₖ-AC₀` and `Σ¹ₖ-DC₀`, and
`Δ¹ₖ` comprehension ([Simpson2009], §VII.6 and §VIII.5).

## Main definitions

| scheme | statement |
|---|---|
| `Sigma1AC k` (`Σ¹ₖ-AC`) | `∀n ∃X θ(n, X) → ∃Y ∀n θ(n, Y_n)` |
| `Sigma1DC k` (`Σ¹ₖ-DC`) | `∀n ∀X ∃Y η(n, X, Y) → ∃Z ∀n η(n, Zⁿ, Z_n)` |
| `Delta1CA k` (`Δ¹ₖ-CA`) | a set defined by a `Σ¹ₖ` and by a `Π¹ₖ` formula exists |

* `Sigma1AC₀ 𝔐 k`, `Sigma1DC₀ 𝔐 k`: the systems, each [`ACA₀`](##ReverseMath.ACA₀) and the
  scheme.
* `Model.colsLT`: the part `Yⁿ` of `Y` made of the columns `Y_i` with `i < n`.

## Main results

* `Sigma1AC₀.delta1CA`: `Σ¹ₖ-AC₀` proves `Δ¹ₖ` comprehension ([Simpson2009], §VII.6): the set
  `{n | P n}` is read off the sets `Y_n` chosen for `∀n ∃X [(0 ∈ X ∧ φ(n)) ∨ (0 ∉ X ∧ ¬ψ(n))]`.
* `Sigma1AC₀.pi1_comprehension`, `Sigma1AC₀.sigma1_comprehension`: `Σ¹ₖ₊₁-AC₀` proves `Π¹ₖ` and
  `Σ¹ₖ` comprehension ([Simpson2009], §VII.6), since such a formula is both `Σ¹ₖ₊₁` and `Π¹ₖ₊₁`
  (`Model.Definable.analHier_lift`). `Sigma1AC₀.toPi11CA₀`: `Σ¹₂-AC₀` proves `Π¹₁-CA₀`, hence
  [`ATR₀`](##ReverseMath.ATR₀).
* `Sigma1DC₀.sigma1_ac`, `Sigma1DC₀.toSigma1AC₀`: `Σ¹ₖ-DC₀` proves `Σ¹ₖ-AC₀`.
* `Sigma1AC.mono`, `Sigma1DC.mono`, `Sigma1AC₀.of_le`, `Sigma1DC₀.of_le`: `Σ¹ₖ'-AC` implies
  `Σ¹ₖ-AC` for `k ≤ k'`, likewise for `DC` and the systems.
* `Model.sigma1AC_full`, `Model.sigma1DC_full`: the full ω-model satisfies both schemes, for
  every `k` (instances `Sigma1AC₀ full k`, `Sigma1DC₀ full k`).
* Closure of uniformly `Σ¹ₛ` and `Π¹ₛ` families
  ([`Model.UDefinable`](##ReverseMath.Model.UDefinable)) and of `Σ¹ₛ`, `Π¹ₛ` predicates
  ([`Model.Definable`](##ReverseMath.Model.Definable)), in models with a set (`ACA₀` and `RCA₀`
  give `∅`): under `∧`, `∨`, `→` (`sigma1_and`, `sigma1_or`, `sigma1_imp`, `pi1_and`, `pi1_or`,
  `pi1_imp`; the connective moves under the set quantifiers), under `¬` (`not_pi1`,
  `not_sigma1`), under substituting an arithmetical family of sets for the set variable
  (`UDefinable.analHier_comp_set`, `sigma1_comp_set`, `pi1_comp_set`; `Definable.analHier_comp_set`
  for a fixed set), and under `∃i` when an arithmetical condition determines `i`
  (`UDefinable.sigma1_exs_unique`).
Not covered: `ATR₀` proves `Σ¹₁-AC₀` ([Simpson2009], §V.8), which needs the normal form
theorem for `Σ¹₁` formulas and Kleene–Brouwer orderings of trees.

## Implementation notes

Both schemes quantify over formulas `θ` with a free set variable that are uniformly `Σ¹ₖ`
([`Model.UDefinable (𝚺¹ k)`](##ReverseMath.Model.UDefinable), in
[`Model.Uniform`](##ReverseMath.Model.Uniform)), with parameters. `Y_n` is the column
`{m | ⟪n, m⟫ ∈ Y}` ([`Model.column`](##ReverseMath.Model.column)) and `Yⁿ` the part of `Y` made of
the columns `Y_i` with `i < n` (`Model.colsLT`).

The tactic [`rm_definability`](##ReverseMath.Meta.Definability) proves the side conditions of
the schemes with these closure lemmas as rules: it reads a `Σ¹ₖ` formula from the outside in, and
applies the lemma for each `∧`, `∨`, `¬`, `→` above a set quantifier, `analHier_comp_set` for a
hypothesis `Θ` at a set built from the set variable, and `Definable.exs_sets` (`all_sets`) at the
set quantifier. The side condition `𝔐.sets.Nonempty` of the lemmas is found from `RCA₀ 𝔐`. The
proofs of `Sigma1AC₀.delta1CA` and `Sigma1DC₀.sigma1_ac` need no hand-applied lemma. Number
quantifiers `∃x` directly in front of `∃Y` with an arithmetical matrix commute with it and are
handled; over any other formula with set quantifiers `Σ¹ₖ` is not closed under `∃x` in general
(that is `Σ¹ₖ` choice itself). `sigma1_exs_unique` covers a unique witness, which the tactic
cannot check, so it is applied by hand.

The relation `η` of `Σ¹ₖ-DC` has two set variables, while a uniformly definable family has one
(`Model.UDefinable`). `η` is therefore required to be uniformly `Σ¹ₖ` on the *join* of its two
arguments: the family `Z ↦ η(n, Z₀, Z₁)` of the columns `Z₀`, `Z₁` of one set `Z`.

The numbering follows [`Pi11CA₀`](##ReverseMath.Pi11CA₀) (`Π¹₁`): `Sigma1` is `Σ¹`, and `k` the
level.

## See also

* [`Principles.ATR`](##ReverseMath.Principles.ATR): arithmetical transfinite recursion, which
  defines `Model.column`.
* [`Model.Uniform`](##ReverseMath.Model.Uniform): uniformly definable families of predicates.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Closure of the analytical hierarchy under connectives and substitution -/

section Prenex

variable {Ξ ξ : Type u} {N n : ℕ}

/-- The connective `∧` (`b = true`) or `∨` (`b = false`) on propositions. -/
def semOp (b : Bool) (A B : Prop) : Prop := if b then A ∧ B else A ∨ B

/-- The formula `φ ⋏ ψ` (`b = true`) or `φ ⋎ ψ` (`b = false`). -/
def comb (b : Bool) (φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n) :
    SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n := if b then φ ⋏ ψ else φ ⋎ ψ

/-- `χ` is equivalent to the connective `b` of `φ` and `ψ` in every Henkin structure whose
second-order part is nonempty. -/
def Eqv (b : Bool) (χ φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n) : Prop :=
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

namespace IsAnalHier

variable {Γ Γ' : Polarity} {s t : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}

/-- The levels of the analytical hierarchy are cumulative, within one polarity. -/
lemma of_le (h : IsAnalHier Γ s φ) (hst : s ≤ t) : IsAnalHier Γ t φ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  clear hst
  induction d with
  | zero => exact h
  | succ d ih => exact .lift Γ Γ ih

/-- A `Σ¹₀` or `Π¹₀` formula is arithmetical. -/
lemma isArith_of_zero (h : IsAnalHier Γ 0 φ) : IsArith φ := by
  cases h with
  | arith _ _ h => exact h

end IsAnalHier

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

section Subst

variable {Ξ ξ : Type u}

/-- A rewriting of set variables is *arithmetical* if it substitutes arithmetical formulas. -/
private def ArithRew {N₁ N₂ : ℕ} (Ω : SecondOrder.Rew ℒₒᵣ Ξ N₁ Ξ N₂ ξ) : Prop :=
  (∀ X, IsArith (Ω.bv X)) ∧ ∀ X, IsArith (Ω.fv X)

private lemma ArithRew.q {N₁ N₂ : ℕ} {Ω : SecondOrder.Rew ℒₒᵣ Ξ N₁ Ξ N₂ ξ} (h : ArithRew Ω) :
    ArithRew Ω.q := by
  refine ⟨fun X ↦ ?_, fun X ↦ ?_⟩
  · cases X using Fin.cases
    · simp
    · simpa using (h.1 _).bmap
  · simpa using (h.2 X).bmap

open SecondOrder.Semiformula in
private lemma isArith_app {N₁ N₂ n : ℕ} {Ω : SecondOrder.Rew ℒₒᵣ Ξ N₁ Ξ N₂ ξ}
    (hΩ : ArithRew Ω) {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N₁ n} (h : IsArith φ) :
    IsArith (Ω.app φ) := by
  induction h with
  | rel R v => simp
  | nrel R v => simp
  | bvar => exact ((hΩ.1 _).rew _)
  | nbvar =>
    rename_i X t
    simpa [← LogicalConnective.HomClass.map_neg] using
      (hΩ.1 X).neg.rew (FirstOrder.Rew.subst ![t])
  | fvar => exact ((hΩ.2 _).rew _)
  | nfvar =>
    rename_i X t
    simpa [← LogicalConnective.HomClass.map_neg] using
      (hΩ.2 X).neg.rew (FirstOrder.Rew.subst ![t])
  | verum => simp
  | falsum => simp
  | and _ _ _ _ ih₁ ih₂ => simpa using IsSecondOrderQuantifierFree.and _ _ ih₁ ih₂
  | or _ _ _ _ ih₁ ih₂ => simpa using IsSecondOrderQuantifierFree.or _ _ ih₁ ih₂
  | all₁ _ _ ih => simpa using IsSecondOrderQuantifierFree.all₁ _ ih
  | exs₁ _ _ ih => simpa using IsSecondOrderQuantifierFree.exs₁ _ ih

private lemma isAnalHier_app {Γ : Polarity} {s N₁ N₂ n : ℕ}
    {Ω : SecondOrder.Rew ℒₒᵣ Ξ N₁ Ξ N₂ ξ} (hΩ : ArithRew Ω)
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N₁ n} (h : IsAnalHier Γ s φ) :
    IsAnalHier Γ s (Ω.app φ) := by
  induction h generalizing N₂ with
  | arith Γ s h => exact .arith Γ s (isArith_app hΩ h)
  | exs _ ih => simpa using IsAnalHier.exs (ih hΩ.q)
  | all _ ih => simpa using IsAnalHier.all (ih hΩ.q)
  | sigma _ ih => simpa using IsAnalHier.sigma (ih hΩ.q)
  | pi _ ih => simpa using IsAnalHier.pi (ih hΩ.q)
  | lift Γ Γ' _ ih => exact .lift Γ Γ' (ih hΩ)

end Subst

section Push

variable {Ξ ξ : Type u}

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

/-- A witness determined by an arithmetical condition `R` can be moved from the front of a
formula of the analytical hierarchy to its arithmetical matrix: the result stays in the same
class. -/
private lemma exists_push_aux {Γ : Polarity} {t N m : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N m}
    (hφ : IsAnalHier Γ t φ) {R : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N m} (hR : IsArith R) {n : ℕ}
    (hm : m = n + 1) :
    ∃ χ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n, IsAnalHier Γ t χ ∧
      ∀ {M : Type u} [FirstOrder.Tarski.Structure ℒₒᵣ M] (𝓢 : Set (Set M)), 𝓢.Nonempty →
        ∀ (F : Ξ → Set M) (f : ξ → M),
          (∀ (E : Fin N → Set M) (e : Fin n → M) (i i' : M),
            (hm ▸ R).Eval 𝓢 F f E (i :> e) → (hm ▸ R).Eval 𝓢 F f E (i' :> e) → i = i') →
          ∀ (E : Fin N → Set M) (e : Fin n → M), χ.Eval 𝓢 F f E e ↔
            ∃ i, (hm ▸ R).Eval 𝓢 F f E (i :> e) ∧ (hm ▸ φ).Eval 𝓢 F f E (i :> e) := by
  induction hφ with
  | arith Γ s h =>
    subst hm
    refine ⟨∃¹ (R ⋏ _), .arith _ _ (.exs₁ _ (.and _ _ hR h)), ?_⟩
    intro M _ 𝓢 hne F f hu E e
    simp
  | @exs _ _ _ φ' _ ih =>
    subst hm
    obtain ⟨χ', hχ', e'⟩ := ih (hR.bmap (g := Fin.succ)) rfl
    refine ⟨∃² χ', .exs hχ', ?_⟩
    intro M _ 𝓢 hne F f hu E e
    have hu' : ∀ (E' : Fin (_ + 1) → Set M) (e : Fin n → M) (i i' : M),
        (SecondOrder.Semiformula.bmap Fin.succ R).Eval 𝓢 F f E' (i :> e) →
        (SecondOrder.Semiformula.bmap Fin.succ R).Eval 𝓢 F f E' (i' :> e) → i = i' :=
      fun E' e i i' h h' ↦ hu (E' ∘ Fin.succ) e i i'
        ((eval_bmap (𝓢 := 𝓢) (F := F) (f := f) Fin.succ R E' (i :> e)).1 h)
        ((eval_bmap (𝓢 := 𝓢) (F := F) (f := f) Fin.succ R E' (i' :> e)).1 h')
    simp only [SecondOrder.Semiformula.eval_exs₁]
    constructor
    · rintro ⟨X, hX, h⟩
      obtain ⟨i, hi, hφ⟩ := (e' 𝓢 hne F f hu' (X :> E) e).1 h
      rw [eval_bmap, comp_succ] at hi
      exact ⟨i, hi, X, hX, hφ⟩
    · rintro ⟨i, hi, X, hX, hφ⟩
      refine ⟨X, hX, (e' 𝓢 hne F f hu' (X :> E) e).2 ⟨i, ?_, hφ⟩⟩
      rwa [eval_bmap, comp_succ]
  | @all _ _ _ φ' _ ih =>
    subst hm
    obtain ⟨χ', hχ', e'⟩ := ih (hR.bmap (g := Fin.succ)) rfl
    refine ⟨∀² χ', .all hχ', ?_⟩
    intro M _ 𝓢 hne F f hu E e
    have hu' : ∀ (E' : Fin (_ + 1) → Set M) (e : Fin n → M) (i i' : M),
        (SecondOrder.Semiformula.bmap Fin.succ R).Eval 𝓢 F f E' (i :> e) →
        (SecondOrder.Semiformula.bmap Fin.succ R).Eval 𝓢 F f E' (i' :> e) → i = i' :=
      fun E' e i i' h h' ↦ hu (E' ∘ Fin.succ) e i i'
        ((eval_bmap (𝓢 := 𝓢) (F := F) (f := f) Fin.succ R E' (i :> e)).1 h)
        ((eval_bmap (𝓢 := 𝓢) (F := F) (f := f) Fin.succ R E' (i' :> e)).1 h')
    have hu0 : ∀ i i', R.Eval 𝓢 F f E (i :> e) → R.Eval 𝓢 F f E (i' :> e) → i = i' :=
      fun i i' h h' ↦ hu E e i i' h h'
    have key : ∀ X ∈ 𝓢, χ'.Eval 𝓢 F f (X :> E) e ↔
        ∃ i, R.Eval 𝓢 F f E (i :> e) ∧ φ'.Eval 𝓢 F f (X :> E) (i :> e) := fun X _ ↦ by
      rw [e' 𝓢 hne F f hu' (X :> E) e]
      simp only [eval_bmap, comp_succ]
    simp only [SecondOrder.Semiformula.eval_fal₁]
    exact (forall₂_congr key).trans
      (all_comm hne hu0 (fun X i ↦ φ'.Eval 𝓢 F f (X :> E) (i :> e)))
  | @sigma _ _ _ φ' _ ih =>
    subst hm
    obtain ⟨χ', hχ', e'⟩ := ih (hR.bmap (g := Fin.succ)) rfl
    refine ⟨∃² χ', .sigma hχ', ?_⟩
    intro M _ 𝓢 hne F f hu E e
    have hu' : ∀ (E' : Fin (_ + 1) → Set M) (e : Fin n → M) (i i' : M),
        (SecondOrder.Semiformula.bmap Fin.succ R).Eval 𝓢 F f E' (i :> e) →
        (SecondOrder.Semiformula.bmap Fin.succ R).Eval 𝓢 F f E' (i' :> e) → i = i' :=
      fun E' e i i' h h' ↦ hu (E' ∘ Fin.succ) e i i'
        ((eval_bmap (𝓢 := 𝓢) (F := F) (f := f) Fin.succ R E' (i :> e)).1 h)
        ((eval_bmap (𝓢 := 𝓢) (F := F) (f := f) Fin.succ R E' (i' :> e)).1 h')
    simp only [SecondOrder.Semiformula.eval_exs₁]
    constructor
    · rintro ⟨X, hX, h⟩
      obtain ⟨i, hi, hφ⟩ := (e' 𝓢 hne F f hu' (X :> E) e).1 h
      rw [eval_bmap, comp_succ] at hi
      exact ⟨i, hi, X, hX, hφ⟩
    · rintro ⟨i, hi, X, hX, hφ⟩
      refine ⟨X, hX, (e' 𝓢 hne F f hu' (X :> E) e).2 ⟨i, ?_, hφ⟩⟩
      rwa [eval_bmap, comp_succ]
  | @pi _ _ _ φ' _ ih =>
    subst hm
    obtain ⟨χ', hχ', e'⟩ := ih (hR.bmap (g := Fin.succ)) rfl
    refine ⟨∀² χ', .pi hχ', ?_⟩
    intro M _ 𝓢 hne F f hu E e
    have hu' : ∀ (E' : Fin (_ + 1) → Set M) (e : Fin n → M) (i i' : M),
        (SecondOrder.Semiformula.bmap Fin.succ R).Eval 𝓢 F f E' (i :> e) →
        (SecondOrder.Semiformula.bmap Fin.succ R).Eval 𝓢 F f E' (i' :> e) → i = i' :=
      fun E' e i i' h h' ↦ hu (E' ∘ Fin.succ) e i i'
        ((eval_bmap (𝓢 := 𝓢) (F := F) (f := f) Fin.succ R E' (i :> e)).1 h)
        ((eval_bmap (𝓢 := 𝓢) (F := F) (f := f) Fin.succ R E' (i' :> e)).1 h')
    have hu0 : ∀ i i', R.Eval 𝓢 F f E (i :> e) → R.Eval 𝓢 F f E (i' :> e) → i = i' :=
      fun i i' h h' ↦ hu E e i i' h h'
    have key : ∀ X ∈ 𝓢, χ'.Eval 𝓢 F f (X :> E) e ↔
        ∃ i, R.Eval 𝓢 F f E (i :> e) ∧ φ'.Eval 𝓢 F f (X :> E) (i :> e) := fun X _ ↦ by
      rw [e' 𝓢 hne F f hu' (X :> E) e]
      simp only [eval_bmap, comp_succ]
    simp only [SecondOrder.Semiformula.eval_fal₁]
    exact (forall₂_congr key).trans
      (all_comm hne hu0 (fun X i ↦ φ'.Eval 𝓢 F f (X :> E) (i :> e)))
  | lift Γ Γ' _ ih =>
    obtain ⟨χ, hχ, e⟩ := ih hR hm
    exact ⟨χ, .lift Γ Γ' hχ, e⟩

private lemma exists_push {Γ : Polarity} {t N n : ℕ}
    {φ R : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N (n + 1)} (hφ : IsAnalHier Γ t φ) (hR : IsArith R) :
    ∃ χ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n, IsAnalHier Γ t χ ∧
      ∀ {M : Type u} [FirstOrder.Tarski.Structure ℒₒᵣ M] (𝓢 : Set (Set M)), 𝓢.Nonempty →
        ∀ (F : Ξ → Set M) (f : ξ → M),
          (∀ (E : Fin N → Set M) (e : Fin n → M) (i i' : M),
            R.Eval 𝓢 F f E (i :> e) → R.Eval 𝓢 F f E (i' :> e) → i = i') →
          ∀ (E : Fin N → Set M) (e : Fin n → M), χ.Eval 𝓢 F f E e ↔
            ∃ i, R.Eval 𝓢 F f E (i :> e) ∧ φ.Eval 𝓢 F f E (i :> e) :=
  exists_push_aux hφ hR rfl

end Push

/-! ## Uniformly `Σ¹ₛ` families -/

namespace Model

variable {𝔐 : Model.{u}} {s s' k : ℕ} {P Q : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}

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
  let Ω : SecondOrder.Rew ℒₒᵣ 𝔐.sets 1 𝔐.sets 1 𝔐.N := SecondOrder.Rew.subst fun _ ↦ ρ
  have hΩ : ArithRew Ω := ⟨fun _ ↦ hρ, fun X ↦ by simp [Ω]⟩
  refine ⟨Ω.app φ, isAnalHier_app hΩ hφ, fun Z v ↦ ?_⟩
  · change Θ (F Z) v ↔ _
    rw [hΘ]
    unfold URealize
    rw [eval_app]
    have h₁ : (fun X : 𝔐.sets ↦ {x | (Ω.fv X).Eval 𝔐.sets Subtype.val id ![Z] ![x]}) =
        Subtype.val := by
      funext X; ext x; simp [Ω]
    have h₂ : (fun X : Fin 1 ↦ {x | (Ω.bv X).Eval 𝔐.sets Subtype.val id ![Z] ![x]}) =
        ![F Z] := by
      funext X; ext x
      obtain rfl : X = 0 := Subsingleton.elim _ _
      have := hF Z ![x]
      simpa [URealize, Ω] using this.symm
    rw [h₁, h₂]

/-- Substituting a family of sets for the set variable of a uniformly `Σ¹ₛ` family: if
membership in `F Z` is uniformly arithmetical in `Z`, then `Θ (F Z)` is uniformly `Σ¹ₛ`. -/
lemma sigma1_comp_set {Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hΘ : 𝔐.UDefinable (𝚺¹ s) Θ) {F : Set 𝔐.N → Set 𝔐.N}
    (hF : 𝔐.UDefinable .arith (k := 1) fun Z u ↦ u 0 ∈ F Z) :
    𝔐.UDefinable (𝚺¹ s) fun Z v ↦ Θ (F Z) v :=
  analHier_comp_set hΘ hF

/-- Substituting a family of sets for the set variable of a uniformly `Π¹ₛ` family: if
membership in `F Z` is uniformly arithmetical in `Z`, then `Θ (F Z)` is uniformly `Π¹ₛ`. -/
lemma pi1_comp_set {Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (hΘ : 𝔐.UDefinable (𝚷¹ s) Θ) {F : Set 𝔐.N → Set 𝔐.N}
    (hF : 𝔐.UDefinable .arith (k := 1) fun Z u ↦ u 0 ∈ F Z) :
    𝔐.UDefinable (𝚷¹ s) fun Z v ↦ Θ (F Z) v :=
  analHier_comp_set hΘ hF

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
  let Ω : SecondOrder.Rew ℒₒᵣ 𝔐.sets 1 𝔐.sets 0 𝔐.N := SecondOrder.Rew.subst fun _ ↦ ρ
  have hΩ : ArithRew Ω := ⟨fun _ ↦ hρ, fun X ↦ by simp [Ω]⟩
  refine ⟨Ω.app φ, isAnalHier_app hΩ hφ, fun v ↦ ?_⟩
  · change Θ F v ↔ _
    rw [hΘ]
    unfold URealize Realize
    rw [eval_app]
    have h₁ : (fun X : 𝔐.sets ↦ {x | (Ω.fv X).Eval 𝔐.sets Subtype.val id ![] ![x]}) =
        Subtype.val := by
      funext X; ext x; simp [Ω]
    have h₂ : (fun X : Fin 1 ↦ {x | (Ω.bv X).Eval 𝔐.sets Subtype.val id ![] ![x]}) =
        ![F] := by
      funext X; ext x
      obtain rfl : X = 0 := Subsingleton.elim _ _
      have := hF ![x]
      simpa [Realize, Ω] using this.symm
    rw [h₁, h₂]

/-- A uniformly `Γ¹ₛ` family that does not depend on its set is a `Γ¹ₛ` predicate. -/
lemma of_udefinable_analHier {Γ : Polarity}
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

/-- Simpson's `Yⁿ`: the part of `Y` made of the columns `Yᵢ` with `i < n`. -/
def colsLT [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (Y : Set 𝔐.N) (n : 𝔐.N) : Set 𝔐.N := {p | π₁ p < n ∧ p ∈ Y}

variable [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] {Y : Set 𝔐.N} {i j n : 𝔐.N}

/-- `⟪i, n⟫ ∈ Yʲ` iff `i < j` and `⟪i, n⟫ ∈ Y`. -/
@[simp] lemma pair_mem_colsLT : ⟪i, n⟫ ∈ colsLT Y j ↔ i < j ∧ ⟪i, n⟫ ∈ Y := by
  simp [colsLT]

end Model

open Model

/-! ## The choice schemes and their systems -/

/-- `Δ¹ₖ` comprehension ([Simpson2009], §VII.6): a set defined both by a `Σ¹ₖ` and by a `Π¹ₖ`
formula with parameters is in the model. -/
def Delta1CA (𝔐 : Model.{u}) (k : ℕ) : Prop :=
  ∀ P : 𝔐.N → Prop, 𝔐.DefinablePred (𝚺¹ k) P → 𝔐.DefinablePred (𝚷¹ k) P → {x | P x} ∈ 𝔐.sets

variable (𝔐 : Model.{u}) [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- **`Σ¹ₖ` choice** ([Simpson2009], Definition VII.6.1): if `∀n ∃X θ(n, X)` for a uniformly `Σ¹ₖ`
formula `θ` with
parameters, then there is a set `Y` with `∀n θ(n, Y_n)`, where `Y_n` is the `n`-th column of
`Y`. -/
def Sigma1AC (k : ℕ) : Prop :=
  ∀ Θ : Set 𝔐.N → 𝔐.N → Prop, 𝔐.UDefinablePred (𝚺¹ k) Θ →
    (∀ n, ∃ X ∈ 𝔐.sets, Θ X n) → ∃ Y ∈ 𝔐.sets, ∀ n, Θ (column Y n) n

/-- **`Σ¹ₖ` dependent choice** ([Simpson2009], Definition VII.6.1): if `∀n ∀X ∃Y η(n, X, Y)` for a
relation `η` that is uniformly `Σ¹ₖ` with parameters on the join of its set arguments (the family
`Z ↦ η(n, Z₀, Z₁)` of the columns `Z₀`, `Z₁` of `Z`), then there is a set `Z` with
`∀n η(n, Zⁿ, Z_n)`, where `Zⁿ` is the part of `Z` below `n` and `Z_n` its `n`-th column. -/
def Sigma1DC (k : ℕ) : Prop :=
  ∀ η : 𝔐.N → Set 𝔐.N → Set 𝔐.N → Prop,
    𝔐.UDefinable (𝚺¹ k) (k := 1) (fun Z v ↦ η (v 0) (column Z 0) (column Z 1)) →
    (∀ n, ∀ X ∈ 𝔐.sets, ∃ Y ∈ 𝔐.sets, η n X Y) →
      ∃ Z ∈ 𝔐.sets, ∀ n, η n (colsLT Z n) (column Z n)

/-- `𝔐` is a model of `Σ¹ₖ-AC₀`: `ACA₀` and `Σ¹ₖ` choice. -/
class Sigma1AC₀ (𝔐 : Model.{u}) (k : ℕ) : Prop extends ACA₀ 𝔐 where
  /-- `Σ¹ₖ` choice. -/
  sigma1_ac : Sigma1AC 𝔐 k

/-- `𝔐` is a model of `Σ¹ₖ-DC₀`: `ACA₀` and `Σ¹ₖ` dependent choice. -/
class Sigma1DC₀ (𝔐 : Model.{u}) (k : ℕ) : Prop extends ACA₀ 𝔐 where
  /-- `Σ¹ₖ` dependent choice. -/
  sigma1_dc : Sigma1DC 𝔐 k

/-- A model of `ACA₀` is a model of `Σ¹ₖ-AC₀` iff `Σ¹ₖ` choice holds in it. -/
lemma sigma1AC₀_iff_of_aca₀ (𝔐 : Model.{u}) [ACA₀ 𝔐] (k : ℕ) : Sigma1AC₀ 𝔐 k ↔ Sigma1AC 𝔐 k :=
  ⟨fun h ↦ h.sigma1_ac, fun h ↦ { sigma1_ac := h }⟩

/-- A model of `ACA₀` is a model of `Σ¹ₖ-DC₀` iff `Σ¹ₖ` dependent choice holds in it. -/
lemma sigma1DC₀_iff_of_aca₀ (𝔐 : Model.{u}) [ACA₀ 𝔐] (k : ℕ) : Sigma1DC₀ 𝔐 k ↔ Sigma1DC 𝔐 k :=
  ⟨fun h ↦ h.sigma1_dc, fun h ↦ { sigma1_dc := h }⟩

variable {𝔐}

/-! ## Monotonicity in `k` -/

/-- `Σ¹ₖ₊ⱼ` choice implies `Σ¹ₖ` choice: a `Σ¹ₖ` formula is `Σ¹ₖ'` for `k ≤ k'`. -/
lemma Sigma1AC.mono {k k' : ℕ} (hk : k ≤ k') (h : Sigma1AC 𝔐 k') : Sigma1AC 𝔐 k :=
  fun Θ hΘ hex ↦ h Θ (hΘ.sigma1_mono hk) hex

/-- `Σ¹ₖ'` dependent choice implies `Σ¹ₖ` dependent choice for `k ≤ k'`. -/
lemma Sigma1DC.mono {k k' : ℕ} (hk : k ≤ k') (h : Sigma1DC 𝔐 k') : Sigma1DC 𝔐 k :=
  fun η hη hex ↦ h η (hη.sigma1_mono hk) hex

omit [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
/-- `Σ¹ₖ'-AC₀` implies `Σ¹ₖ-AC₀` for `k ≤ k'`. -/
lemma Sigma1AC₀.of_le {k k' : ℕ} (hk : k ≤ k') [h : Sigma1AC₀ 𝔐 k'] : Sigma1AC₀ 𝔐 k :=
  { h.toACA₀ with sigma1_ac := Sigma1AC.mono hk h.sigma1_ac }

omit [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] in
/-- `Σ¹ₖ'-DC₀` implies `Σ¹ₖ-DC₀` for `k ≤ k'`. -/
lemma Sigma1DC₀.of_le {k k' : ℕ} (hk : k ≤ k') [h : Sigma1DC₀ 𝔐 k'] : Sigma1DC₀ 𝔐 k :=
  { h.toACA₀ with sigma1_dc := Sigma1DC.mono hk h.sigma1_dc }

/-! ## The full ω-model -/

namespace Model

/-- In the full ω-model, every instance of `Σ¹ₖ` choice holds (and indeed every instance of
choice for any `θ`): the sets `Y_n` are chosen in the metatheory. -/
lemma sigma1AC_full (k : ℕ) : Sigma1AC full k := by
  intro Θ _ h
  choose g hg using h
  refine ⟨{p | π₂ p ∈ g (π₁ p)}, Set.mem_univ _, fun n ↦ ?_⟩
  have : column {p | π₂ p ∈ g (π₁ p)} n = g n := by
    ext m; simp [column]
  rw [this]
  exact (hg n).2

/-- In the full ω-model, every instance of `Σ¹ₖ` dependent choice holds: the columns are built by
well-founded recursion on `n`. -/
lemma sigma1DC_full (k : ℕ) : Sigma1DC full k := by
  intro η _ h
  choose g hg using fun n (X : Set full.N) ↦ h n X (Set.mem_univ _)
  have hwf : WellFounded fun a b : full.N ↦ a < b := Nat.lt_wfRel.wf
  let F : full.N → Set full.N := hwf.fix fun n ih ↦
    g n {p | ∃ h : π₁ p < n, π₂ p ∈ ih (π₁ p) h}
  refine ⟨{p | π₂ p ∈ F (π₁ p)}, Set.mem_univ _, fun n ↦ ?_⟩
  have h1 : column {p | π₂ p ∈ F (π₁ p)} n = F n := by
    ext m; simp [column]
  have h2 : colsLT {p | π₂ p ∈ F (π₁ p)} n = {p | ∃ h : π₁ p < n, π₂ p ∈ F (π₁ p)} := by
    ext p; simp [colsLT]
  have h3 : F n = g n {p | ∃ h : π₁ p < n, π₂ p ∈ F (π₁ p)} :=
    hwf.fix_eq _ n
  rw [h1, h2, h3]
  exact (hg _ _).2

/-- The full ω-model is a model of `Σ¹ₖ-AC₀` for every `k`. -/
instance (k : ℕ) : Sigma1AC₀ full k where
  sigma1_ac := sigma1AC_full k

/-- The full ω-model is a model of `Σ¹ₖ-DC₀` for every `k`. -/
instance (k : ℕ) : Sigma1DC₀ full k where
  sigma1_dc := sigma1DC_full k

end Model

/-! ## `Δ¹ₖ` comprehension -/

namespace Sigma1AC₀

variable {k : ℕ} [Sigma1AC₀ 𝔐 k]

/-- **`Σ¹ₖ-AC₀` proves `Δ¹ₖ` comprehension** ([Simpson2009], §VII.6). For `P` defined by a `Σ¹ₖ`
formula and by a `Π¹ₖ` formula, every `n` has a set `X` with `θ(n, X)`, where
`θ(n, X)` is `(0 ∈ X ∧ P n) ∨ (0 ∉ X ∧ ¬P n)`, uniformly `Σ¹ₖ` as `¬P` is. The sets `Y_n` given
by choice then decide `P`: `P n` iff `0 ∈ Y_n`, an arithmetical condition on `Y`. -/
theorem delta1CA : Delta1CA 𝔐 k := by
  intro P hP₁ hP₂
  have hθ : 𝔐.UDefinablePred (𝚺¹ k) fun X n ↦ (0 ∈ X ∧ P n) ∨ (0 ∉ X ∧ ¬P n) := by
    rm_definability
  have hex : ∀ n, ∃ X ∈ 𝔐.sets, (0 ∈ X ∧ P n) ∨ (0 ∉ X ∧ ¬P n) := fun n ↦ by
    by_cases hn : P n
    · exact ⟨{0}, RCA₀.singleton_mem 0, .inl ⟨rfl, hn⟩⟩
    · exact ⟨∅, RCA₀.empty_mem, .inr ⟨by simp, hn⟩⟩
  obtain ⟨Y, hY, h⟩ := Sigma1AC₀.sigma1_ac _ hθ hex
  have hS : {n | ⟪n, 0⟫ ∈ Y} ∈ 𝔐.sets := ACA₀.setOf_mem
  have e : {x | P x} = {n | ⟪n, 0⟫ ∈ Y} := by
    ext n
    have := h n
    simp only [mem_column, Set.mem_ofPred_eq] at this ⊢
    grind
  rw [e]
  exact hS

/-- **`Σ¹ₖ₊₁-AC₀` proves `Π¹ₖ` comprehension** ([Simpson2009], §VII.6). A `Π¹ₖ` formula is both
`Σ¹ₖ₊₁` and `Π¹ₖ₊₁`, so `Δ¹ₖ₊₁` comprehension gives the set it defines. -/
theorem pi1_comprehension {k : ℕ} [Sigma1AC₀ 𝔐 (k + 1)] : 𝔐.ComprehensionScheme (𝚷¹ k) :=
  fun _ hP ↦ delta1CA _ (hP.analHier_lift) (hP.analHier_lift)

/-- **`Σ¹ₖ₊₁-AC₀` proves `Σ¹ₖ` comprehension** ([Simpson2009], §VII.6): as for `Π¹ₖ`, a `Σ¹ₖ`
formula is both `Σ¹ₖ₊₁` and `Π¹ₖ₊₁`. -/
theorem sigma1_comprehension {k : ℕ} [Sigma1AC₀ 𝔐 (k + 1)] : 𝔐.ComprehensionScheme (𝚺¹ k) :=
  fun _ hP ↦ delta1CA _ (hP.analHier_lift) (hP.analHier_lift)

end Sigma1AC₀

/-- `Σ¹₂-AC₀` proves `Π¹₁-CA₀` ([Simpson2009], §VII.6): `Π¹₁` comprehension is the case
`k = 1` of `Σ¹ₖ₊₁-AC₀` proving `Π¹ₖ` comprehension. With
[`Pi11CA₀.toATR₀`](##ReverseMath.Pi11CA₀.toATR₀) it gives `ATR₀`. -/
instance Sigma1AC₀.toPi11CA₀ [Sigma1AC₀ 𝔐 2] : Pi11CA₀ 𝔐 where
  pi11_comprehension := Sigma1AC₀.pi1_comprehension (k := 1)

/-! ## `Σ¹ₖ-DC₀` proves `Σ¹ₖ-AC₀` -/

namespace Sigma1DC₀

variable {k : ℕ} [Sigma1DC₀ 𝔐 k]

/-- **`Σ¹ₖ-DC₀` proves `Σ¹ₖ` choice.** Given `∀n ∃X θ(n, X)`, apply dependent choice to
`η(n, S, Y) := θ(n, Y)`: the resulting `Z` has `θ(n, Z_n)` for all `n`. -/
theorem sigma1_ac : Sigma1AC 𝔐 k := by
  intro Θ hΘ hex
  have hη : 𝔐.UDefinable (𝚺¹ k) (k := 1) fun Z v ↦ Θ (column Z 1) (v 0) := by
    rm_definability
  obtain ⟨Z, hZ, h⟩ := Sigma1DC₀.sigma1_dc (fun n _ Y ↦ Θ Y n) hη
    fun n _ _ ↦ hex n
  exact ⟨Z, hZ, h⟩

/-- **`Σ¹ₖ-DC₀` proves `Σ¹ₖ-AC₀`.** -/
instance (priority := 100) toSigma1AC₀ : Sigma1AC₀ 𝔐 k where
  sigma1_ac := sigma1_ac

end Sigma1DC₀

end ReverseMath
