module

public import ReverseMath.NonstandardModel.DefinableElements
public import ReverseMath.Theories.Induction
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General

/-!
# `Σ₂` bounding fails in the `Σ₂`-definable elements

`Σ⁰₂` bounding, `BΣ⁰₂` ([`BSigma0`](##ReverseMath.BSigma0) `2`), says: if `R` is a `Σ⁰₂` relation
and every `x < a` has some `m` with `R(x, m)`, then one bound `b` works for all of them, so every
`x < a` has such an `m < b`. This file builds a model of [`RCA₀`](##ReverseMath.RCA₀) in which
`BΣ⁰₂` fails; hence `RCA₀` does not prove `BΣ⁰₂`
([`Zoo.not_rca₀_entails_bSigma0_two`](##ReverseMath.Zoo.not_rca₀_entails_bSigma0_two)). This is
the case `n = 1` of Parsons' theorem that `IΣ⁰ₙ` does not prove `BΣ⁰ₙ₊₁`, with the proof of
[ParisKirby1978] ([DzhafarovMummert2022], Theorem 6.3.4).

**Why the countermodel is nonstandard.** In an ω-model the numbers are `ℕ`, and there bounding
holds for every relation: take the least `m` for each of the finitely many `x < a`, and let `b`
exceed them all. So `RCA₀` and `RCA₀ + BΣ⁰₂` have the same ω-models.

**The countermodel.** Let `M` be a model of `𝗣𝗔` in which `Con(𝗣𝗔)` fails; it exists by Gödel's
second incompleteness theorem. Let `K` be the elements of `M` that are definable without
parameters by a `Σ₂` formula. By
[`NonstandardModel.DefinableElements`](##ReverseMath.NonstandardModel.DefinableElements), `K`
satisfies `Σ₁` induction `𝗜𝚺₁`, so `K` with its `Δ₁`-definable sets
([`Model.ofFirstOrder`](##ReverseMath.Model.ofFirstOrder)) is a model of `RCA₀`. The same file
shows *absoluteness*: a formula that is both `Σ₂` and `Π₂`, with parameters in `K`, is true in `K`
exactly when it is true in `M`. `BΣ⁰₂` fails in four steps.

1. *`K` has a nonstandard element `c`.* `Con(𝗣𝗔)` is a `Π₁` sentence and fails in `M`, so by
   absoluteness it fails in `K`. A model of `𝗣𝗔⁻` in which a sentence true in `ℕ` fails has a
   nonstandard element.
2. *Each element of `K` has a standard code.* An element `x` of `K` is defined by a formula
   `∃ z, π(y, z)` with `π` a `Π₁` formula. The Gödel number `n` of `π` is a standard number, so
   `n < c`. Every pair `(y, z)` with `π(y, z)` has `y = x`. The least one (pairs are ordered by
   `y + z`, then by `y`), written `IsLeastSat n x z`, has its second component `z` in `K` too.
   Any code `w`, standard or not, describes at most one element of `M`: the first component of its
   least pair.
3. *The bound would carry over to `M`.* The relation `R(x, m)`, "`IsLeastSat w x z` for some
   `w < c` and some `z < m`", is `Σ₂`, and by step 2 every `x` in `K` has some `m` in `K` with
   `R(x, m)`, namely `m = z + 1`. If `BΣ⁰₂` held in `K`, some `b` in `K` would bound `R` on
   `[0, 2ᶜ)`: every `x < 2ᶜ` would be the first component of a least pair `IsLeastSat w x z` with
   `w < c` and `z < b`. This statement has only bounded quantifiers in front of `IsLeastSat`,
   which is both `Σ₂` and `Π₂`, and its parameters `2ᶜ`, `c` and `b` lie in `K`. So by
   absoluteness it would be true in `M`.
4. *In `M` it is false, by a diagonal argument.* Read the numbers below `2ᶜ` as the subsets of
   `[0, c)`, by their binary digits. The set `d` of all `i < c` that do not belong to the element
   described by `i` is one of them, by `Π₂` comprehension for finite sets in `M`. If a code
   `w < c` described `d`, then `w ∈ d` would hold exactly when `w ∉ d`.

In short: in `K` the codes below `c` describe every element, in `M` they do not describe every
number below `2ᶜ`, and `BΣ⁰₂` in `K` would carry the first fact over to `M`.

## Main definitions

* `piSatDef`: Foundation's satisfaction relation `PrenexSatisfied 𝚷 1` for codes of `Π₁`
  formulas, as a `Π₁` formula.
* `IsLeastSat p x z`: `(x, z)` is the least pair that satisfies the `Π₁` formula with code `p`.
  `leastSatDef` defines it and is both `Σ₂` and `Π₂`.

## Main results

* `SigmaDefinable.exists_code`: each `Σ₂`-definable element has a standard code.
* `SigmaDefinable.exists_isLeastSat`, `eq_of_isLeastSat`: each `Σ₂`-definable element is the
  first component of a least pair for a standard code, and a code has at most one such element.
* `SigmaDefinable.exists_nonstandard`: if `Con(𝗣𝗔)` fails in `M`, some `Σ₂`-definable element is
  nonstandard.
* `not_forall_exists_isLeastSat`: the diagonal argument.
* `SigmaDefinable.not_bSigma0_two`: `BΣ⁰₂` fails among the `Σ₂`-definable elements, with their
  `Δ₁`-definable sets, if one of them is nonstandard.
* `Model.exists_rca₀_not_bSigma0_two`: some model of `RCA₀` fails `BΣ⁰₂`.

## Implementation notes

* Pairs are ordered first by `x + z`, then by `x`. Below a pair there are then only pairs with
  both components at most `x + z`, so `leastSatDef` needs only bounded quantifiers besides those
  of `piSatDef`.
* [DzhafarovMummert2022] finish differently: bounding would give a definable injection from
  `b + 1` into `b`, against the pigeonhole principle in `M`. The diagonal argument used here
  needs only `Π₂` comprehension for finite sets, which Foundation provides
  (`finset_comprehension`).
* `BSigma0 2` is bounding for the library's `Σ⁰₂` formulas, in which bounded quantifiers may
  stand anywhere; `R` uses this freedom. Over `RCA₀` this form of `BΣ⁰₂` is equivalent to the
  usual one, with `Σ⁰₂` formulas in prenex form ([HajekPudlak1993], Chapter I); the library does
  not formalize this equivalence.

## See also

* [`NonstandardModel.DefinableElements`](##ReverseMath.NonstandardModel.DefinableElements): the
  `Σₛ₊₁`-definable elements, absoluteness and `𝗜𝚺ₛ`.
* [`NonstandardModel.Incompleteness`](##ReverseMath.NonstandardModel.Incompleteness): models of
  `𝗣𝗔` in which `Con(𝗣𝗔)` fails.
* [`NonstandardModel.ExponentialCut`](##ReverseMath.NonstandardModel.ExponentialCut): the other
  separation in the hierarchy of induction and bounding, `RCA₀* + BΣ⁰₁ ⊬ IΣ⁰₁`.
* [`Theories.Induction`](##ReverseMath.Theories.Induction): the induction and bounding schemes.

## References

* [DzhafarovMummert2022], §6.3
* [HajekPudlak1993], Chapter I
* [ParisKirby1978]
* [DzhafarovMummert2022], §6.3
* [HajekPudlak1993], Chapter I
-/

@[expose] public section

namespace ReverseMath

open scoped FFL.FirstOrder.Bounding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping

variable {M : Type*} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]

private lemma models_iSigma₁_of_peano : M↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ :=
  models_of_subtheory (U := 𝗣𝗔) inferInstance

attribute [local instance] models_iSigma₁_of_peano

/-! ## Codes of definitions -/

/-- Foundation's satisfaction relation for `Π₁` formulas, `PrenexSatisfied 𝚷 1 (z ∷ x ∷ 0) p`
(the `Π₁` formula with code `p` holds under the assignment `z ∷ x ∷ 0`), as a `Π₁` formula of
`p, x, z`. -/
noncomputable def piSatDef : ArithmeticSemisentence 3 :=
  “p x z. ∀ e₀ e₁, !adjoinDef e₀ x 0 → !adjoinDef e₁ z e₀ → !(prenexSatisfied 𝚷 1).val e₁ p”

/-- `piSatDef` is a `Π₁` formula. -/
lemma hierarchy_piSatDef : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 piSatDef := by
  have : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 (prenexSatisfied 𝚷 1).val := (prenexSatisfied 𝚷 1).polarity_prop
  simpa [piSatDef] using this

/-- `piSatDef p x z` says that the `Π₁` formula with code `p` holds of `(x, z)`. -/
lemma evalb_piSatDef (p x z : M) :
    M ⊧/![p, x, z] piSatDef ↔ PrenexSatisfied 𝚷 1 (z ∷ x ∷ 0) p := by
  have := (PrenexSatisfied.pi_defined (V := M) 1).df
  simpa [piSatDef] using this ![z ∷ x ∷ 0, p]

/-- **Codes of definitions.** Every `Σ₂`-definable element `x` of `M` has a code: a standard
number `n` such that `x` is the only `y` with `∃ z, PrenexSatisfied 𝚷 1 (z ∷ y ∷ 0) n`. Namely,
a `Σ₂` definition of `x` has a prenex form `∃ z, π(y, z)` with `π` a `Π₁` formula, `n` is the
code of `π`, and Foundation's satisfaction relation agrees with truth on the codes of standard
formulas (`prenexSatisfied_quote_iff`). -/
lemma SigmaDefinable.exists_code (x : SigmaDefinable 2 M) :
    ∃ n : ℕ, ∀ y : M, (∃ z, PrenexSatisfied 𝚷 1 (z ∷ y ∷ 0) (n : M)) ↔ y = x := by
  obtain ⟨φ, hφ, hdef⟩ := x.isSigmaDefinable
  have : M↓[ℒₒᵣ] ⊧* 𝗕𝚺 2 := models_of_subtheory (U := 𝗣𝗔) inferInstance
  obtain ⟨φ', hφ'⟩ := Bounding.Prenex.models_exists_prenex (Γ' := 𝚺) hφ
  refine ⟨Encodable.encode φ'.matrix.val, fun y ↦ ?_⟩
  have h := prenexSatisfied_quote_iff (V := M) φ' ![y]
  rw [Sentence.quote_eq_encode] at h
  rw [← hdef y, Semiformula.Evalb, hφ' M ![y] Empty.elim, ← h]
  simp

/-! ## Least solutions -/

/-- `(x, z)` is the least solution of `PrenexSatisfied 𝚷 1 (z ∷ x ∷ 0) p`, where pairs are
ordered first by `x + z`, then by `x`. Only boundedly many pairs lie below a given one, so
`leastSatDef` can define this relation with bounded quantifiers. -/
def IsLeastSat (p x z : M) : Prop :=
  PrenexSatisfied 𝚷 1 (z ∷ x ∷ 0) p ∧
    ∀ a b, (a + b < x + z ∨ (a + b = x + z ∧ a < x)) → ¬PrenexSatisfied 𝚷 1 (b ∷ a ∷ 0) p

/-- The formula that defines `IsLeastSat` (`evalb_leastSatDef`). It is both `Σ₂` and `Π₂`
(`hierarchy_leastSatDef`). -/
noncomputable def leastSatDef : ArithmeticSemisentence 3 :=
  “p x z. !piSatDef p x z ∧ ∀ a < x + z + 1, ∀ b < x + z + 1,
    (a + b < x + z ∨ (a + b = x + z ∧ a < x)) → ¬!piSatDef p a b”

/-- `leastSatDef` is both a `Σ₂` and a `Π₂` formula. -/
lemma hierarchy_leastSatDef (Γ : Polarity) : ℬ[<, ℒₒᵣ].Hierarchy Γ 2 leastSatDef := by
  have h₁ : ℬ[<, ℒₒᵣ].Hierarchy Γ 2 piSatDef := hierarchy_piSatDef.strict_mono Γ (by decide)
  have h₂ : ℬ[<, ℒₒᵣ].Hierarchy Γ.alt 2 piSatDef :=
    hierarchy_piSatDef.strict_mono Γ.alt (by decide)
  simp [leastSatDef, h₁, h₂]

/-- `leastSatDef` defines `IsLeastSat`. -/
lemma evalb_leastSatDef (p x z : M) : M ⊧/![p, x, z] leastSatDef ↔ IsLeastSat p x z := by
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  simp only [leastSatDef]
  have key (Q : M → M → Prop) :
      (∀ a < x + z + 1, ∀ b < x + z + 1, (a + b < x + z ∨ (a + b = x + z ∧ a < x)) → Q a b) ↔
        ∀ a b, (a + b < x + z ∨ (a + b = x + z ∧ a < x)) → Q a b := by
    constructor
    · intro h a b hab
      have hle : a + b ≤ x + z := by rcases hab with hab | ⟨hab, -⟩ <;> simp [hab, le_of_lt]
      exact h a (lt_succ_iff_le.mpr (le_trans le_self_add hle))
        b (lt_succ_iff_le.mpr (le_trans le_add_self hle)) hab
    · intro h a _ b _ hab
      exact h a b hab
  simp [evalb_piSatDef, IsLeastSat, key]

/-- Two least solutions for the same `p` have the same first component: a code describes at most
one element. -/
lemma eq_of_isLeastSat {p x z x' z' : M} (h : IsLeastSat p x z) (h' : IsLeastSat p x' z') :
    x = x' := by
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  rcases lt_trichotomy (x + z) (x' + z') with hs | hs | hs
  · exact absurd h.1 (h'.2 x z (Or.inl hs))
  · rcases lt_trichotomy x x' with hx | hx | hx
    · exact absurd h.1 (h'.2 x z (Or.inr ⟨hs, hx⟩))
    · exact hx
    · exact absurd h'.1 (h.2 x' z' (Or.inr ⟨hs.symm, hx⟩))
  · exact absurd h'.1 (h.2 x' z' (Or.inl hs))

/-- `piSatDef` with the variable `z` first, for the least number principle in `z`. -/
private noncomputable def piSatDef' : ArithmeticSemisentence 3 := piSatDef ⇜ ![#1, #2, #0]

private lemma evalb_piSatDef' (p x z : M) :
    M ⊧/![z, p, x] piSatDef' ↔ PrenexSatisfied 𝚷 1 (z ∷ x ∷ 0) p := by
  rw [← evalb_piSatDef, piSatDef', Semiformula.Evalb, Semiformula.eval_substs]
  suffices h : (Semiterm.val ![z, p, x] Empty.elim ∘ ![#1, #2, #0] : Fin 3 → M) = ![p, x, z] by
    rw [h]
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases with
    | zero => rfl
    | succ i => cases i using Fin.cases with
      | zero => rfl
      | succ i => exact i.elim0

/-- Every `Σ₂`-definable element `x` is the first component of the least solution `(x, z)` for
the code `n` of a definition of `x`; the second component `z` is `Σ₂`-definable too. -/
lemma SigmaDefinable.exists_isLeastSat (x : SigmaDefinable 2 M) :
    ∃ n : ℕ, ∃ z : SigmaDefinable 2 M, IsLeastSat (n : M) x z := by
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  obtain ⟨n, hn⟩ := exists_code x
  obtain ⟨z₀, hz₀⟩ := (hn x).2 rfl
  have hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 piSatDef' := hierarchy_piSatDef.rew _
  obtain ⟨z, hz, hmin⟩ := exists_least_of_evalb (hψ.accum 𝚺) ![(n : M), x] (x := z₀)
    ((evalb_piSatDef' _ _ _).2 hz₀)
  have hdef : IsSigmaDefinable 2 z :=
    isSigmaDefinable_of_least (s := 1) (hψ.accum 𝚺) (hψ.mono (by decide))
      (Fin.forall_fin_two.2 ⟨isSigmaDefinable_natCast n, x.isSigmaDefinable⟩) hz hmin
  refine ⟨n, ⟨z, hdef⟩, (evalb_piSatDef' _ _ _).1 hz, fun a b hab hsat ↦ ?_⟩
  obtain rfl : a = x := (hn a).1 ⟨b, hsat⟩
  rcases hab with hab | ⟨-, hab⟩
  · exact hmin b (lt_of_add_lt_add_left hab) ((evalb_piSatDef' _ _ _).2 hsat)
  · exact _root_.lt_irrefl _ hab

/-! ## A nonstandard definable element -/

/-- If `Con(𝗣𝗔)` fails in `M`, some `Σ₂`-definable element of `M` is nonstandard.

Proof: `Con(𝗣𝗔)` is a `Π₁` sentence, so by absoluteness (`SigmaDefinable.evalb_iff`) it fails
among the definable elements too. A model of `𝗣𝗔⁻` in which a sentence true in `ℕ` fails has a
nonstandard element (`exists_nonstandard_of_not_models`). -/
lemma SigmaDefinable.exists_nonstandard (h : ¬M↓[ℒₒᵣ] ⊧ conPeano) :
    ∃ c : SigmaDefinable 2 M, ∀ n : ℕ, (n : M) < c := by
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  have hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 (𝗣𝗔 : ArithmeticTheory).consistent.val :=
    (𝗣𝗔 : ArithmeticTheory).consistent.pi_prop
  have hK : ¬(SigmaDefinable 2 M)↓[ℒₒᵣ] ⊧ conPeano := by
    rw [models_iff] at h ⊢
    intro hK
    have e : (fun i ↦ ((![] : Fin 0 → SigmaDefinable 2 M) i : M)) = ![] :=
      funext fun i ↦ i.elim0
    have := (SigmaDefinable.evalb_iff (s := 1) _ (hπ.accum 𝚺) (hπ.mono (by decide)) ![]).1 hK
    rw [e] at this
    exact h this
  obtain ⟨c, hc⟩ := exists_nonstandard_of_not_models (consistent_nat 𝗣𝗔) hK
  refine ⟨c, fun n ↦ lt_of_not_ge fun hle ↦ ?_⟩
  obtain ⟨m, hm⟩ := eq_nat_of_le_nat hle
  refine hc m (val_injective ?_)
  rw [val_numeral, numeral_eq_natCast_app]
  exact hm

/-! ## The diagonal argument -/

/-- The formula `∀ x z, IsLeastSat i x z → i ∉ x`, the diagonal set of the argument. -/
private noncomputable def diagDef : ArithmeticSemisentence 1 :=
  “i. ∀ x z, !leastSatDef i x z → i ∉ x”

/-- **The diagonal argument.** The codes below `c` do not describe every number below `2ᶜ`: some
`x < 2ᶜ` is the first component of no least solution `IsLeastSat w x z` with `w < c`.

Proof: numbers below `2ᶜ` are the subsets of `[0, c)`, read by their binary digits. The set
`d = {i < c | ∀ x z, IsLeastSat i x z → i ∉ x}` exists by `Π₂` comprehension for finite sets
(`finset_comprehension`), and `d < 2ᶜ`. If `IsLeastSat w d z` with `w < c`, then
`w ∈ d ↔ w ∉ d`, because `d` is the only first component of a least solution for `w`
(`eq_of_isLeastSat`). -/
lemma not_forall_exists_isLeastSat (c : M) :
    ¬∀ x < Exp.exp c, ∃ w < c, ∃ z, IsLeastSat w x z := by
  intro h
  have : Fact (1 ≤ 2) := ⟨by decide⟩
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺 2 := models_of_subtheory (U := 𝗣𝗔) inferInstance
  have hP : 𝚷ᴬ_[2]-Predicate (fun i : M ↦ ∀ x z, IsLeastSat i x z → i ∉ x) := by
    refine .mkPolarity (Γ := 𝚷) (Rew.emb ▹ diagDef : ArithmeticSemiformula M 1) ?_ fun v ↦ ?_
    · have h₁ := hierarchy_leastSatDef 𝚺
      simp [diagDef, h₁]
    · simp [diagDef, evalb_leastSatDef]
  obtain ⟨d, hd, hdc⟩ := finset_comprehension hP c
  obtain ⟨w, hw, z, hwz⟩ := h d hd
  have hiff : w ∈ d ↔ w ∉ d := by
    constructor
    · exact fun hwd ↦ (hdc w hw).1 hwd d z hwz
    · intro hwd
      refine (hdc w hw).2 fun x z' hxz' ↦ ?_
      rw [← eq_of_isLeastSat hwz hxz']
      exact hwd
  exact iff_not_self hiff

/-! ## Bounding fails among the definable elements -/

/-- `2ᶜ` is definable if `c` is. -/
lemma IsSigmaDefinable.exp {s : ℕ} {c : M} (hc : IsSigmaDefinable (s + 1) c) :
    IsSigmaDefinable (s + 1) (Exp.exp c) := by
  refine isSigmaDefinable_of_unique (k := 1) expDef.val
    ((expDef.sigma_prop).mono (by omega)) ![c] (fun i ↦ ?_) _ fun y ↦ ?_
  · cases i using Fin.cases with
    | zero => exact hc
    | succ i => exact i.elim0
  · have := exp_defined_deltaZero.df (V := M) ![y, c]
    simp [this]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private lemma val_vecCons_three (p x z : SigmaDefinable 2 M) :
    (fun i ↦ ((![p, x, z] : Fin 3 → SigmaDefinable 2 M) i : M)) = ![(p : M), x, z] := by
  funext i
  match i with
  | 0 => rfl
  | 1 => rfl
  | 2 => rfl

/-- `leastSatDef` means the same among the definable elements and in `M`. -/
lemma SigmaDefinable.evalb_leastSatDef (p x z : SigmaDefinable 2 M) :
    (SigmaDefinable 2 M) ⊧/![p, x, z] leastSatDef ↔ IsLeastSat (p : M) x z := by
  rw [evalb_iff (s := 1) _ (hierarchy_leastSatDef 𝚺) (hierarchy_leastSatDef 𝚷),
    ← _root_.ReverseMath.evalb_leastSatDef, val_vecCons_three]

/-- The relation `R` of the countermodel: some least solution `IsLeastSat w x z` has `w < c`
and `z < m`. -/
private noncomputable def rhoDef : ArithmeticSemisentence 3 :=
  “x m c. ∃ w < c, ∃ z < m, !leastSatDef w x z”

/-- The bound for `R` on `[0, a)`: each `x < a` has a least solution `IsLeastSat w x z` with
`w < c` and `z < b`. -/
private noncomputable def boundDef : ArithmeticSemisentence 3 :=
  “a c b. ∀ x < a, ∃ w < c, ∃ z < b, !leastSatDef w x z”

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private lemma evalb_boundDef {V : Type*} [ORingStructure V] (a c b : V) :
    V ⊧/![a, c, b] boundDef ↔ ∀ x < a, ∃ w < c, ∃ z < b, V ⊧/![w, x, z] leastSatDef := by
  simp [boundDef, Semiformula.Evalb, Semiformula.eval_substs]

/-- **`BΣ⁰₂` fails among the `Σ₂`-definable elements.** If a model `M` of `𝗣𝗔` has a
nonstandard `Σ₂`-definable element `c`, then `BΣ⁰₂` fails in the `Σ₂`-definable elements with
their `Δ₁`-definable sets.

Proof: every definable `x` is the first component of a least solution `IsLeastSat w x z` with
`w` a standard code, so `w < c`, and `z` definable (`SigmaDefinable.exists_isLeastSat`). So the
`Σ₂` relation `R x m`, "`IsLeastSat w x z` for some `w < c` and some `z < m`", is total among the
definable elements. A bound `b` for `R` on `[0, 2ᶜ)` would make the statement "each `x < 2ᶜ` has
a least solution `IsLeastSat w x z` with `w < c` and `z < b`" true among the definable elements.
It is both `Σ₂` and `Π₂`, so it would be true in `M` (`SigmaDefinable.evalb_iff`), against the
diagonal argument (`not_forall_exists_isLeastSat`). -/
theorem SigmaDefinable.not_bSigma0_two {c : SigmaDefinable 2 M} (hc : ∀ n : ℕ, (n : M) < c) :
    ¬BSigma0 2 (Model.ofFirstOrder (SigmaDefinable 2 M)) := by
  intro hB
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  let a : SigmaDefinable 2 M := ⟨Exp.exp (c : M), c.isSigmaDefinable.exp⟩
  let R : SigmaDefinable 2 M → SigmaDefinable 2 M → Prop :=
    fun x m ↦ ∃ w < c, ∃ z < m, IsLeastSat (w : M) x z
  have hR : (Model.ofFirstOrder (SigmaDefinable 2 M)).DefinableRel (𝚺⁰ 2) R := by
    refine ⟨(Rew.bind ![#0, #1, &c] Empty.elim ▹ rhoDef).toSecondOrder
      (deltaSets (SigmaDefinable 2 M)) 0, Model.isArithHier_toSecondOrder ?_, fun v ↦ ?_⟩
    · have h₁ := hierarchy_leastSatDef 𝚺
      simp [rhoDef, h₁]
    · rw [Model.realize_toSecondOrder]
      simp only [rhoDef]
      simp only [Fin.isValue, Nat.succ_eq_add_one, Nat.reduceAdd, Semiformula.eval_rew,
        Function.comp_def, Rew.bind_bvar, Rew.bind_fvar, Semiformula.eval_bexsLT, Semiterm.val_bvar,
        Matrix.cons_app_two, Matrix.cons_val_one, Fin.Fin1.eq_one, Matrix.cons_val_fin_one,
        Semiterm.val_fvar, id_eq, Matrix.cons_val_zero, Rew.subst_bvar, Rew.subst_fvar, R]
      refine exists_congr fun w ↦ and_congr_right fun _ ↦ exists_congr fun z ↦
        and_congr_right fun _ ↦ ?_
      rw [← SigmaDefinable.evalb_leastSatDef, Semiformula.Evalb]
      apply iff_of_eq
      congr 2
      · funext i
        match i with
        | 0 => rfl
        | 1 => rfl
        | 2 => rfl
      · funext i
        exact i.elim
  have htot : ∀ x < a, ∃ m, R x m := by
    intro x _
    obtain ⟨n, z, hz⟩ := SigmaDefinable.exists_isLeastSat x
    refine ⟨z + 1, ⟨(n : M), isSigmaDefinable_natCast n⟩, hc n, z, ?_, hz⟩
    change (z : M) < z + 1
    exact lt_add_one _
  obtain ⟨b, hb⟩ := hB R hR a htot
  have hK : (SigmaDefinable 2 M) ⊧/![a, c, b] boundDef := by
    refine (evalb_boundDef _ _ _).2 fun x hx ↦ ?_
    obtain ⟨y, hy, w, hw, z, hz, h⟩ := hb x hx
    exact ⟨w, hw, z, lt_trans hz hy, (SigmaDefinable.evalb_leastSatDef w x z).2 h⟩
  have hM := (SigmaDefinable.evalb_iff (s := 1) _ ?_ ?_ _).1 hK
  · rw [val_vecCons_three] at hM
    refine not_forall_exists_isLeastSat (c : M) fun x hx ↦ ?_
    obtain ⟨w, hw, z, -, h⟩ := (evalb_boundDef _ _ _).1 hM x hx
    exact ⟨w, hw, z, (_root_.ReverseMath.evalb_leastSatDef _ _ _).1 h⟩
  · have h₁ := hierarchy_leastSatDef 𝚺
    simp [boundDef, h₁]
  · have h₁ := hierarchy_leastSatDef 𝚷
    simp [boundDef, h₁]

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- **A model of `RCA₀` without `BΣ⁰₂`** ([ParisKirby1978]; [DzhafarovMummert2022],
Theorem 6.3.4): the `Σ₂`-definable elements of a model of `𝗣𝗔` in which `Con(𝗣𝗔)` fails, with
their `Δ₁`-definable sets. -/
theorem Model.exists_rca₀_not_bSigma0_two : ∃ 𝔐 : Model.{0}, RCA₀ 𝔐 ∧ ¬BSigma0 2 𝔐 := by
  obtain ⟨M, _, hM, hcon⟩ := exists_model_not_con 𝗣𝗔
  obtain ⟨c, hc⟩ := SigmaDefinable.exists_nonstandard hcon
  exact ⟨Model.ofFirstOrder (SigmaDefinable 2 M), inferInstance,
    SigmaDefinable.not_bSigma0_two hc⟩

end ReverseMath
