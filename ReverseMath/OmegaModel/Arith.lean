module

public import ReverseMath.Principles.ATR
public import ReverseMath.NonstandardModel.Peano
public import Foundation.FirstOrder.Arithmetic.Bootstrapping.PartialTruth.General

/-!
# `ARITH` is not a model of `ATR₀`

`ARITH` is the ω-model whose sets are the arithmetical subsets of `ℕ`. It is the minimal ω-model
of [`ACA₀`](##ReverseMath.ACA₀) ([Simpson2009], §VIII.1), and it does not satisfy arithmetical
transfinite recursion. Hence `ACA₀` does not prove [`ATR₀`](##ReverseMath.ATR₀).

## Main definitions

* `Model.ARITH`: the ω-model of the arithmetical sets, a model of `ACA₀`.
* `Model.satOp`: the arithmetical operator whose hierarchy along `≤` is satisfaction of prenex
  formulas of every level.

## Main results

* `Model.arithSets_subset_of_aca₀`: every ω-model of `ACA₀` contains every arithmetical set
  ([Simpson2009], §VIII.1).
* `Model.exists_not_arithSets_of_atr`: an ω-model of `ACA₀` that satisfies `ATR` has a
  non-arithmetical set.
* `Model.not_atr₀_arith`: `ARITH` is not a model of `ATR₀`.
* `not_aca₀_entails_atr₀`: `¬(ACA₀ ⊨ₛ ATR₀)`, that is, some model of `ACA₀` fails `ATR₀`
  ([`Entails`](##ReverseMath.Entails)).

## Implementation notes

The proof iterates satisfaction along `(ℕ, ≤)`. Foundation defines satisfaction of a prenex
formula with `s` alternating quantifiers over a bounded matrix, `PrenexSatisfied Γ s e p`: `e`
codes an assignment and `p` the matrix. Level `s + 1` is obtained from level `s` by one
quantifier, so the operator `satOp` below, which reads the previous levels from the part `Zʲ` of
the hierarchy, is arithmetical. In an ω-model the hierarchy `Y` along `≤` exists as a set, so by
induction its row `s` is exactly `PrenexSatisfied · s`. If `Y` were arithmetical, say `Σₘ₊₁`,
then `PrenexSatisfied 𝚺 (m + 2)` would be `Σₘ₊₁`, and the diagonal set
`{x | ¬PrenexSatisfied 𝚺 (m + 2) (x ∷ 0) x}`, which is then `Πₘ₊₁` and so `Σₘ₊₂`, would be
defined by a prenex formula `φ` with `m + 2` quantifiers. Evaluating `φ` at the code of its own
matrix gives a contradiction. This is the diagonal argument for the strictness of the arithmetical
hierarchy.

## See also

* [`Principles.ATR`](##ReverseMath.Principles.ATR): the principle `ATR` that `ARITH` fails.
* [`OmegaModel.Basic`](##ReverseMath.OmegaModel.Basic): ω-models.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
  FFL.FirstOrder.Arithmetic.Bootstrapping

namespace Model

/-! ## `ARITH` and minimality -/

/-- The ω-model of the arithmetical sets: all subsets of `ℕ` definable in first-order arithmetic
with parameters. -/
abbrev ARITH : Model.{0} := omega (arithSets ℕ)

/-- `ARITH` is a model of `ACA₀`. -/
instance : ACA₀ ARITH := inferInstanceAs (ACA₀ (ofFirstOrderArith ℕ))

/-- **Minimality of `ARITH`** ([Simpson2009], §VIII.1): every ω-model of `ACA₀` contains every
arithmetical set, since arithmetical comprehension defines it. -/
theorem arithSets_subset_of_aca₀ {𝓢 : Set (Set ℕ)} [ACA₀ (omega 𝓢)] : arithSets ℕ ⊆ 𝓢 := by
  rintro X ⟨s, hX⟩
  have h : (omega 𝓢).DefinablePred (.arithHier 𝚺 s) (· ∈ X) := Definable.of_firstOrder hX
  exact ACA₀.setOf_mem (𝔐 := omega 𝓢) (P := (· ∈ X)) (Definable.arith_of_arithHier h)

/-! ## Satisfaction as a hierarchy -/

section SatOp

variable {𝔐 : Model.{u}} [𝔐.N↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- The row `⟪s, b, e, p⟫`: `s` the level, `b` the polarity (`0` for `Σ`, otherwise `Π`), `e` an
assignment and `p` a matrix, coded as in Foundation. -/
noncomputable def satRow (s b e p : 𝔐.N) : 𝔐.N := ⟪s, ⟪b, ⟪e, p⟫⟫⟫

/-- The operator of the satisfaction hierarchy. A row `⟪s, b, e, p⟫` holds if `s = 0` and the
bounded matrix `p` is satisfied by `e`; or if `s = r + 1` and, for `b = 0`, some `x` has
`⟪r, 1, x ∷ e, p⟫` in the part `Z` of the hierarchy below, while for `b ≠ 0` all `x` do with
`⟪r, 0, x ∷ e, p⟫`. The quantifier thus passes to the level below. -/
def satOp (Z : Set 𝔐.N) (n : 𝔐.N) : Prop :=
  (π₁ n = 0 ∧ BoundedSatisfied (π₁ (π₂ (π₂ n))) (π₂ (π₂ (π₂ n)))) ∨
  ∃ r, π₁ n = r + 1 ∧
    ((π₁ (π₂ n) = 0 ∧ ∃ x, ⟪r, satRow r 1 (x ∷ π₁ (π₂ (π₂ n))) (π₂ (π₂ (π₂ n)))⟫ ∈ Z) ∨
     (π₁ (π₂ n) ≠ 0 ∧ ∀ x, ⟪r, satRow r 0 (x ∷ π₁ (π₂ (π₂ n))) (π₂ (π₂ (π₂ n)))⟫ ∈ Z))

/-- The satisfaction operator is uniformly arithmetical. -/
lemma satOp_udefinable : 𝔐.UDefinablePred .arith (satOp (𝔐 := 𝔐)) := by
  have hadj : DefinableFn (𝔐 := 𝔐) fun v : Fin 2 → 𝔐.N ↦ v 0 ∷ v 1 :=
    DefinableFn.of_firstOrder (adjoin_definable' _)
  have hbs : 𝔐.DefinableRel (𝚺⁰ 1) (BoundedSatisfied : 𝔐.N → 𝔐.N → Prop) :=
    Definable.of_firstOrder (Γ := 𝚺) (s := 1) inferInstance
  unfold satOp satRow
  rm_definability

end SatOp

/-- The set of pairs `⟪i, j⟫` with `i ≤ j`: the ordering `(ℕ, ≤)` as a countable ordering. -/
def leSet : Set ℕ := {q | π₁ q < π₂ q ∨ π₁ q = π₂ q}

/-- `⟪i, j⟫ ∈ leSet` iff `i ≤ j`. -/
@[simp] lemma pair_mem_leSet {i j : ℕ} : ⟪i, j⟫ ∈ leSet ↔ i ≤ j := by
  simp [leSet, le_iff_lt_or_eq]

variable {𝓢 : Set (Set ℕ)}

/-- In an ω-model, the strict order of `leSet` is `<` on `ℕ`. -/
lemma ordLT_leSet {i j : ℕ} : OrdLT (𝔐 := omega 𝓢) leSet i j ↔ i < j := by
  simp [OrdLT, lt_iff_le_and_ne]

/-- In an ω-model, `(ℕ, ≤)` is a well-ordering: there is no descending sequence at all. -/
lemma wo_leSet : WO (𝔐 := omega 𝓢) leSet where
  lo :=
    { left_mem_field := fun {i j} h ↦ by
        have : i ≤ j := by simpa using h
        change ⟪i, i⟫ ∈ leSet
        simp
      right_mem_field := fun {i j} h ↦ by
        have : i ≤ j := by simpa using h
        change ⟪j, j⟫ ∈ leSet
        simp
      antisymm := fun {i j} h h' ↦ le_antisymm (by simpa using h) (by simpa using h')
      trans := fun {i j k} h h' ↦ by
        simpa using (by simpa using h : i ≤ j).trans (by simpa using h')
      total := fun {i j} _ _ ↦ by simpa using le_total i j }
  wf := by
    rintro ⟨f, -, hf⟩
    let g : ℕ → ℕ := f
    have hg : ∀ n : ℕ, g (n + 1) < g n := fun n ↦ ordLT_leSet.1 (hf n)
    have h : ∀ n : ℕ, g n + n ≤ g 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => have := hg n; omega
    have := h (g 0 + 1)
    omega

/-- `(ℕ, ≤)` is a set of every ω-model of `RCA₀`. -/
lemma leSet_mem [RCA₀ (omega 𝓢)] : leSet ∈ 𝓢 :=
  RCA₀.setOf_mem (𝔐 := omega 𝓢) (P := fun q ↦ π₁ q < π₂ q ∨ π₁ q = π₂ q)

/-- The hierarchy of `satOp` along `≤` is satisfaction: its row `s` holds `⟪s, b, e, p⟫` iff the
prenex formula with matrix `p` and `s` quantifiers, starting with `Σ` if `b = 0` and with `Π`
otherwise, is satisfied by `e`. -/
lemma isHierarchy_sat {Y : Set ℕ} (h : IsHierarchy (𝔐 := omega 𝓢) satOp leSet Y) (s b e p : ℕ) :
    ⟪s, satRow (𝔐 := omega 𝓢) s b e p⟫ ∈ Y ↔
      if b = 0 then PrenexSatisfied 𝚺 s e p else PrenexSatisfied 𝚷 s e p := by
  have hfield (j : ℕ) : j ∈ field (𝔐 := omega 𝓢) leSet := by
    change ⟪j, j⟫ ∈ leSet
    simp
  induction s generalizing b e p with
  | zero =>
    rw [satRow, h]
    simp only [hfield, true_and, satOp, pi₁_pair, pi₂_pair]
    by_cases hb : b = 0 <;> simp [hb]
  | succ s ih =>
    rw [satRow, h]
    simp only [hfield, true_and, satOp, pi₁_pair, pi₂_pair]
    have hlt : s < s + 1 := Nat.lt_succ_self s
    simp only [Nat.add_one_ne_zero, false_and, false_or, Nat.add_right_cancel_iff,
      exists_eq_left']
    simp only [pair_mem_colsBelow (𝔐 := omega 𝓢), ordLT_leSet (𝓢 := 𝓢), hlt, true_and, ih]
    by_cases hb : b = 0 <;> simp [hb]

/-! ## The diagonal argument -/

open Bounding.HierarchySymbol in
/-- Satisfaction of `Σ`-prenex formulas with `m + 2` quantifiers is not `Σₘ₊₁`-definable in `ℕ`.
If it were, the diagonal set `{x | ¬PrenexSatisfied 𝚺 (m + 2) (x ∷ 0) x}` would be `Πₘ₊₁`, hence
defined by a prenex formula `φ` with `m + 2` quantifiers. Satisfaction of `φ` at the code of its
own matrix holds iff it fails. -/
lemma not_definable_prenexSatisfied (m : ℕ)
    (hS : Bounding.HierarchySymbol.Definable (V := ℕ)
      (⟨𝚺, m + 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ])
      fun v : Fin 2 → ℕ ↦ PrenexSatisfied 𝚺 (m + 2) (v 0) (v 1)) : False := by
  have hB : Bounding.HierarchySymbol.Definable (V := ℕ)
      (⟨𝚷, m + 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ])
      fun v : Fin 1 → ℕ ↦ ¬PrenexSatisfied 𝚺 (m + 2) (v 0 ∷ 0) (v 0) := by
    refine Definable.substitution (Γ := 𝚷) (m := m)
      (f := ![fun v : Fin 1 → ℕ ↦ v 0 ∷ 0, fun v ↦ v 0]) hS.notSigma ?_
    have hv : (⟨𝚺, m + 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]).DefinableFunction
        (fun v : Fin 1 → ℕ ↦ v 0) := DefinableFunction.var 0
    have hc : (⟨𝚺, m + 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]).DefinableFunction
        (fun _ : Fin 1 → ℕ ↦ (0 : ℕ)) := DefinableFunction.const 0
    refine Fin.forall_fin_two.2 ⟨?_, hv⟩
    exact DefinableFunction₂.comp (F := fun a b : ℕ ↦ a ∷ b) hv hc
  have hB' : Bounding.HierarchySymbol.Definable (V := ℕ)
      (⟨𝚺, m + 2⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ])
      fun v : Fin 1 → ℕ ↦ ¬PrenexSatisfied 𝚺 (m + 2) (v 0 ∷ 0) (v 0) :=
    Definable.of_lt hB (by simp)
  obtain ⟨φ, hφ⟩ := hB'.definable
  have hh : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (m + 2) φ.val := φ.sigma_prop
  have : ℕ↓[ℒₒᵣ] ⊧* 𝗕𝚺 (m + 2) := models_of_subtheory (inferInstance : ℕ↓[ℒₒᵣ] ⊧* 𝗣𝗔)
  -- a prenex formula equivalent to `φ`, with its parameters replaced by numerals
  obtain ⟨ψ, hψ⟩ := Bounding.Prenex.models_exists_prenex (Γ' := 𝚺) hh
  let ω : Rew ℒₒᵣ ℕ 1 Empty 1 := Rew.rewrite fun a ↦ (Semiterm.Operator.numeral ℒₒᵣ a).const
  let χ : ℬ[<, ℒₒᵣ].Prenex 𝚺 (m + 2) Empty 1 := ψ.rew ω
  have hχ (x : ℕ) : (¬PrenexSatisfied 𝚺 (m + 2) (x ∷ 0) x) ↔ ℕ ⊧/![x] χ.val := by
    have h1 := hφ.iff (v := ![x])
    have h2 := hψ ℕ ![x] id
    have h3 : ℕ ⊧/![x] χ.val ↔ FirstOrder.Semiformula.Eval ![x] id ψ.val := by
      have hv : χ.val = ω ▹ ψ.val := Bounding.Prenex.val_rew ψ ω
      have e1 : (FirstOrder.Semiterm.val ![x] (Empty.elim : Empty → ℕ) ∘ ω ∘
          FirstOrder.Semiterm.bvar) = ![x] := by
        funext i; simp [ω]
      have e2 : (FirstOrder.Semiterm.val ![x] (Empty.elim : Empty → ℕ) ∘ ω ∘
          FirstOrder.Semiterm.fvar) = id := by
        funext a; simp [ω]
      rw [hv, FirstOrder.Semiformula.eval_rew, e1, e2]
    exact h1.symm.trans (h2.trans h3.symm)
  have h := prenexSatisfied_quote_iff (V := ℕ) χ ![(⌜χ.matrix.val⌝ : ℕ)]
  have hm : matrixToVec ![(⌜χ.matrix.val⌝ : ℕ)] = (⌜χ.matrix.val⌝ : ℕ) ∷ 0 := by simp
  rw [hm, ← hχ] at h
  exact not_iff_self h.symm

/-- **A hierarchy along `≤` for `satOp` is not arithmetical.** Such a hierarchy has the rows of
satisfaction, which no `Σₘ₊₁` set can contain. -/
lemma not_definable_of_isHierarchy_sat {Y : Set ℕ} (m : ℕ)
    (h : IsHierarchy (𝔐 := omega 𝓢) satOp leSet Y)
    (hY : Bounding.HierarchySymbol.DefinablePred (V := ℕ)
      (⟨𝚺, m + 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ]) (· ∈ Y)) : False := by
  refine not_definable_prenexSatisfied m ?_
  have hc : Bounding.HierarchySymbol.Definable (V := ℕ)
      (⟨𝚺, m + 1⟩ : Bounding.HierarchySymbol ℬ[<, ℒₒᵣ])
      fun v : Fin 2 → ℕ ↦ ⟪m + 2, ⟪m + 2, ⟪0, ⟪v 0, v 1⟫⟫⟫⟫ ∈ Y := by
    refine Bounding.HierarchySymbol.DefinablePred.comp hY ?_
    definability
  refine hc.of_iff fun v ↦ ?_
  have := isHierarchy_sat h (m + 2) 0 (v 0) (v 1)
  simpa [satRow] using this.symm

/-! ## `ARITH` does not satisfy `ATR` -/

/-- An ω-model of `ACA₀` that satisfies `ATR` has a non-arithmetical set: the hierarchy of
`satOp` along `≤`. -/
theorem exists_not_arithSets_of_atr {𝓢 : Set (Set ℕ)} [ACA₀ (omega 𝓢)] (hatr : ATR (omega 𝓢)) :
    ∃ Y ∈ 𝓢, Y ∉ arithSets ℕ := by
  obtain ⟨Y, hY, h⟩ := hatr satOp satOp_udefinable leSet leSet_mem wo_leSet
  refine ⟨Y, hY, fun ⟨t, hYt⟩ ↦ ?_⟩
  exact not_definable_of_isHierarchy_sat t h
    (Bounding.HierarchySymbol.Definable.of_lt hYt (by simp))

/-- **`ARITH` is not a model of `ATR₀`**: its hierarchy along `(ℕ, ≤)` would be arithmetical. -/
theorem not_atr_arith : ¬ATR ARITH := fun h ↦
  let ⟨_, hY, hYn⟩ := exists_not_arithSets_of_atr (𝓢 := arithSets ℕ) h
  hYn hY

/-- `ARITH` is not a model of `ATR₀`. -/
theorem not_atr₀_arith : ¬ATR₀ ARITH := fun h ↦ not_atr_arith h.atr

end Model

/-- **`ACA₀` does not prove `ATR₀`.** -/
theorem not_aca₀_entails_atr₀ : ¬(ACA₀ ⊨ₛ ATR₀) :=
  not_entails_of_model Model.ARITH inferInstance Model.not_atr₀_arith

end ReverseMath
