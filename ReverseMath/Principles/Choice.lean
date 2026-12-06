module

public import ReverseMath.Model.Analytical
public import ReverseMath.Model.Column
public import ReverseMath.Principles.ACA
public import ReverseMath.OmegaModel.Basic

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

Not covered: `ATR₀` proves `Σ¹₁-AC₀` ([Simpson2009], §V.8), which needs the normal form
theorem for `Σ¹₁` formulas and Kleene–Brouwer orderings of trees.

## Implementation notes

Both schemes quantify over formulas `θ` with a free set variable that are uniformly `Σ¹ₖ`
([`Model.UDefinable (𝚺¹ k)`](##ReverseMath.Model.UDefinable), in
[`Model.Uniform`](##ReverseMath.Model.Uniform)), with parameters. `Y_n` is the column
`{m | ⟪n, m⟫ ∈ Y}` ([`Model.column`](##ReverseMath.Model.column)) and `Yⁿ` the part of `Y` made of
the columns `Y_i` with `i < n` ([`Model.colsLT`](##ReverseMath.Model.colsLT)).

The tactic [`rm_definability`](##ReverseMath.Meta.Definability) proves the side conditions of
the schemes with the closure lemmas of [`Model.Analytical`](##ReverseMath.Model.Analytical) as
rules: it reads a `Σ¹ₖ` formula from the outside in, and applies the lemma for each `∧`, `∨`, `¬`,
`→` above a set quantifier, `analHier_comp_set` for a hypothesis `Θ` at a set built from the set
variable, and `Definable.exs_sets` (`all_sets`) at the set quantifier. The side condition
`𝔐.sets.Nonempty` of the lemmas is found from `RCA₀ 𝔐`. The proofs of `Sigma1AC₀.delta1CA` and
`Sigma1DC₀.sigma1_ac` need no hand-applied lemma. Number quantifiers `∃x` directly in front of
`∃Y` with an arithmetical matrix commute with it and are handled; over any other formula with set
quantifiers `Σ¹ₖ` is not closed under `∃x` in general (that is `Σ¹ₖ` choice itself).
`sigma1_exs_unique` covers a unique witness, which the tactic cannot check, so it is applied by
hand.

The relation `η` of `Σ¹ₖ-DC` has two set variables, while a uniformly definable family has one
(`Model.UDefinable`). `η` is therefore required to be uniformly `Σ¹ₖ` on the *join* of its two
arguments: the family `Z ↦ η(n, Z₀, Z₁)` of the columns `Z₀`, `Z₁` of one set `Z`.

The numbering follows [`Pi11CA₀`](##ReverseMath.Pi11CA₀) (`Π¹₁`): `Sigma1` is `Σ¹`, and `k` the
level.

## See also

* [`Model.Analytical`](##ReverseMath.Model.Analytical): closure of `Σ¹ₛ` and `Π¹ₛ` formulas.
* [`Model.Column`](##ReverseMath.Model.Column): the columns `Y_n` and the parts `Yⁿ`.
* [`Model.Uniform`](##ReverseMath.Model.Uniform): uniformly definable families of predicates.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic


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
    ext p; simp [colsLT, colsBelow]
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
