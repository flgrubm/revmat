module

public import ReverseMath.Model.DefinableFn
public import ReverseMath.Meta.Definability

/-!
# Uniform definability

Arithmetical transfinite recursion ([Simpson2009], §V.2) iterates a formula `θ(n, X)` with a free
*set* variable `X`, which is instantiated with different sets. A formula with parameters is
modelled in this library by the predicate it defines (`Model.Definable`); a formula with a free
set variable is modelled by a *family* of predicates `Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop`,
defined uniformly: `𝔐.UDefinable c Θ` says that one formula `φ` of class `c`, with parameters
from `𝔐`, one bound set variable and `k` number variables, defines `Θ X` for every set `X`.

```
example (A : Set 𝔐.N) (hA : A ∈ 𝔐.sets) :
    𝔐.UDefinablePred .arith fun X n ↦ n ∈ A ∨ ∃ m, ⟪n, m⟫ ∈ X := by
  rm_definability
```

`rm_definability` proves such goals with the closure lemmas of this file (and, for the analytical
classes `𝚺¹ s`, `𝚷¹ s`, those of [`Principles.Choice`](##ReverseMath.Principles.Choice)). A
subformula that does not mention the set variable is shown definable with the lemmas of
`Model.Definable` and lifted (`UDefinable.of_definable`); the new atom is membership `t ∈ X` in
the set variable (`UDefinable.memVar`, `memVar_fn`).

The agreement `Θ X v ↔ φ(X, v)` is required for *every* set `X`, not only for the sets of the
model. For a formula `φ` this is no restriction (its family `fun X v ↦ φ(X, v)` qualifies), and
it lets a uniformly definable family be evaluated at sets defined from other sets, such as the
columns `Yʲ` of a hierarchy, without proving that they are sets of the model:
`Definable.comp_family` and `UDefinable.comp_family` substitute an arithmetical family of sets
for the set variable.

## Main definitions and results

* `Model.UFormula`, `Model.URealize`: formulas with one bound set variable and their truth.
* `Model.UDefinable`, `Model.UDefinablePred`: uniform definability of families.
* Closure lemmas mirroring those of `Model.Definable`, the atoms `UDefinable.memVar`,
  `UDefinable.memVar_fn`, and the substitution of definable functions (`UDefinable.compFn`).
* `UDefinable.comp_family`, `Definable.comp_family`: substituting an arithmetical family of sets
  for the set variable.
* `Definable.all_sets`, `Definable.exs_sets`: a set quantifier over an arithmetical family is
  `Π¹ₛ` (`Σ¹ₛ`).

## See also

* [`Model.Definable`](##ReverseMath.Model.Definable): definability with parameters only.
* [`Model.DefinableFn`](##ReverseMath.Model.DefinableFn): definable functions.
* [`Meta.Definability`](##ReverseMath.Meta.Definability): the tactic `rm_definability`.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ### Renaming bound set variables -/

section BMap

variable {Ξ ξ : Type*}

/-- Evaluating `bmap g φ` is evaluating `φ` with its bound set variables read through `g`. -/
lemma eval_bmap {L : Language} {M : Type*} [FirstOrder.Tarski.Structure L M]
    {𝓢 : Set (Set M)} {F : Ξ → Set M} {f : ξ → M} {N K n : ℕ} (g : Fin N → Fin K)
    (φ : SecondOrder.Semiformula L Ξ ξ N n) (E : Fin K → Set M) (e : Fin n → M) :
    (SecondOrder.Semiformula.bmap g φ).Eval 𝓢 F f E e ↔ φ.Eval 𝓢 F f (E ∘ g) e := by
  have hq {N K : ℕ} (g : Fin N → Fin K) (E : Fin K → Set M) (X : Set M) :
      (X :> E) ∘ Fin.retrusion g = X :> (E ∘ g) := by
    funext i; cases i using Fin.cases <;> simp
  induction φ using SecondOrder.Semiformula.rec' generalizing K <;> simp [*]

variable {N K n : ℕ} {g : Fin N → Fin K}

/-- Renaming bound set variables preserves bounded formulas. -/
lemma IsBounded.bmap {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (h : IsBounded φ) :
    IsBounded (SecondOrder.Semiformula.bmap g φ) := by
  induction h with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel R v => exact .rel R v
  | nrel R v => exact .nrel R v
  | bvar X t => exact .bvar _ t
  | nbvar X t => exact .nbvar _ t
  | fvar X t => exact .fvar X t
  | nfvar X t => exact .nfvar X t
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | ball ht _ ih => exact .ball ht ih
  | bexs ht _ ih => exact .bexs ht ih

/-- Renaming bound set variables preserves the levels of the arithmetical hierarchy. -/
lemma IsArithHier.bmap {Γ : Polarity} {s : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : IsArithHier Γ s φ) : IsArithHier Γ s (SecondOrder.Semiformula.bmap g φ) := by
  induction h with
  | bounded Γ s h => exact .bounded Γ s h.bmap
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | ball ht _ ih => exact .ball ht ih
  | bexs ht _ ih => exact .bexs ht ih
  | exs _ ih => exact .exs ih
  | all _ ih => exact .all ih
  | sigma _ ih => exact .sigma ih
  | pi _ ih => exact .pi ih
  | dummy_sigma _ ih => exact .dummy_sigma ih
  | dummy_pi _ ih => exact .dummy_pi ih

/-- Renaming bound set variables preserves arithmetical formulas. -/
lemma IsArith.bmap {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n} (h : IsArith φ) :
    IsArith (SecondOrder.Semiformula.bmap g φ) := by
  induction h with
  | rel R v => exact .rel R v
  | nrel R v => exact .nrel R v
  | bvar => exact .bvar
  | nbvar => exact .nbvar
  | fvar => exact .fvar
  | nfvar => exact .nfvar
  | verum => exact .verum
  | falsum => exact .falsum
  | and _ _ _ _ ih₁ ih₂ => exact .and _ _ ih₁ ih₂
  | or _ _ _ _ ih₁ ih₂ => exact .or _ _ ih₁ ih₂
  | all₁ _ _ ih => exact .all₁ _ ih
  | exs₁ _ _ ih => exact .exs₁ _ ih

/-- Renaming bound set variables preserves the levels of the analytical hierarchy. -/
lemma IsAnalHier.bmap {Γ : Polarity} {s : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : IsAnalHier Γ s φ) : IsAnalHier Γ s (SecondOrder.Semiformula.bmap g φ) := by
  induction h generalizing K with
  | arith Γ s h => exact .arith Γ s h.bmap
  | exs _ ih => exact .exs ih
  | all _ ih => exact .all ih
  | sigma _ ih => exact .sigma ih
  | pi _ ih => exact .pi ih
  | lift Γ Γ' _ ih => exact .lift Γ Γ' ih

/-- Renaming bound set variables preserves every formula class. -/
lemma FormulaClass.Mem.bmap {c : FormulaClass} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ N n}
    (h : c.Mem φ) : c.Mem (SecondOrder.Semiformula.bmap g φ) := by
  cases c with
  | arithHier Γ s => exact IsArithHier.bmap h
  | arith => exact IsArith.bmap h
  | analHier Γ s => exact IsAnalHier.bmap h
  | all => trivial

end BMap

namespace Model

variable (𝔐 : Model.{u})

/-- Formulas of `L₂` with parameters from `𝔐`, one bound set variable (the set variable of a
family) and `k` number variables. -/
abbrev UFormula (k : ℕ) := SecondOrder.Semiformula ℒₒᵣ 𝔐.sets 𝔐.N 1 k

variable {𝔐}

/-- Truth of a formula with a set variable, at the set `X` and the numbers `v`. -/
def URealize {k : ℕ} (φ : 𝔐.UFormula k) (X : Set 𝔐.N) (v : Fin k → 𝔐.N) : Prop :=
  φ.Eval 𝔐.sets Subtype.val id ![X] v

section URealize

variable {k : ℕ} {φ ψ : 𝔐.UFormula k} {X : Set 𝔐.N} {v : Fin k → 𝔐.N}

/-- `⊤` holds at every set. -/
@[simp] lemma urealize_verum : 𝔐.URealize ⊤ X v := by
  simp [URealize]

/-- `⊥` fails at every set. -/
@[simp] lemma urealize_falsum : ¬𝔐.URealize ⊥ X v := by
  simp [URealize]

/-- A conjunction holds iff both conjuncts hold. -/
@[simp] lemma urealize_and : 𝔐.URealize (φ ⋏ ψ) X v ↔ 𝔐.URealize φ X v ∧ 𝔐.URealize ψ X v := by
  simp [URealize]

/-- A disjunction holds iff one of the disjuncts holds. -/
@[simp] lemma urealize_or : 𝔐.URealize (φ ⋎ ψ) X v ↔ 𝔐.URealize φ X v ∨ 𝔐.URealize ψ X v := by
  simp [URealize]

/-- A negation holds iff the negated formula fails. -/
@[simp] lemma urealize_neg : 𝔐.URealize (∼φ) X v ↔ ¬𝔐.URealize φ X v := by
  simp [URealize]

/-- A universal number quantifier ranges over all numbers of `𝔐`. -/
@[simp] lemma urealize_all {φ : 𝔐.UFormula (k + 1)} :
    𝔐.URealize (∀¹ φ) X v ↔ ∀ x, 𝔐.URealize φ X (x :> v) := by
  simp [URealize]

/-- An existential number quantifier ranges over all numbers of `𝔐`. -/
@[simp] lemma urealize_exs {φ : 𝔐.UFormula (k + 1)} :
    𝔐.URealize (∃¹ φ) X v ↔ ∃ x, 𝔐.URealize φ X (x :> v) := by
  simp [URealize]

/-- `t < u` is evaluated with the order of `𝔐`. -/
@[simp] lemma urealize_lt {t u : 𝔐.Term k} :
    𝔐.URealize (ltFormula t u) X v ↔ termVal t v < termVal u v := by
  simp only [URealize, ltFormula, SecondOrder.Semiformula.eval_rel]
  exact Iff.rfl

/-- `t = u` is evaluated as equality in `𝔐`. -/
@[simp] lemma urealize_eq {t u : 𝔐.Term k} :
    𝔐.URealize (.rel Language.ORing.Rel.eq ![t, u]) X v ↔ termVal t v = termVal u v := by
  simp only [URealize, SecondOrder.Semiformula.eval_rel]
  exact Iff.rfl

/-- `t ∈ Z` holds iff the value of `t` belongs to the set `Z` of the model. -/
@[simp] lemma urealize_mem {Z : 𝔐.sets} {t : 𝔐.Term k} :
    𝔐.URealize (.fvar Z t) X v ↔ termVal t v ∈ (Z : Set 𝔐.N) := by
  simp [URealize]

/-- `t ∉ Z` holds iff the value of `t` does not belong to the set `Z` of the model. -/
@[simp] lemma urealize_nmem {Z : 𝔐.sets} {t : 𝔐.Term k} :
    𝔐.URealize (.nfvar Z t) X v ↔ termVal t v ∉ (Z : Set 𝔐.N) := by
  simp [URealize]

/-- The atom `t ∈ X` of the set variable. -/
@[simp] lemma urealize_var {i : Fin 1} {t : 𝔐.Term k} :
    𝔐.URealize (.bvar i t) X v ↔ termVal t v ∈ X := by
  simp [URealize]

/-- The atom `t ∉ X` of the set variable. -/
@[simp] lemma urealize_nvar {i : Fin 1} {t : 𝔐.Term k} :
    𝔐.URealize (.nbvar i t) X v ↔ termVal t v ∉ X := by
  simp [URealize]

/-- A bounded universal quantifier `∀x < t` ranges over the numbers below the value of `t`. -/
@[simp] lemma urealize_ball {φ : 𝔐.UFormula (k + 1)} {t : 𝔐.Term (k + 1)} :
    𝔐.URealize (∀¹[ltFormula #0 t] φ) X v ↔
      ∀ x, x < termVal t (x :> v) → 𝔐.URealize φ X (x :> v) := by
  simp only [URealize, FirstOrder.ball, ltFormula, Semiformula.eval_fal₀, Nat.succ_eq_add_one,
    LogicalConnective.HomClass.map_imply, SecondOrder.Semiformula.eval_rel, Matrix.comp₂,
    Nat.reduceAdd, Semiterm.val_bvar, Matrix.cons_val_zero, LogicalConnective.Prop.arrow_eq]
  exact Iff.rfl

/-- A bounded existential quantifier `∃x < t` ranges over the numbers below the value of `t`. -/
@[simp] lemma urealize_bexs {φ : 𝔐.UFormula (k + 1)} {t : 𝔐.Term (k + 1)} :
    𝔐.URealize (∃¹[ltFormula #0 t] φ) X v ↔
      ∃ x, x < termVal t (x :> v) ∧ 𝔐.URealize φ X (x :> v) := by
  simp only [URealize, FirstOrder.bexs, ltFormula, Semiformula.eval_exs₀, Nat.succ_eq_add_one,
    LogicalConnective.HomClass.map_and, SecondOrder.Semiformula.eval_rel, Matrix.comp₂,
    Nat.reduceAdd, Semiterm.val_bvar, Matrix.cons_val_zero, LogicalConnective.Prop.and_eq]
  exact Iff.rfl

/-- Realizing a formula after substituting terms for its number variables. -/
lemma urealize_subst {m : ℕ} (φ : 𝔐.UFormula m) (u : Fin m → 𝔐.Term k) :
    𝔐.URealize (FirstOrder.Rew.subst u ▹ φ) X v ↔ 𝔐.URealize φ X fun i ↦ termVal (u i) v := by
  unfold URealize
  rw [eval_rew]
  have h₁ : (Semiterm.val v id ∘ FirstOrder.Rew.subst u ∘ Semiterm.fvar : 𝔐.N → 𝔐.N) = id := by
    funext x; simp
  have h₂ : (Semiterm.val v id ∘ FirstOrder.Rew.subst u ∘ Semiterm.bvar) =
      fun i ↦ termVal (u i) v := by
    funext i; simp
  rw [h₁, h₂]

/-- A formula without a set variable, read as a formula with one. -/
lemma urealize_bmap (φ : 𝔐.Formula k) :
    𝔐.URealize (SecondOrder.Semiformula.bmap Fin.castSucc φ) X v ↔ 𝔐.Realize φ v := by
  have h : (![X] ∘ Fin.castSucc : Fin 0 → Set 𝔐.N) = ![] := funext fun i ↦ Fin.elim0 i
  unfold URealize Realize
  rw [eval_bmap, h]

end URealize

/-! ### Term functions -/

namespace TermFn

variable {k : ℕ} {f : (Fin k → 𝔐.N) → 𝔐.N}

/-- A term function does not mind a new first variable. -/
lemma comp_tail (hf : TermFn f) : TermFn fun w : Fin (k + 1) → 𝔐.N ↦ f fun i ↦ w i.succ := by
  obtain ⟨t, -, ht⟩ := hf.exists_positive
  refine ⟨t, fun w ↦ ?_⟩
  change f (fun i ↦ w i.succ) = _
  rw [ht (w 0)]
  simp

/-- A term of `L₂` evaluated at term functions is a term function. -/
lemma semitermVal {n : ℕ} (t : Semiterm ℒₒᵣ 𝔐.N n) {e : (Fin k → 𝔐.N) → Fin n → 𝔐.N}
    (he : ∀ i, TermFn fun v ↦ e v i) : TermFn fun v ↦ t.val (e v) id := by
  choose w hw using he
  refine ⟨FirstOrder.Rew.subst w t, fun v ↦ ?_⟩
  simp only [termVal, Semiterm.val_substs]
  congr 1
  funext i
  exact hw i v

end TermFn

variable (𝔐) in
/-- `Θ` is uniformly definable in the class `c`: one formula `φ` of class `c`, with parameters
from `𝔐`, a bound set variable and `k` number variables, defines `Θ X` for every set `X`. -/
def UDefinable (c : FormulaClass) {k : ℕ} (Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop) : Prop :=
  ∃ φ : 𝔐.UFormula k, c.Mem φ ∧ ∀ X v, Θ X v ↔ 𝔐.URealize φ X v

variable (𝔐) in
/-- A family of unary predicates is uniformly definable: the formulas `θ(n, X)` of
[Simpson2009], §V.2. -/
abbrev UDefinablePred (c : FormulaClass) (Θ : Set 𝔐.N → 𝔐.N → Prop) : Prop :=
  𝔐.UDefinable c (k := 1) fun X v ↦ Θ X (v 0)

namespace UDefinable

variable {c : FormulaClass} {Γ Γ' : Polarity} {s s' k : ℕ} {P Q : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
  {P' : Set 𝔐.N → 𝔐.N → (Fin k → 𝔐.N) → Prop} {f g : (Fin k → 𝔐.N) → 𝔐.N}

/-- Uniform definability depends only on the extension of the family. -/
lemma of_iff (h : 𝔐.UDefinable c P) (e : ∀ X v, P X v ↔ Q X v) : 𝔐.UDefinable c Q := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, hφ, fun X v ↦ (e X v).symm.trans (hP X v)⟩

/-- A definable predicate is a uniformly definable family that does not depend on its set. -/
lemma of_definable {R : (Fin k → 𝔐.N) → Prop} (h : 𝔐.Definable c R) :
    𝔐.UDefinable c fun _ v ↦ R v := by
  obtain ⟨φ, hφ, hR⟩ := h
  exact ⟨SecondOrder.Semiformula.bmap Fin.castSucc φ, hφ.bmap,
    fun X v ↦ (hR v).trans (urealize_bmap φ).symm⟩

/-! #### Inclusions between classes -/

/-- A `Γ⁰ₛ` uniformly definable family is `Γ'⁰ₛ₊₁` uniformly definable, for either polarity `Γ'`. -/
lemma arithHier_succ (h : 𝔐.UDefinable (.arithHier Γ s) P) :
    𝔐.UDefinable (.arithHier Γ' (s + 1)) P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, IsArithHier.succ hφ, hP⟩

/-- `arithHier_succ` with the level `s` and the hypothesis at `s - 1`, the form
`rm_definability` uses. -/
lemma arithHier_of_pred (hs : 0 < s) (h : 𝔐.UDefinable (.arithHier Γ (s - 1)) P) :
    𝔐.UDefinable (.arithHier Γ' s) P := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  exact arithHier_succ (by simpa using h)

/-- Uniform `Γ⁰ₛ` definability implies uniform `Γ⁰ₛ'` definability for `s ≤ s'`. -/
lemma arithHier_mono (h : 𝔐.UDefinable (.arithHier Γ s) P) (hs : s ≤ s') :
    𝔐.UDefinable (.arithHier Γ s') P := by
  rcases hs.lt_or_eq with hs | rfl
  · obtain ⟨φ, hφ, hP⟩ := h
    exact ⟨φ, IsArithHier.mono hφ hs, hP⟩
  · exact h

/-- Uniform `Γ⁰₀` definability (`Σ⁰₀ = Π⁰₀`, the bounded formulas) implies uniform `Γ'⁰ₛ`
definability. -/
lemma arithHier_zero (h : 𝔐.UDefinable (.arithHier Γ 0) P) :
    𝔐.UDefinable (.arithHier Γ' s) P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, .bounded Γ' s (isBounded_of_isArithHier_zero hφ), hP⟩

/-- Every uniformly `Σ⁰ₛ` or `Π⁰ₛ` definable family is uniformly arithmetical. -/
lemma arith_of_arithHier (h : 𝔐.UDefinable (.arithHier Γ s) P) : 𝔐.UDefinable .arith P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, IsArithHier.isArith hφ, hP⟩

/-- Every uniformly arithmetical family is uniformly `Σ¹ₛ` and `Π¹ₛ` definable. -/
lemma analHier_of_arith (h : 𝔐.UDefinable .arith P) : 𝔐.UDefinable (.analHier Γ s) P := by
  obtain ⟨φ, hφ, hP⟩ := h
  exact ⟨φ, .arith Γ s hφ, hP⟩

/-- Every uniformly definable family is uniformly definable in the class of all formulas. -/
lemma all_of (h : 𝔐.UDefinable c P) : 𝔐.UDefinable .all P := by
  obtain ⟨φ, -, hP⟩ := h
  exact ⟨φ, trivial, hP⟩

/-- A `Δ⁰₁` family belongs to every class containing the `Δ⁰₁` predicates. -/
lemma of_delta01 (hc : c.ContainsDelta01) (hσ : 𝔐.UDefinable (𝚺⁰ 1) P)
    (hπ : 𝔐.UDefinable (𝚷⁰ 1) P) : 𝔐.UDefinable c P := by
  cases c with
  | arithHier Γ s =>
    cases Γ with
    | sigma => exact hσ.arithHier_mono hc
    | pi => exact hπ.arithHier_mono hc
  | arith => exact arith_of_arithHier hσ
  | analHier Γ s => exact analHier_of_arith (arith_of_arithHier hσ)
  | all => exact all_of hσ

/-! #### Atomic formulas -/

/-- A proposition not depending on the set or the numbers. -/
lemma const (p : Prop) : 𝔐.UDefinable c fun _ (_ : Fin k → 𝔐.N) ↦ p :=
  of_definable (Definable.const p)

/-- Membership in the set variable, `t ∈ X`, for a term `t`. -/
lemma memVar (hf : TermFn f) : 𝔐.UDefinable c fun X v ↦ f v ∈ X := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨.bvar 0 t, FormulaClass.mem_of_isBounded (.bvar _ _),
    fun X v ↦ by simp only [urealize_var, ht]⟩

/-- Non-membership in the set variable, `t ∉ X`, for a term `t`. -/
lemma not_memVar (hf : TermFn f) : 𝔐.UDefinable c fun X v ↦ f v ∉ X := by
  obtain ⟨t, ht⟩ := hf
  exact ⟨.nbvar 0 t, FormulaClass.mem_of_isBounded (.nbvar _ _),
    fun X v ↦ by simp only [urealize_nvar, ht]⟩

/-! #### Connectives -/

/-- Uniform `Σ⁰ₛ` (resp. `Π⁰ₛ`) definability is closed under conjunction. -/
lemma and (hP : 𝔐.UDefinable (.arithHier Γ s) P) (hQ : 𝔐.UDefinable (.arithHier Γ s) Q) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ P X v ∧ Q X v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋏ ψ, IsArithHier.and hφ hψ, fun X v ↦ by simp only [urealize_and, hP, hQ]⟩

/-- Uniform `Σ⁰ₛ` (resp. `Π⁰ₛ`) definability is closed under disjunction. -/
lemma or (hP : 𝔐.UDefinable (.arithHier Γ s) P) (hQ : 𝔐.UDefinable (.arithHier Γ s) Q) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ P X v ∨ Q X v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋎ ψ, IsArithHier.or hφ hψ, fun X v ↦ by simp only [urealize_or, hP, hQ]⟩

/-- Negation turns uniform `Γ⁰ₛ` definability into uniform `Γ.alt⁰ₛ` definability. -/
lemma not (hP : 𝔐.UDefinable (.arithHier Γ s) P) :
    𝔐.UDefinable (.arithHier Γ.alt s) fun X v ↦ ¬P X v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  exact ⟨∼φ, IsArithHier.neg hφ, fun X v ↦ by simp only [urealize_neg, hP]⟩

/-- The negation of a uniformly `Π⁰ₛ` definable family is uniformly `Σ⁰ₛ` definable. -/
lemma not_sigma (hP : 𝔐.UDefinable (𝚷⁰ s) P) : 𝔐.UDefinable (𝚺⁰ s) fun X v ↦ ¬P X v :=
  not hP

/-- The negation of a uniformly `Σ⁰ₛ` definable family is uniformly `Π⁰ₛ` definable. -/
lemma not_pi (hP : 𝔐.UDefinable (𝚺⁰ s) P) : 𝔐.UDefinable (𝚷⁰ s) fun X v ↦ ¬P X v :=
  not hP

/-- Negation, with the polarity of the hypothesis written `Γ.alt` and that of the result `Γ`. -/
lemma not_of_alt (hP : 𝔐.UDefinable (.arithHier Γ.alt s) P) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ ¬P X v := by
  simpa only [Polarity.alt_alt] using not hP

/-- Uniform `Γ⁰ₛ` definability is closed under implication with a uniformly `Γ.alt⁰ₛ` definable
hypothesis. -/
lemma imp (hP : 𝔐.UDefinable (.arithHier Γ.alt s) P) (hQ : 𝔐.UDefinable (.arithHier Γ s) Q) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ P X v → Q X v :=
  (or (not_of_alt hP) hQ).of_iff fun _ _ ↦ imp_iff_not_or.symm

/-- If `P` is uniformly `Π⁰ₛ` and `Q` uniformly `Σ⁰ₛ` definable, then `P → Q` is uniformly `Σ⁰ₛ`
definable. -/
lemma imp_sigma (hP : 𝔐.UDefinable (𝚷⁰ s) P) (hQ : 𝔐.UDefinable (𝚺⁰ s) Q) :
    𝔐.UDefinable (𝚺⁰ s) fun X v ↦ P X v → Q X v :=
  imp (Γ := 𝚺) hP hQ

/-- If `P` is uniformly `Σ⁰ₛ` and `Q` uniformly `Π⁰ₛ` definable, then `P → Q` is uniformly `Π⁰ₛ`
definable. -/
lemma imp_pi (hP : 𝔐.UDefinable (𝚺⁰ s) P) (hQ : 𝔐.UDefinable (𝚷⁰ s) Q) :
    𝔐.UDefinable (𝚷⁰ s) fun X v ↦ P X v → Q X v :=
  imp (Γ := 𝚷) hP hQ

/-- An implication from a `Γ⁰ₛ` to a `Γ.alt⁰ₛ` uniformly definable family is `Γ.alt⁰ₛ`
uniformly definable. -/
lemma imp_alt (hP : 𝔐.UDefinable (.arithHier Γ s) P)
    (hQ : 𝔐.UDefinable (.arithHier Γ.alt s) Q) :
    𝔐.UDefinable (.arithHier Γ.alt s) fun X v ↦ P X v → Q X v :=
  imp (by rwa [Polarity.alt_alt]) hQ

/-- `↔` of two families that are uniformly both `Σ⁰ₛ` and `Π⁰ₛ` definable is uniformly `Γ⁰ₛ`
definable. -/
lemma iff (hP : 𝔐.UDefinable (.arithHier Γ s) P) (hP' : 𝔐.UDefinable (.arithHier Γ.alt s) P)
    (hQ : 𝔐.UDefinable (.arithHier Γ s) Q) (hQ' : 𝔐.UDefinable (.arithHier Γ.alt s) Q) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ P X v ↔ Q X v :=
  (or (and hP hQ) (and (not_of_alt hP') (not_of_alt hQ'))).of_iff fun _ _ ↦ by tauto

/-- Uniform arithmetical definability is closed under conjunction. -/
lemma arith_and (hP : 𝔐.UDefinable .arith P) (hQ : 𝔐.UDefinable .arith Q) :
    𝔐.UDefinable .arith fun X v ↦ P X v ∧ Q X v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋏ ψ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.and _ _ hφ hψ,
    fun X v ↦ by simp only [urealize_and, hP, hQ]⟩

/-- Uniform arithmetical definability is closed under disjunction. -/
lemma arith_or (hP : 𝔐.UDefinable .arith P) (hQ : 𝔐.UDefinable .arith Q) :
    𝔐.UDefinable .arith fun X v ↦ P X v ∨ Q X v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨ψ, hψ, hQ⟩ := hQ
  exact ⟨φ ⋎ ψ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.or _ _ hφ hψ,
    fun X v ↦ by simp only [urealize_or, hP, hQ]⟩

/-- Uniform arithmetical definability is closed under negation. -/
lemma arith_not (hP : 𝔐.UDefinable .arith P) : 𝔐.UDefinable .arith fun X v ↦ ¬P X v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  exact ⟨∼φ, hφ.neg, fun X v ↦ by simp only [urealize_neg, hP]⟩

/-- Uniform arithmetical definability is closed under implication. -/
lemma arith_imp (hP : 𝔐.UDefinable .arith P) (hQ : 𝔐.UDefinable .arith Q) :
    𝔐.UDefinable .arith fun X v ↦ P X v → Q X v :=
  (arith_or (arith_not hP) hQ).of_iff fun _ _ ↦ imp_iff_not_or.symm

/-- Uniform arithmetical definability is closed under `↔`. -/
lemma arith_iff (hP : 𝔐.UDefinable .arith P) (hQ : 𝔐.UDefinable .arith Q) :
    𝔐.UDefinable .arith fun X v ↦ P X v ↔ Q X v :=
  (arith_or (arith_and hP hQ) (arith_and (arith_not hP) (arith_not hQ))).of_iff
    fun _ _ ↦ by tauto

/-! #### Number quantifiers -/

/-- Uniform `Γ⁰ₛ` definability is closed under bounded universal quantification `∀x < f`. -/
lemma ball (hf : TermFn f)
    (hP : 𝔐.UDefinable (.arithHier Γ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ ∀ x < f v, P' X x v := by
  obtain ⟨t, ht, hft⟩ := hf.exists_positive
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∀¹[ltFormula #0 t] φ, IsArithHier.ball ht hφ, fun X v ↦ ?_⟩
  rw [urealize_ball]
  refine forall_congr' fun x ↦ ?_
  rw [← hft x v, ← hP]
  simp

/-- Uniform `Γ⁰ₛ` definability is closed under bounded existential quantification `∃x < f`. -/
lemma bexs (hf : TermFn f)
    (hP : 𝔐.UDefinable (.arithHier Γ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ ∃ x < f v, P' X x v := by
  obtain ⟨t, ht, hft⟩ := hf.exists_positive
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∃¹[ltFormula #0 t] φ, IsArithHier.bexs ht hφ, fun X v ↦ ?_⟩
  rw [urealize_bexs]
  refine exists_congr fun x ↦ ?_
  rw [← hft x v, ← hP]
  simp

/-- Uniform `Γ⁰ₛ` definability is closed under `∀x ≤ f`, in models of `PA⁻`. -/
lemma ball_le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f)
    (hP : 𝔐.UDefinable (.arithHier Γ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ ∀ x ≤ f v, P' X x v :=
  (ball (hf.add .one) hP).of_iff fun _ _ ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

/-- Uniform `Γ⁰ₛ` definability is closed under `∃x ≤ f`, in models of `PA⁻`. -/
lemma bexs_le [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hf : TermFn f)
    (hP : 𝔐.UDefinable (.arithHier Γ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ ∃ x ≤ f v, P' X x v :=
  (bexs (hf.add .one) hP).of_iff fun _ _ ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

/-- For `s > 0`, uniform `Σ⁰ₛ` definability is closed under unbounded existential quantification. -/
lemma exs (hs : 0 < s) (hP : 𝔐.UDefinable (𝚺⁰ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (𝚺⁰ s) fun X v ↦ ∃ x, P' X x v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∃¹ φ, IsArithHier.exs hφ, fun X v ↦ ?_⟩
  rw [urealize_exs]
  refine exists_congr fun x ↦ ?_
  rw [← hP]
  simp

/-- For `s > 0`, uniform `Π⁰ₛ` definability is closed under unbounded universal quantification. -/
lemma all (hs : 0 < s) (hP : 𝔐.UDefinable (𝚷⁰ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (𝚷⁰ s) fun X v ↦ ∀ x, P' X x v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∀¹ φ, IsArithHier.all hφ, fun X v ↦ ?_⟩
  rw [urealize_all]
  refine forall_congr' fun x ↦ ?_
  rw [← hP]
  simp

/-- Uniform arithmetical definability is closed under existential number quantification. -/
lemma arith_exs (hP : 𝔐.UDefinable .arith fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable .arith fun X v ↦ ∃ x, P' X x v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∃¹ φ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.exs₁ _ hφ, fun X v ↦ ?_⟩
  rw [urealize_exs]
  refine exists_congr fun x ↦ ?_
  rw [← hP]
  simp

/-- Uniform arithmetical definability is closed under universal number quantification. -/
lemma arith_all (hP : 𝔐.UDefinable .arith fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable .arith fun X v ↦ ∀ x, P' X x v := by
  obtain ⟨φ, hφ, hP⟩ := hP
  refine ⟨∀¹ φ, SecondOrder.Semiformula.IsSecondOrderQuantifierFree.all₁ _ hφ, fun X v ↦ ?_⟩
  rw [urealize_all]
  refine forall_congr' fun x ↦ ?_
  rw [← hP]
  simp

/-! #### Substitution of terms and of definable functions -/

/-- Uniform definability is preserved by substituting term functions for the variables. -/
lemma comp {m : ℕ} {R : Set 𝔐.N → (Fin m → 𝔐.N) → Prop} (hR : 𝔐.UDefinable c R)
    {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, TermFn (t i)) :
    𝔐.UDefinable c fun X v ↦ R X fun i ↦ t i v := by
  obtain ⟨φ, hφ, hR⟩ := hR
  choose u hu using ht
  refine ⟨FirstOrder.Rew.subst u ▹ φ, FormulaClass.Mem.rew hφ _, fun X v ↦ ?_⟩
  rw [urealize_subst, ← hR]
  simp only [hu]

/-- Renaming the number variables of a family. -/
lemma comp_var {m : ℕ} {R : Set 𝔐.N → (Fin m → 𝔐.N) → Prop} (hR : 𝔐.UDefinable c R)
    (e : Fin m → Fin k) : 𝔐.UDefinable c fun X v ↦ R X fun i ↦ v (e i) :=
  hR.comp fun i ↦ .var (e i)

/-- Substituting a definable function for the first variable, at levels `≥ 1`. -/
private lemma compFn_cons (hs : 0 < s) {R : Set 𝔐.N → (Fin (k + 1) → 𝔐.N) → Prop}
    (hR : 𝔐.UDefinable (.arithHier Γ s) R) (hf : DefinableFn f) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ R X (f v :> v) := by
  have hgraph : 𝔐.UDefinable (𝚺⁰ s) fun _ (w : Fin (k + 1) → 𝔐.N) ↦ w 0 = f fun i ↦ w i.succ :=
    of_definable (Definable.arithHier_mono hf hs)
  cases Γ with
  | sigma =>
    refine (exs hs (P' := fun X y v ↦ y = f v ∧ R X (y :> v)) ?_).of_iff fun X v ↦ by simp
    exact (and hgraph hR).of_iff fun X w ↦ by simp
  | pi =>
    refine (all hs (P' := fun X y v ↦ y = f v → R X (y :> v)) ?_).of_iff fun X v ↦ by simp
    exact (imp_pi hgraph hR).of_iff fun X w ↦ by simp

/-- Substituting a definable function for the first variable of an arithmetical family. -/
private lemma arith_compFn_cons {R : Set 𝔐.N → (Fin (k + 1) → 𝔐.N) → Prop}
    (hR : 𝔐.UDefinable .arith R) (hf : DefinableFn f) :
    𝔐.UDefinable .arith fun X v ↦ R X (f v :> v) := by
  refine (arith_exs (P' := fun X y v ↦ y = f v ∧ R X (y :> v)) ?_).of_iff fun X v ↦ by simp
  exact (arith_and (of_definable (Definable.arith_of_arithHier hf)) hR).of_iff
    fun X w ↦ by simp

/-- Substituting definable functions `t` of the first `k` variables for the last `m` variables,
in a class `c` that allows substituting one function (`hcons`). -/
private lemma compFn_aux
    (hcons : ∀ {k : ℕ} {R : Set 𝔐.N → (Fin (k + 1) → 𝔐.N) → Prop} {f : (Fin k → 𝔐.N) → 𝔐.N},
      𝔐.UDefinable c R → DefinableFn f → 𝔐.UDefinable c fun X v ↦ R X (f v :> v))
    {m : ℕ} : ∀ {k : ℕ} {R : Set 𝔐.N → (Fin k → 𝔐.N) → (Fin m → 𝔐.N) → Prop},
      𝔐.UDefinable c (fun X (w : Fin (k + m) → 𝔐.N) ↦
        R X (fun j ↦ w (Fin.castAdd m j)) fun i ↦ w (Fin.natAdd k i)) →
      ∀ {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N}, (∀ i, DefinableFn (t i)) →
        𝔐.UDefinable c fun X v ↦ R X v fun i ↦ t i v := by
  induction m with
  | zero =>
    exact fun hR _ _ ↦ hR.of_iff fun X w ↦ iff_of_eq (congrArg _ (Subsingleton.elim _ _))
  | succ m ih =>
    intro k R hR t ht
    have hR' : 𝔐.UDefinable c fun X (w : Fin (k + 1 + m) → 𝔐.N) ↦
        R X (fun j ↦ w (Fin.castAdd m j.succ))
          (w (Fin.castAdd m 0) :> fun i ↦ w (Fin.natAdd (k + 1) i)) := by
      refine (hR.comp_var (Fin.append (fun j ↦ Fin.castAdd m j.succ)
        (Fin.castAdd m 0 :> fun i ↦ Fin.natAdd (k + 1) i))).of_iff fun X w ↦ ?_
      simp only [Fin.append_left, Fin.append_right]
      refine iff_of_eq (congrArg _ (funext fun i ↦ ?_))
      cases i using Fin.cases <;> simp
    have := ih (R := fun X u y ↦ R X (fun j ↦ u j.succ) (u 0 :> y)) hR'
      (t := fun i u ↦ t i.succ fun j ↦ u j.succ) fun i ↦
        DefinableFn.comp (ht i.succ) fun j ↦ DefinableFn.var j.succ
    exact (hcons this (ht 0)).of_iff fun X v ↦
      iff_of_eq (congrArg (R X v) (Matrix.zero_cons_succ_eq_self fun i ↦ t i v))

/-- Substituting definable functions for the variables of a family, at levels `≥ 1`. -/
lemma compFn {m : ℕ} {R : Set 𝔐.N → (Fin m → 𝔐.N) → Prop} (hs : 0 < s)
    (hR : 𝔐.UDefinable (.arithHier Γ s) R) {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N}
    (ht : ∀ i, DefinableFn (t i)) : 𝔐.UDefinable (.arithHier Γ s) fun X v ↦ R X fun i ↦ t i v :=
  compFn_aux (fun hR hf ↦ compFn_cons hs hR hf) (R := fun X _ y ↦ R X y)
    (hR.comp_var (Fin.natAdd k)) ht

/-- Substituting definable functions for the variables of an arithmetical family. -/
lemma arith_compFn {m : ℕ} {R : Set 𝔐.N → (Fin m → 𝔐.N) → Prop} (hR : 𝔐.UDefinable .arith R)
    {t : Fin m → (Fin k → 𝔐.N) → 𝔐.N} (ht : ∀ i, DefinableFn (t i)) :
    𝔐.UDefinable .arith fun X v ↦ R X fun i ↦ t i v :=
  compFn_aux arith_compFn_cons (R := fun X _ y ↦ R X y) (hR.comp_var (Fin.natAdd k)) ht

/-- Membership of a definable function in the set variable. -/
lemma memVar_fn (hc : c.ContainsDelta01) (hf : DefinableFn f) :
    𝔐.UDefinable c fun X v ↦ f v ∈ X := by
  have ht : ∀ i, DefinableFn (![f] i) := Fin.forall_fin_one.mpr hf
  refine of_delta01 hc ?_ ?_ <;>
  · exact (compFn (R := fun X (w : Fin 1 → 𝔐.N) ↦ w 0 ∈ X) one_pos (memVar (.var 0)) ht).of_iff
      fun X v ↦ by simp

/-! #### Bounded quantifiers with a definable bound -/

/-- A bounded quantifier `∀ x < y`, with `y` a new first variable. -/
private lemma ball_var
    (hP : 𝔐.UDefinable (.arithHier Γ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (.arithHier Γ s) fun X (u : Fin (k + 1) → 𝔐.N) ↦
      ∀ x < u 0, P' X x fun i ↦ u i.succ :=
  ball (.var 0) ((hP.comp_var (Fin.cases 0 fun i ↦ i.succ.succ)).of_iff fun X w ↦ by simp)

/-- A bounded quantifier `∃ x < y`, with `y` a new first variable. -/
private lemma bexs_var
    (hP : 𝔐.UDefinable (.arithHier Γ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (.arithHier Γ s) fun X (u : Fin (k + 1) → 𝔐.N) ↦
      ∃ x < u 0, P' X x fun i ↦ u i.succ :=
  bexs (.var 0) ((hP.comp_var (Fin.cases 0 fun i ↦ i.succ.succ)).of_iff fun X w ↦ by simp)

/-- A bounded universal quantifier with a definable bound. -/
lemma ball_fn (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.UDefinable (.arithHier Γ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ ∀ x < f v, P' X x v :=
  (compFn_cons hs (ball_var hP) hf).of_iff fun X v ↦ by simp

/-- A bounded existential quantifier with a definable bound. -/
lemma bexs_fn (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.UDefinable (.arithHier Γ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ ∃ x < f v, P' X x v :=
  (compFn_cons hs (bexs_var hP) hf).of_iff fun X v ↦ by simp

/-- A bounded universal quantifier `∀ x ≤ f v` with a definable bound. -/
lemma ball_le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.UDefinable (.arithHier Γ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ ∀ x ≤ f v, P' X x v :=
  (ball_fn hs (hf.add (.const 1)) hP).of_iff fun _ _ ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

/-- A bounded existential quantifier `∃ x ≤ f v` with a definable bound. -/
lemma bexs_le_fn [𝔐.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] (hs : 0 < s) (hf : DefinableFn f)
    (hP : 𝔐.UDefinable (.arithHier Γ s) fun X w ↦ P' X (w 0) fun i ↦ w i.succ) :
    𝔐.UDefinable (.arithHier Γ s) fun X v ↦ ∃ x ≤ f v, P' X x v :=
  (bexs_fn hs (hf.add (.const 1)) hP).of_iff fun _ _ ↦ by
    simp only [FFL.FirstOrder.Arithmetic.le_iff_lt_succ]

/-! #### Substituting a family of sets for the set variable -/

/-- An arithmetical formula, with its set variable read as the family `F Y (g u)` and its number
variables as term functions `e u`, defines a family uniformly in `Y`. -/
private lemma eval_family {m : ℕ} {F : Set 𝔐.N → (Fin m → 𝔐.N) → Set 𝔐.N}
    (hF : 𝔐.UDefinable .arith fun Y (u : Fin (m + 1) → 𝔐.N) ↦ u 0 ∈ F Y fun i ↦ u i.succ)
    {n : ℕ} {χ : 𝔐.UFormula n} (hχ : IsArith χ) :
    ∀ {K : ℕ} {e : (Fin K → 𝔐.N) → Fin n → 𝔐.N} {g : (Fin K → 𝔐.N) → Fin m → 𝔐.N},
      (∀ i, TermFn fun u ↦ e u i) → (∀ j, TermFn fun u ↦ g u j) →
      𝔐.UDefinable .arith fun Y u ↦ 𝔐.URealize χ (F Y (g u)) (e u) := by
  -- an atomic formula not mentioning the set variable is its own rewriting
  have atom {n : ℕ} {χ : 𝔐.UFormula n} (hχ : IsArith χ)
      (hind : ∀ Z Z' e, 𝔐.URealize χ Z e ↔ 𝔐.URealize χ Z' e) {K : ℕ}
      {e : (Fin K → 𝔐.N) → Fin n → 𝔐.N} (he : ∀ i, TermFn fun u ↦ e u i)
      (G : Set 𝔐.N → (Fin K → 𝔐.N) → Set 𝔐.N) :
      𝔐.UDefinable .arith fun Y u ↦ 𝔐.URealize χ (G Y u) (e u) := by
    choose w hw using he
    refine ⟨FirstOrder.Rew.subst w ▹ χ, hχ.rew _, fun Y u ↦ ?_⟩
    have he : e u = fun i ↦ termVal (w i) u := funext fun i ↦ hw i u
    change 𝔐.URealize χ (G Y u) (e u) ↔ _
    rw [urealize_subst, he]
    exact hind _ _ _
  -- the atom `t ∈ X` of the set variable
  have var {n : ℕ} (t : Semiterm ℒₒᵣ 𝔐.N n) {K : ℕ} {e : (Fin K → 𝔐.N) → Fin n → 𝔐.N}
      {g : (Fin K → 𝔐.N) → Fin m → 𝔐.N} (he : ∀ i, TermFn fun u ↦ e u i)
      (hg : ∀ j, TermFn fun u ↦ g u j) :
      𝔐.UDefinable .arith fun Y u ↦ t.val (e u) id ∈ F Y (g u) := by
    have ht : ∀ i, TermFn (((fun u ↦ t.val (e u) id) :> fun j u ↦ g u j) i) :=
      Fin.cases (TermFn.semitermVal t he) hg
    exact (hF.comp ht).of_iff fun Y u ↦ by simp
  induction hχ with
  | rel R v => exact fun he _ ↦ atom (.rel R v) (fun _ _ _ ↦ by simp [URealize]) he _
  | nrel R v => exact fun he _ ↦ atom (.nrel R v) (fun _ _ _ ↦ by simp [URealize]) he _
  | fvar => exact fun he _ ↦ atom .fvar (fun _ _ _ ↦ by simp) he _
  | nfvar => exact fun he _ ↦ atom .nfvar (fun _ _ _ ↦ by simp) he _
  | verum => exact fun _ _ ↦ (const True).of_iff fun _ _ ↦ by simp
  | falsum => exact fun _ _ ↦ (const False).of_iff fun _ _ ↦ by simp
  | bvar =>
    rename_i t
    exact fun he hg ↦ (var t he hg).of_iff fun Y u ↦ by simp [termVal]
  | nbvar =>
    rename_i t
    exact fun he hg ↦ (arith_not (var t he hg)).of_iff fun Y u ↦ by simp [termVal]
  | and _ _ _ _ ih₁ ih₂ =>
    exact fun he hg ↦ (arith_and (ih₁ he hg) (ih₂ he hg)).of_iff fun _ _ ↦ urealize_and.symm
  | or _ _ _ _ ih₁ ih₂ =>
    exact fun he hg ↦ (arith_or (ih₁ he hg) (ih₂ he hg)).of_iff fun _ _ ↦ urealize_or.symm
  | all₁ _ _ ih =>
    intro K e g he hg
    have h := ih (K := K + 1) (e := fun w ↦ w 0 :> e fun i ↦ w i.succ)
      (g := fun w ↦ g fun i ↦ w i.succ) (Fin.cases (.var 0) fun i ↦ (he i).comp_tail)
      fun j ↦ (hg j).comp_tail
    exact (arith_all (P' := fun Y x u ↦ 𝔐.URealize _ (F Y (g u)) (x :> e u)) h).of_iff
      fun _ _ ↦ urealize_all.symm
  | exs₁ _ _ ih =>
    intro K e g he hg
    have h := ih (K := K + 1) (e := fun w ↦ w 0 :> e fun i ↦ w i.succ)
      (g := fun w ↦ g fun i ↦ w i.succ) (Fin.cases (.var 0) fun i ↦ (he i).comp_tail)
      fun j ↦ (hg j).comp_tail
    exact (arith_exs (P' := fun Y x u ↦ 𝔐.URealize _ (F Y (g u)) (x :> e u)) h).of_iff
      fun _ _ ↦ urealize_exs.symm

/-- **Substituting a family of sets** for the set variable of an arithmetical family: if `Θ` is
uniformly arithmetical and membership in `F Y v` is uniformly arithmetical in `Y` and `v`, then
`Θ (F Y v)` is uniformly arithmetical in `Y` and `v`. For instance, a hierarchy's columns below
`j` (`F Y j = Yʲ`) can be fed to `Θ`. -/
theorem comp_family {m : ℕ} {Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop} (hΘ : 𝔐.UDefinable .arith Θ)
    {F : Set 𝔐.N → (Fin m → 𝔐.N) → Set 𝔐.N}
    (hF : 𝔐.UDefinable .arith fun Y (u : Fin (m + 1) → 𝔐.N) ↦ u 0 ∈ F Y fun i ↦ u i.succ)
    {t : Fin k → (Fin m → 𝔐.N) → 𝔐.N} (ht : ∀ i, DefinableFn (t i)) :
    𝔐.UDefinable .arith fun Y v ↦ Θ (F Y v) fun i ↦ t i v := by
  obtain ⟨φ, hφ, hΘφ⟩ := hΘ
  have h := eval_family hF hφ (e := fun (u : Fin (k + m) → 𝔐.N) i ↦ u (Fin.castAdd m i))
    (g := fun u j ↦ u (Fin.natAdd k j)) (fun i ↦ .var _) fun j ↦ .var _
  have hs : ∀ i, DefinableFn (Fin.append t (fun j (v : Fin m → 𝔐.N) ↦ v j) i) :=
    Fin.addCases (fun i ↦ by simpa using ht i) fun j ↦ by simpa using DefinableFn.var j
  exact (arith_compFn h hs).of_iff fun Y v ↦ by simp [hΘφ]

/-! #### Families that do not depend on their set -/

/-- Replaces the bound set variables of a formula without set quantifiers by the empty set. -/
private def dropVar {L : Language} {Ξ ξ : Type*} :
    {N n : ℕ} → SecondOrder.Semiformula L Ξ ξ N n → SecondOrder.Semiformula L Ξ ξ 0 n
  | _, _, .rel R v => .rel R v
  | _, _, .nrel R v => .nrel R v
  | _, _, .bvar _ _ => ⊥
  | _, _, .nbvar _ _ => ⊤
  | _, _, .fvar X t => .fvar X t
  | _, _, .nfvar X t => .nfvar X t
  | _, _, .verum => ⊤
  | _, _, .falsum => ⊥
  | _, _, .and φ ψ => dropVar φ ⋏ dropVar ψ
  | _, _, .or φ ψ => dropVar φ ⋎ dropVar ψ
  | _, _, .all₁ φ => ∀¹ dropVar φ
  | _, _, .exs₁ φ => ∃¹ dropVar φ
  | _, _, .all₂ _ => ⊤
  | _, _, .exs₂ _ => ⊤

section dropVar

variable {L : Language} {Ξ ξ : Type*} {N n : ℕ}

@[simp] private lemma dropVar_verum : dropVar (⊤ : SecondOrder.Semiformula L Ξ ξ N n) = ⊤ := rfl

@[simp] private lemma dropVar_falsum : dropVar (⊥ : SecondOrder.Semiformula L Ξ ξ N n) = ⊥ := rfl

@[simp] private lemma dropVar_and (φ ψ : SecondOrder.Semiformula L Ξ ξ N n) :
    dropVar (φ ⋏ ψ) = dropVar φ ⋏ dropVar ψ := rfl

@[simp] private lemma dropVar_or (φ ψ : SecondOrder.Semiformula L Ξ ξ N n) :
    dropVar (φ ⋎ ψ) = dropVar φ ⋎ dropVar ψ := rfl

@[simp] private lemma dropVar_all (φ : SecondOrder.Semiformula L Ξ ξ N (n + 1)) :
    dropVar (∀¹ φ) = ∀¹ dropVar φ := rfl

@[simp] private lemma dropVar_exs (φ : SecondOrder.Semiformula L Ξ ξ N (n + 1)) :
    dropVar (∃¹ φ) = ∃¹ dropVar φ := rfl

end dropVar

private lemma dropVar_spec {n : ℕ} {φ : 𝔐.UFormula n} (hφ : IsArith φ) :
    IsArith (dropVar φ) ∧ ∀ v, 𝔐.Realize (dropVar φ) v ↔ 𝔐.URealize φ ∅ v := by
  induction hφ with
  | rel | nrel | bvar | nbvar | fvar | nfvar | verum | falsum =>
    exact ⟨by simp [dropVar], fun _ ↦ by simp [Realize, URealize, dropVar]⟩
  | and _ _ _ _ ih₁ ih₂ =>
    simp only [dropVar_and]
    exact ⟨.and _ _ ih₁.1 ih₂.1, fun v ↦ (realize_and).trans
      ((and_congr (ih₁.2 v) (ih₂.2 v)).trans urealize_and.symm)⟩
  | or _ _ _ _ ih₁ ih₂ =>
    simp only [dropVar_or]
    exact ⟨.or _ _ ih₁.1 ih₂.1, fun v ↦ (realize_or).trans
      ((or_congr (ih₁.2 v) (ih₂.2 v)).trans urealize_or.symm)⟩
  | all₁ _ _ ih =>
    simp only [dropVar_all]
    exact ⟨.all₁ _ ih.1, fun v ↦ (realize_all).trans
      ((forall_congr' fun x ↦ ih.2 (x :> v)).trans urealize_all.symm)⟩
  | exs₁ _ _ ih =>
    simp only [dropVar_exs]
    exact ⟨.exs₁ _ ih.1, fun v ↦ (realize_exs).trans
      ((exists_congr fun x ↦ ih.2 (x :> v)).trans urealize_exs.symm)⟩

/-- An arithmetical family that does not depend on its set is an arithmetical predicate. -/
lemma definable {R : (Fin k → 𝔐.N) → Prop} (h : 𝔐.UDefinable .arith fun _ v ↦ R v) :
    𝔐.Definable .arith R := by
  obtain ⟨φ, hφ, hR⟩ := h
  exact ⟨dropVar φ, (dropVar_spec hφ).1, fun v ↦ (hR ∅ v).trans ((dropVar_spec hφ).2 v).symm⟩

end UDefinable

namespace Definable

variable {k : ℕ}

/-- **Substituting a family of sets** for the set variable of an arithmetical family: if `Θ` is
uniformly arithmetical and membership in `F v` is arithmetical, then so is `Θ (F v)`. -/
theorem comp_family {m : ℕ} {Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop} (hΘ : 𝔐.UDefinable .arith Θ)
    {F : (Fin m → 𝔐.N) → Set 𝔐.N}
    (hF : 𝔐.Definable .arith fun u : Fin (m + 1) → 𝔐.N ↦ u 0 ∈ F fun i ↦ u i.succ)
    {t : Fin k → (Fin m → 𝔐.N) → 𝔐.N} (ht : ∀ i, DefinableFn (t i)) :
    𝔐.Definable .arith fun v ↦ Θ (F v) fun i ↦ t i v :=
  UDefinable.definable (UDefinable.comp_family hΘ (F := fun _ v ↦ F v)
    (UDefinable.of_definable hF) ht)

/-- A universal set quantifier over an arithmetical family is `Π¹ₛ`, for `s ≥ 1`. -/
lemma all_sets {s : ℕ} (hs : 0 < s) {Φ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (h : 𝔐.UDefinable .arith Φ) : 𝔐.Definable (𝚷¹ s) fun v ↦ ∀ Y ∈ 𝔐.sets, Φ Y v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨φ, hφ, hΦ⟩ := h
  exact ⟨∀² φ, IsAnalHier.pi (.arith 𝚺 s hφ), fun v ↦ by simp [Realize, hΦ, URealize]⟩

/-- An existential set quantifier over an arithmetical family is `Σ¹ₛ`, for `s ≥ 1`. -/
lemma exs_sets {s : ℕ} (hs : 0 < s) {Φ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop}
    (h : 𝔐.UDefinable .arith Φ) : 𝔐.Definable (𝚺¹ s) fun v ↦ ∃ Y ∈ 𝔐.sets, Φ Y v := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨φ, hφ, hΦ⟩ := h
  exact ⟨∃² φ, IsAnalHier.sigma (.arith 𝚷 s hφ), fun v ↦ by simp [Realize, hΦ, URealize]⟩

end Definable

end Model

end ReverseMath
