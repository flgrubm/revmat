module

public import ReverseMath.Model.DefinableFn

/-!
# Substituting families of sets

Arithmetical transfinite recursion ([Simpson2009], §V.2) iterates a formula `θ(n, X)` with a free
*set* variable `X`, which is instantiated with different sets. Such a formula is a family
`Θ : Set 𝔐.N → (Fin k → 𝔐.N) → Prop` defined uniformly in `X`
([`Model.UDefinable`](##ReverseMath.Model.UDefinable), the case of one set of
[`Model.DefinableFamily`](##ReverseMath.Model.DefinableFamily)). This file shows that the set
variables of an arithmetical family can be replaced by sets that are themselves defined
arithmetically from the other set variables and the numbers.

```
example {Θ : Set 𝔐.N → 𝔐.N → Prop} (hΘ : 𝔐.UDefinablePred .arith Θ) (hA : A ∈ 𝔐.sets) :
    𝔐.DefinablePred .arith fun n ↦ Θ {m | ⟪n, m⟫ ∈ A} n := by
  rm_definability
```

## Main results

* `DefinableFamily.comp_family`: substituting a family of sets for the set variables of an
  arithmetical family.

## See also

* [`Model.Definable`](##ReverseMath.Model.Definable): definability with parameters, and of
  families.
* [`Model.Analytical`](##ReverseMath.Model.Analytical): the same for `Σ¹ₛ` and `Π¹ₛ` families
  (`DefinableFamily.analHier_comp_sets`).
* [`Meta.Definability`](##ReverseMath.Meta.Definability): the tactic `rm_definability`.

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

variable {𝔐 : Model.{u}}

namespace DefinableFamily

variable {m m' p : ℕ}

/-- An atomic formula `χ` that does not depend on its set variables (`χ'` is the same atom with
`m` set variables), with its number variables read as term functions `e u`, defines a family
whatever sets `G V u` are put in the set variables' place. -/
private lemma eval_family_atom {n : ℕ} {χ : 𝔐.SFormula m' n} {χ' : 𝔐.SFormula m n}
    (hχ' : IsArith χ') (hind : ∀ Z V e, 𝔐.SRealize χ Z e ↔ 𝔐.SRealize χ' V e) {K : ℕ}
    {e : (Fin K → 𝔐.N) → Fin n → 𝔐.N} (he : ∀ i, TermFn fun u ↦ e u i)
    (G : (Fin m → Set 𝔐.N) → (Fin K → 𝔐.N) → Fin m' → Set 𝔐.N) :
    𝔐.DefinableFamily .arith fun V u ↦ 𝔐.SRealize χ (G V u) (e u) := by
  choose w hw using he
  refine ⟨FirstOrder.Rew.subst w ▹ χ', hχ'.rew _, fun V u ↦ ?_⟩
  have he : e u = fun i ↦ termVal (w i) u := funext fun i ↦ hw i u
  change 𝔐.SRealize χ (G V u) (e u) ↔ _
  rw [srealize_subst, he]
  exact hind _ _ _

/-- The atom `t ∈ X` of the `i`-th set variable, with `X` read as the family `F i V (g u)`: it
holds iff `t.val (e u) ∈ F i V (g u)`, which the hypothesis `hF` on `F` makes arithmetical. -/
private lemma eval_family_var {F : Fin m' → (Fin m → Set 𝔐.N) → (Fin p → 𝔐.N) → Set 𝔐.N}
    (hF : ∀ i, 𝔐.DefinableFamily .arith fun V (u : Fin (p + 1) → 𝔐.N) ↦
      u 0 ∈ F i V fun j ↦ u j.succ)
    (i : Fin m') {n : ℕ} (t : Semiterm ℒₒᵣ 𝔐.N n) {K : ℕ} {e : (Fin K → 𝔐.N) → Fin n → 𝔐.N}
    {g : (Fin K → 𝔐.N) → Fin p → 𝔐.N} (he : ∀ i, TermFn fun u ↦ e u i)
    (hg : ∀ j, TermFn fun u ↦ g u j) :
    𝔐.DefinableFamily .arith fun V u ↦ t.val (e u) id ∈ F i V (g u) := by
  have ht : ∀ j, TermFn (((fun u ↦ t.val (e u) id) :> fun j u ↦ g u j) j) :=
    Fin.cases (TermFn.semitermVal t he) hg
  exact ((hF i).comp ht).of_iff fun V u ↦ by simp

/-- Passing under a number quantifier in `eval_family`: the quantified variable becomes the first
of the variables, and `e`, `g` are read at the others. -/
private lemma eval_family_under {F : Fin m' → (Fin m → Set 𝔐.N) → (Fin p → 𝔐.N) → Set 𝔐.N}
    {n : ℕ} {φ : 𝔐.SFormula m' (n + 1)}
    (ih : ∀ {K : ℕ} {e : (Fin K → 𝔐.N) → Fin (n + 1) → 𝔐.N}
      {g : (Fin K → 𝔐.N) → Fin p → 𝔐.N}, (∀ i, TermFn fun u ↦ e u i) →
      (∀ j, TermFn fun u ↦ g u j) →
      𝔐.DefinableFamily .arith fun V u ↦ 𝔐.SRealize φ (fun i ↦ F i V (g u)) (e u))
    {K : ℕ} {e : (Fin K → 𝔐.N) → Fin n → 𝔐.N} {g : (Fin K → 𝔐.N) → Fin p → 𝔐.N}
    (he : ∀ i, TermFn fun u ↦ e u i) (hg : ∀ j, TermFn fun u ↦ g u j) :
    𝔐.DefinableFamily .arith fun V (w : Fin (K + 1) → 𝔐.N) ↦
      𝔐.SRealize φ (fun i ↦ F i V (g fun i ↦ w i.succ)) (w 0 :> e fun i ↦ w i.succ) :=
  ih (K := K + 1) (e := fun w ↦ w 0 :> e fun i ↦ w i.succ) (g := fun w ↦ g fun i ↦ w i.succ)
    (Fin.cases (.var 0) fun i ↦ (he i).tail) fun j ↦ (hg j).tail

/-- A formula `χ` without set quantifiers, with its set variables read as the family
`F i V (g u)` and its number variables as term functions `e u`, defines a family.

By induction on `χ`. An atom that does not mention the set variables is its own rewriting
(`eval_family_atom`). The atom `t ∈ Xᵢ` becomes membership in `F i V (g u)`, which `hF` makes
arithmetical (`eval_family_var`). Connectives and number quantifiers commute with the
substitution (`eval_family_under`). -/
private lemma eval_family {F : Fin m' → (Fin m → Set 𝔐.N) → (Fin p → 𝔐.N) → Set 𝔐.N}
    (hF : ∀ i, 𝔐.DefinableFamily .arith fun V (u : Fin (p + 1) → 𝔐.N) ↦
      u 0 ∈ F i V fun j ↦ u j.succ)
    {n : ℕ} {χ : 𝔐.SFormula m' n} (hχ : IsArith χ) :
    ∀ {K : ℕ} {e : (Fin K → 𝔐.N) → Fin n → 𝔐.N} {g : (Fin K → 𝔐.N) → Fin p → 𝔐.N},
      (∀ i, TermFn fun u ↦ e u i) → (∀ j, TermFn fun u ↦ g u j) →
      𝔐.DefinableFamily .arith fun V u ↦ 𝔐.SRealize χ (fun i ↦ F i V (g u)) (e u) := by
  induction hχ with
  | rel R v =>
    exact fun he _ ↦ eval_family_atom (χ' := .rel R v) (.rel R v) (fun _ _ _ ↦ by simp [SRealize])
      he _
  | nrel R v =>
    exact fun he _ ↦ eval_family_atom (χ' := .nrel R v) (.nrel R v)
      (fun _ _ _ ↦ by simp [SRealize]) he _
  | fvar =>
    rename_i X t
    exact fun he _ ↦ eval_family_atom (χ' := .fvar X t) .fvar (fun _ _ _ ↦ by simp [SRealize]) he _
  | nfvar =>
    rename_i X t
    exact fun he _ ↦ eval_family_atom (χ' := .nfvar X t) .nfvar
      (fun _ _ _ ↦ by simp [SRealize]) he _
  | verum => exact fun _ _ ↦ (const True).of_iff fun _ _ ↦ by simp
  | falsum => exact fun _ _ ↦ (const False).of_iff fun _ _ ↦ by simp
  | bvar =>
    rename_i i t
    exact fun he hg ↦ (eval_family_var hF i t he hg).of_iff fun V u ↦ by simp [termVal]
  | nbvar =>
    rename_i i t
    exact fun he hg ↦
      (arith_not (eval_family_var hF i t he hg)).of_iff fun V u ↦ by simp [termVal]
  | and _ _ _ _ ih₁ ih₂ =>
    exact fun he hg ↦ (arith_and (ih₁ he hg) (ih₂ he hg)).of_iff fun _ _ ↦ srealize_and.symm
  | or _ _ _ _ ih₁ ih₂ =>
    exact fun he hg ↦ (arith_or (ih₁ he hg) (ih₂ he hg)).of_iff fun _ _ ↦ srealize_or.symm
  | all₁ _ _ ih =>
    intro K e g he hg
    exact (arith_all (P' := fun V x u ↦ 𝔐.SRealize _ (fun i ↦ F i V (g u)) (x :> e u))
      (eval_family_under ih he hg)).of_iff fun _ _ ↦ srealize_all.symm
  | exs₁ _ _ ih =>
    intro K e g he hg
    exact (arith_exs (P' := fun V x u ↦ 𝔐.SRealize _ (fun i ↦ F i V (g u)) (x :> e u))
      (eval_family_under ih he hg)).of_iff fun _ _ ↦ srealize_exs.symm

/-- **Substituting a family of sets** for the set variables of an arithmetical family: if `Θ` is
arithmetical and membership in `F i V v` is arithmetical in `V` and `v`, then
`Θ (fun i ↦ F i V v)` is arithmetical in `V` and `v`. For instance, a hierarchy's columns below
`j` (`F Y j = Yʲ`) can be fed to `Θ`. -/
theorem comp_family {n : ℕ} {Θ : (Fin m' → Set 𝔐.N) → (Fin n → 𝔐.N) → Prop}
    (hΘ : 𝔐.DefinableFamily .arith Θ) {F : Fin m' → (Fin m → Set 𝔐.N) → (Fin p → 𝔐.N) → Set 𝔐.N}
    (hF : ∀ i, 𝔐.DefinableFamily .arith fun V (u : Fin (p + 1) → 𝔐.N) ↦
      u 0 ∈ F i V fun j ↦ u j.succ)
    {t : Fin n → (Fin p → 𝔐.N) → 𝔐.N} (ht : ∀ i, DefinableFn (t i)) :
    𝔐.DefinableFamily .arith fun V v ↦ Θ (fun i ↦ F i V v) fun i ↦ t i v := by
  obtain ⟨φ, hφ, hΘφ⟩ := hΘ
  have h := eval_family hF hφ (e := fun (u : Fin (n + p) → 𝔐.N) i ↦ u (Fin.castAdd p i))
    (g := fun u j ↦ u (Fin.natAdd n j)) (fun i ↦ .var _) fun j ↦ .var _
  have hs : ∀ i, DefinableFn (Fin.append t (fun j (v : Fin p → 𝔐.N) ↦ v j) i) :=
    Fin.addCases (fun i ↦ by simpa using ht i) fun j ↦ by simpa using DefinableFn.var j
  exact (arith_compFn h hs).of_iff fun V v ↦ by simp [hΘφ]

end DefinableFamily

end Model

end ReverseMath
