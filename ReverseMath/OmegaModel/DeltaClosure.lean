module

public import ReverseMath.OmegaModel.Basic
public import ReverseMath.Principles.Trees
public import ReverseMath.Syntax.Countable

/-!
# The `Δ⁰₁` closure of a family of sets

`deltaClosure 𝓐` is the family of sets `Δ⁰₁`-definable in the standard model `ℕ` with parameters
from `𝓐`: the sets computable from finitely many members of `𝓐`, described logically rather than
through oracle machines. It is the least ω-model of [`RCA₀`](##ReverseMath.RCA₀) containing `𝓐`
(only the closure properties are proved here).

## Main definitions

* `Model.deltaClosure`: the `Δ⁰₁` closure of a family of sets.
* `EvalPN`: evaluation of a formula without set quantifiers, with separate readings of the
  positive and negative set atoms.
* `mapSets`: renaming of set variables.

## Main results

* `Model.deltaClosure_rca₀`: `deltaClosure 𝓐` is an ω-model of `RCA₀`.
* `Model.deltaClosure_subset`: `𝓐 ⊆ deltaClosure 𝓑 → deltaClosure 𝓐 ⊆ deltaClosure 𝓑`.
* `Model.deltaClosure_iUnion`: the `Δ⁰₁` closure of an increasing union is the union of the
  closures, since a formula mentions finitely many parameters.
* `Model.countable_deltaClosure`: the closure of a countable family is countable.

## Implementation notes

Constructions of ω-models by adding sets one at a time, such as the ω-model of `WKL₀` built in
[`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal), take `Δ⁰₁` closures.

### Split evaluation (`EvalPN`)

The workhorse is `EvalPN P N f φ e`: the formula `φ`, without set quantifiers, evaluated with its
positive set atoms `t ∈ X` read as `P X t` and its negative ones `t ∉ X` as `N X t`. When `N X` is
the complement of `P X` this is ordinary evaluation (`evalPN_iff_eval`); otherwise it is a
three-valued reading, monotone in `P` and `N` (`EvalPN.mono`). Two facts make it useful:

* if `P X` and `N X` are `Σ⁰₁`-definable relations in an extra variable `σ`, then so is
  `EvalPN (P · σ) (N · σ) φ` for `Σ⁰₁` formulas `φ` (`definable_evalPN`). This substitutes
  definitions for set parameters, uniformly in `σ`;
* `Σ⁰₁` formulas are compact: if `EvalPN P N φ` holds and `P`, `N` are increasing unions of
  `Pₘ`, `Nₘ`, then `EvalPN Pₘ Nₘ φ` holds for some `m` (`EvalPN.exists_of_iUnion`). Reading a
  set through its finite initial segments, this is the use principle.

## See also

* [`OmegaModel.ConeAvoidance`](##ReverseMath.OmegaModel.ConeAvoidance): uses `EvalPN` for the
  forcing relation.
* [`OmegaModel.Computable`](##ReverseMath.OmegaModel.Computable): `REC`, the ω-model of the
  computable sets.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-! ## Split evaluation -/

section EvalPN

variable {L : Language} {M : Type*} [FirstOrder.Tarski.Structure L M] {Ξ Ξ' ξ : Type*}

/-- Evaluation of a formula in which positive set atoms `t ∈ X` are read as `P X t` and negative
ones `t ∉ X` as `N X t`. Bound set variables and set quantifiers, which the formulas it is used
for do not contain, are read as false. -/
def EvalPN (P N : Ξ → M → Prop) (f : ξ → M) :
    {K n : ℕ} → SecondOrder.Semiformula L Ξ ξ K n → (Fin n → M) → Prop
  | _, _, .rel R v, e => FirstOrder.Tarski.Structure.rel R (Semiterm.val e f ∘ v)
  | _, _, .nrel R v, e => ¬FirstOrder.Tarski.Structure.rel R (Semiterm.val e f ∘ v)
  | _, _, .bvar _ _, _ => False
  | _, _, .nbvar _ _, _ => False
  | _, _, .fvar X t, e => P X (t.val e f)
  | _, _, .nfvar X t, e => N X (t.val e f)
  | _, _, .verum, _ => True
  | _, _, .falsum, _ => False
  | _, _, .and φ ψ, e => EvalPN P N f φ e ∧ EvalPN P N f ψ e
  | _, _, .or φ ψ, e => EvalPN P N f φ e ∨ EvalPN P N f ψ e
  | _, _, .all₁ φ, e => ∀ x, EvalPN P N f φ (x :> e)
  | _, _, .exs₁ φ, e => ∃ x, EvalPN P N f φ (x :> e)
  | _, _, .all₂ _, _ => False
  | _, _, .exs₂ _, _ => False

variable {P N : Ξ → M → Prop} {f : ξ → M} {K n : ℕ}

/-- `EvalPN` of a conjunction is the conjunction of the readings. -/
@[simp] lemma evalPN_and {φ ψ : SecondOrder.Semiformula L Ξ ξ K n} {e : Fin n → M} :
    EvalPN P N f (φ ⋏ ψ) e ↔ EvalPN P N f φ e ∧ EvalPN P N f ψ e := Iff.rfl

/-- `EvalPN` of a disjunction is the disjunction of the readings. -/
@[simp] lemma evalPN_or {φ ψ : SecondOrder.Semiformula L Ξ ξ K n} {e : Fin n → M} :
    EvalPN P N f (φ ⋎ ψ) e ↔ EvalPN P N f φ e ∨ EvalPN P N f ψ e := Iff.rfl

/-- `EvalPN` of a universal number quantifier quantifies over all numbers. -/
@[simp] lemma evalPN_all {φ : SecondOrder.Semiformula L Ξ ξ K (n + 1)} {e : Fin n → M} :
    EvalPN P N f (∀¹ φ) e ↔ ∀ x, EvalPN P N f φ (x :> e) := Iff.rfl

/-- `EvalPN` of an existential number quantifier quantifies over all numbers. -/
@[simp] lemma evalPN_exs {φ : SecondOrder.Semiformula L Ξ ξ K (n + 1)} {e : Fin n → M} :
    EvalPN P N f (∃¹ φ) e ↔ ∃ x, EvalPN P N f φ (x :> e) := Iff.rfl

/-- `EvalPN` is monotone in the readings of the atoms. -/
lemma EvalPN.mono {P' N' : Ξ → M → Prop} (hP : ∀ X x, P X x → P' X x)
    (hN : ∀ X x, N X x → N' X x) {φ : SecondOrder.Semiformula L Ξ ξ K n} {e : Fin n → M}
    (h : EvalPN P N f φ e) : EvalPN P' N' f φ e := by
  induction φ with
  | rel | nrel | bvar | nbvar | verum | falsum | all₂ | exs₂ => exact h
  | fvar X t => exact hP X _ h
  | nfvar X t => exact hN X _ h
  | and φ ψ ihφ ihψ => exact ⟨ihφ h.1, ihψ h.2⟩
  | or φ ψ ihφ ihψ => exact h.imp ihφ ihψ
  | all₁ φ ih => exact fun x ↦ ih (h x)
  | exs₁ φ ih => exact h.imp fun x ↦ ih

/-- When `N X` is the complement of `P X`, split evaluation is ordinary evaluation.

Proof: induction on the formula without set quantifiers. The atoms `t ∈ X` and `t ∉ X` are read
by `P` and `N`, which agree with membership and non-membership. -/
lemma evalPN_iff_eval {𝓢 : Set (Set M)} {F : Ξ → Set M} (hP : ∀ X x, P X x ↔ x ∈ F X)
    (hN : ∀ X x, N X x ↔ x ∉ F X) {φ : SecondOrder.Semiformula L Ξ ξ 0 n}
    (hφ : φ.IsSecondOrderQuantifierFree) (e : Fin n → M) :
    EvalPN P N f φ e ↔ φ.Eval 𝓢 F f ![] e := by
  induction hφ with
  | rel R v => exact Iff.rfl
  | nrel R v => exact Iff.rfl
  | @bvar _ X t => exact X.elim0
  | @nbvar _ X t => exact X.elim0
  | @fvar _ X t => simpa [EvalPN] using hP X _
  | @nfvar _ X t => simpa [EvalPN] using hN X _
  | verum => simp [EvalPN]
  | falsum => simp [EvalPN]
  | and φ ψ _ _ ihφ ihψ => simp [ihφ, ihψ]
  | or φ ψ _ _ ihφ ihψ => simp [ihφ, ihψ]
  | all₁ φ _ ih => simp [ih]
  | exs₁ φ _ ih => simp [ih]

/-- Renaming the free set variables of a formula. -/
def mapSets (g : Ξ → Ξ') : {K n : ℕ} → SecondOrder.Semiformula L Ξ ξ K n →
    SecondOrder.Semiformula L Ξ' ξ K n
  | _, _, .rel R v => .rel R v
  | _, _, .nrel R v => .nrel R v
  | _, _, .bvar X t => .bvar X t
  | _, _, .nbvar X t => .nbvar X t
  | _, _, .fvar X t => .fvar (g X) t
  | _, _, .nfvar X t => .nfvar (g X) t
  | _, _, .verum => .verum
  | _, _, .falsum => .falsum
  | _, _, .and φ ψ => .and (mapSets g φ) (mapSets g ψ)
  | _, _, .or φ ψ => .or (mapSets g φ) (mapSets g ψ)
  | _, _, .all₁ φ => .all₁ (mapSets g φ)
  | _, _, .exs₁ φ => .exs₁ (mapSets g φ)
  | _, _, .all₂ φ => .all₂ (mapSets g φ)
  | _, _, .exs₂ φ => .exs₂ (mapSets g φ)

/-- Renaming set variables by `g` precomposes the readings `P`, `N` with `g`. -/
@[simp] lemma evalPN_mapSets (g : Ξ → Ξ') {P N : Ξ' → M → Prop}
    (φ : SecondOrder.Semiformula L Ξ ξ K n) (e : Fin n → M) :
    EvalPN P N f (mapSets g φ) e ↔ EvalPN (fun X ↦ P (g X)) (fun X ↦ N (g X)) f φ e := by
  induction φ with
  | rel | nrel | bvar | nbvar | fvar | nfvar | verum | falsum | all₂ | exs₂ => exact Iff.rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ e) (ihψ e)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ e) (ihψ e)
  | all₁ φ ih => exact forall_congr' fun x ↦ ih _
  | exs₁ φ ih => exact exists_congr fun x ↦ ih _

end EvalPN

section MapSets

variable {Ξ Ξ' ξ : Type*} {g : Ξ → Ξ'} {K n : ℕ}

/-- Renaming set variables preserves bounded formulas. -/
lemma IsBounded.mapSets {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ K n} (h : IsBounded φ) :
    IsBounded (mapSets g φ) := by
  induction h with
  | verum => exact .verum
  | falsum => exact .falsum
  | rel R v => exact .rel R v
  | nrel R v => exact .nrel R v
  | bvar X t => exact .bvar X t
  | nbvar X t => exact .nbvar X t
  | fvar X t => exact .fvar (g X) t
  | nfvar X t => exact .nfvar (g X) t
  | and _ _ ih₁ ih₂ => exact .and ih₁ ih₂
  | or _ _ ih₁ ih₂ => exact .or ih₁ ih₂
  | ball ht _ ih => exact .ball ht ih
  | bexs ht _ ih => exact .bexs ht ih

/-- Renaming set variables preserves the levels of the arithmetical hierarchy. -/
lemma IsArithHier.mapSets {Γ : Polarity} {s : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ K n}
    (h : IsArithHier Γ s φ) : IsArithHier Γ s (mapSets g φ) := by
  induction h with
  | bounded Γ s h => exact .bounded Γ s h.mapSets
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

end MapSets

/-! ## Bounded quantifiers and compactness -/

section Compactness

variable {Ξ ξ : Type*} {P N : Ξ → ℕ → Prop} {f : ξ → ℕ} {K n : ℕ}

/-- `EvalPN` of a bounded universal quantifier `∀ x < t, φ` bounds the quantifier. -/
lemma evalPN_ball {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ K (n + 1)} {t : Semiterm ℒₒᵣ ξ (n + 1)}
    {e : Fin n → ℕ} :
    EvalPN P N f (∀¹[ltFormula #0 t] φ) e ↔ ∀ x, x < t.val (x :> e) f → EvalPN P N f φ (x :> e) :=
  forall_congr' fun _ ↦ imp_iff_not_or.symm

/-- `EvalPN` of a bounded existential quantifier `∃ x < t, φ` bounds the quantifier. -/
lemma evalPN_bexs {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ K (n + 1)} {t : Semiterm ℒₒᵣ ξ (n + 1)}
    {e : Fin n → ℕ} :
    EvalPN P N f (∃¹[ltFormula #0 t] φ) e ↔ ∃ x, x < t.val (x :> e) f ∧ EvalPN P N f φ (x :> e) :=
  Iff.rfl

variable {Pm Nm : ℕ → Ξ → ℕ → Prop} (hPm : ∀ m m', m ≤ m' → ∀ X x, Pm m X x → Pm m' X x)
  (hNm : ∀ m m', m ≤ m' → ∀ X x, Nm m X x → Nm m' X x)
  (hP : ∀ X x, P X x → ∃ m, Pm m X x) (hN : ∀ X x, N X x → ∃ m, Nm m X x)
include hPm hNm hP hN

omit hP hN in
private lemma EvalPN.exists_of_iUnion_and {φ ψ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ 0 n}
    {e : Fin n → ℕ} (h₁ : ∃ m, EvalPN (Pm m) (Nm m) f φ e)
    (h₂ : ∃ m, EvalPN (Pm m) (Nm m) f ψ e) : ∃ m, EvalPN (Pm m) (Nm m) f (φ ⋏ ψ) e := by
  obtain ⟨m₁, h₁⟩ := h₁
  obtain ⟨m₂, h₂⟩ := h₂
  exact ⟨max m₁ m₂, h₁.mono (hPm _ _ (le_max_left _ _)) (hNm _ _ (le_max_left _ _)),
    h₂.mono (hPm _ _ (le_max_right _ _)) (hNm _ _ (le_max_right _ _))⟩

omit hP hN in
private lemma EvalPN.exists_of_iUnion_ball {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ 0 (n + 1)}
    {t : Semiterm ℒₒᵣ ξ (n + 1)} (ht : t.Positive) {e : Fin n → ℕ}
    (ih : ∀ x, EvalPN P N f φ (x :> e) → ∃ m, EvalPN (Pm m) (Nm m) f φ (x :> e))
    (h : EvalPN P N f (∀¹[ltFormula #0 t] φ) e) :
    ∃ m, EvalPN (Pm m) (Nm m) f (∀¹[ltFormula #0 t] φ) e := by
  obtain ⟨t, rfl⟩ := Rew.positive_iff.1 ht
  rw [evalPN_ball] at h
  simp only [Semiterm.val_bShift] at h
  obtain ⟨m, hm⟩ := exists_forall_lt_of_monotone
    (Q := fun x m ↦ EvalPN (Pm m) (Nm m) f φ (x :> e))
    (fun x m m' hmm h ↦ EvalPN.mono (hPm m m' hmm) (hNm m m' hmm) h) _ fun x hx ↦ ih x (h x hx)
  exact ⟨m, evalPN_ball.2 fun x hx ↦ hm x (by simpa using hx)⟩

/-- Compactness for bounded formulas: the case of `EvalPN.exists_of_iUnion` without unbounded
quantifiers.

Proof: induction on boundedness. A conjunction takes the larger of the two stages; a disjunction
the stage of a true disjunct; a bounded `∀` has finitely many instances, hence one stage for all;
a bounded `∃` takes the stage of a witness; an atom `t ∈ X` is true at some stage by assumption. -/
private lemma EvalPN.exists_of_iUnion_bounded {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ 0 n}
    (hφ : IsBounded φ) {e : Fin n → ℕ} (h : EvalPN P N f φ e) :
    ∃ m, EvalPN (Pm m) (Nm m) f φ e := by
  induction hφ with
  | verum => exact ⟨0, trivial⟩
  | falsum => exact h.elim
  | rel R v => exact ⟨0, h⟩
  | nrel R v => exact ⟨0, h⟩
  | bvar X t => exact X.elim0
  | nbvar X t => exact X.elim0
  | fvar X t => exact hP X _ h
  | nfvar X t => exact hN X _ h
  | and _ _ ih₁ ih₂ => exact EvalPN.exists_of_iUnion_and hPm hNm (ih₁ h.1) (ih₂ h.2)
  | or _ _ ih₁ ih₂ =>
    rcases h with h | h
    · exact (ih₁ h).imp fun _ ↦ Or.inl
    · exact (ih₂ h).imp fun _ ↦ Or.inr
  | ball ht _ ih => exact EvalPN.exists_of_iUnion_ball hPm hNm ht (fun _ ↦ ih) h
  | bexs ht _ ih =>
    obtain ⟨x, hx, h⟩ := h
    exact (ih h).imp fun _ h ↦ ⟨x, hx, h⟩

/-- **Compactness of `Σ⁰₁` formulas.** If the readings `P`, `N` of the set atoms are the
increasing unions of `Pₘ`, `Nₘ`, a `Σ⁰₁` formula true under `P`, `N` is already true under some
`Pₘ`, `Nₘ`. Read for the initial segments of a set, this is the use principle.

Proof: induction on the formula, as for the bounded case, with the witness of a leading `∃` fixed
and the stage found for its body. -/
theorem EvalPN.exists_of_iUnion {Γ : Polarity} {s : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ξ 0 n}
    (hφ : IsArithHier Γ s φ) (hs : s = 0 ∨ Γ = 𝚺 ∧ s = 1) {e : Fin n → ℕ}
    (h : EvalPN P N f φ e) : ∃ m, EvalPN (Pm m) (Nm m) f φ e := by
  induction hφ with
  | bounded _ _ h' => exact EvalPN.exists_of_iUnion_bounded hPm hNm hP hN h' h
  | and _ _ ih₁ ih₂ =>
    exact EvalPN.exists_of_iUnion_and hPm hNm (ih₁ hs h.1) (ih₂ hs h.2)
  | or _ _ ih₁ ih₂ =>
    rcases h with h | h
    · exact (ih₁ hs h).imp fun _ ↦ Or.inl
    · exact (ih₂ hs h).imp fun _ ↦ Or.inr
  | ball ht _ ih => exact EvalPN.exists_of_iUnion_ball hPm hNm ht (fun _ ↦ ih hs) h
  | bexs ht _ ih =>
    obtain ⟨x, hx, h⟩ := h
    exact (ih hs h).imp fun _ h ↦ ⟨x, hx, h⟩
  | exs _ ih =>
    obtain ⟨x, h⟩ := h
    exact (ih hs h).imp fun _ h ↦ ⟨x, h⟩
  | sigma _ ih =>
    obtain ⟨x, h⟩ := h
    exact (ih (.inl (by simpa using hs)) h).imp fun _ h ↦ ⟨x, h⟩
  | all | pi | dummy_sigma | dummy_pi => simp at hs

end Compactness

/-! ## Substituting definitions for set parameters -/

section Substitution

namespace Model

variable {𝓑 : Set (Set ℕ)} {Ξ : Type*} {P N : Ξ → ℕ → ℕ → Prop}

/-- The relation that `φ` defines when its set atoms are read through `P` and `N` at
`σ = u (Fin.last n)`, at the other variables of `u`. -/
private abbrev SubstRel (P N : Ξ → ℕ → ℕ → Prop) {n : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ℕ 0 n)
    (u : Fin (n + 1) → ℕ) : Prop :=
  EvalPN (fun X ↦ P X (u (Fin.last n))) (fun X ↦ N X (u (Fin.last n))) id φ (Fin.init u)

private lemma cons_init_tail {n : ℕ} (w : Fin (n + 2) → ℕ) :
    (w 0 :> Fin.init fun i ↦ w i.succ) = Fin.init w := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => simp [Fin.init]

/-- The relation of `φ` at `x :> u` in the form the quantifier lemmas of `Definable` take. -/
private lemma substRel_cons {n : ℕ} (φ : SecondOrder.Semiformula ℒₒᵣ Ξ ℕ 0 (n + 1))
    (w : Fin (n + 2) → ℕ) :
    EvalPN (fun X ↦ P X ((fun i ↦ w i.succ) (Fin.last n)))
        (fun X ↦ N X ((fun i ↦ w i.succ) (Fin.last n))) id φ
        (w 0 :> Fin.init fun i ↦ w i.succ) ↔ SubstRel P N φ w := by
  rw [cons_init_tail]
  dsimp only
  rw [Fin.succ_last]

private lemma init_eq_comp {n : ℕ} (u : Fin (n + 1) → ℕ) :
    Fin.init u = fun i ↦ u i.castSucc := rfl

section Rel

variable (hP : ∀ X, (omega 𝓑).DefinableRel (𝚺⁰ 1) (P X))
  (hN : ∀ X, (omega 𝓑).DefinableRel (𝚺⁰ 1) (N X))
include hP hN

omit hN in
private lemma definable_substRel_fvar {n : ℕ} (X : Ξ) (t : Semiterm ℒₒᵣ ℕ n) :
    (omega 𝓑).Definable (𝚺⁰ 1) (SubstRel P N (.fvar X t)) := by
  have ht : (omega 𝓑).TermFn fun u : Fin (n + 1) → ℕ ↦ t.val (Fin.init u) id :=
    Model.TermFn.semitermVal (𝔐 := omega 𝓑) t (e := fun u ↦ Fin.init u) fun i ↦ .var i.castSucc
  exact ((hP X).comp (t := ![fun u ↦ u (Fin.last n), fun u ↦ t.val (Fin.init u) id])
    fun | 0 => .var _ | 1 => ht).of_iff fun u ↦ Iff.rfl

omit hP in
private lemma definable_substRel_nfvar {n : ℕ} (X : Ξ) (t : Semiterm ℒₒᵣ ℕ n) :
    (omega 𝓑).Definable (𝚺⁰ 1) (SubstRel P N (.nfvar X t)) := by
  have ht : (omega 𝓑).TermFn fun u : Fin (n + 1) → ℕ ↦ t.val (Fin.init u) id :=
    Model.TermFn.semitermVal (𝔐 := omega 𝓑) t (e := fun u ↦ Fin.init u) fun i ↦ .var i.castSucc
  exact ((hN X).comp (t := ![fun u ↦ u (Fin.last n), fun u ↦ t.val (Fin.init u) id])
    fun | 0 => .var _ | 1 => ht).of_iff fun u ↦ Iff.rfl

omit hP hN in
private lemma definable_substRel_rel {n k : ℕ} (R : (ℒₒᵣ).Rel k) (v : Fin k → Semiterm ℒₒᵣ ℕ n) :
    (omega 𝓑).Definable (𝚺⁰ 1) (SubstRel P N (.rel R v)) := by
  refine ⟨.rel R fun i ↦ Rew.subst (fun j ↦ #j.castSucc) (v i), .bounded _ _ (.rel _ _),
    fun u ↦ Iff.of_eq ?_⟩
  simp only [SubstRel, EvalPN, Realize, SRealize, SecondOrder.Semiformula.eval_rel]
  congr 1
  funext i
  simp [Semiterm.val_substs, Function.comp_def, init_eq_comp]

omit hP hN in
private lemma definable_substRel_nrel {n k : ℕ} (R : (ℒₒᵣ).Rel k) (v : Fin k → Semiterm ℒₒᵣ ℕ n) :
    (omega 𝓑).Definable (𝚺⁰ 1) (SubstRel P N (.nrel R v)) := by
  refine ⟨.nrel R fun i ↦ Rew.subst (fun j ↦ #j.castSucc) (v i), .bounded _ _ (.nrel _ _),
    fun u ↦ Iff.of_eq ?_⟩
  simp only [SubstRel, EvalPN, Realize, SRealize, SecondOrder.Semiformula.eval_nrel]
  congr 2
  funext i
  simp [Semiterm.val_substs, Function.comp_def, init_eq_comp]

omit hP hN in
private lemma definable_substRel_ball {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ℕ 0 (n + 1)}
    {t : Semiterm ℒₒᵣ ℕ (n + 1)} (ht : t.Positive)
    (ih : (omega 𝓑).Definable (𝚺⁰ 1) (SubstRel P N φ)) :
    (omega 𝓑).Definable (𝚺⁰ 1) (SubstRel P N (∀¹[ltFormula #0 t] φ)) := by
  obtain ⟨t, rfl⟩ := Rew.positive_iff.1 ht
  refine (Definable.ball (Model.TermFn.semitermVal t fun i ↦ .var i.castSucc)
    (P' := fun x u ↦ EvalPN (fun X ↦ P X (u (Fin.last n))) (fun X ↦ N X (u (Fin.last n))) id φ
      (x :> Fin.init u)) (ih.of_iff fun w ↦ (substRel_cons φ w).symm)).of_iff fun u ↦ ?_
  simp only [SubstRel, evalPN_ball, Semiterm.val_bShift]
  rfl

omit hP hN in
private lemma definable_substRel_bexs {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ℕ 0 (n + 1)}
    {t : Semiterm ℒₒᵣ ℕ (n + 1)} (ht : t.Positive)
    (ih : (omega 𝓑).Definable (𝚺⁰ 1) (SubstRel P N φ)) :
    (omega 𝓑).Definable (𝚺⁰ 1) (SubstRel P N (∃¹[ltFormula #0 t] φ)) := by
  obtain ⟨t, rfl⟩ := Rew.positive_iff.1 ht
  refine (Definable.bexs (Model.TermFn.semitermVal t fun i ↦ .var i.castSucc)
    (P' := fun x u ↦ EvalPN (fun X ↦ P X (u (Fin.last n))) (fun X ↦ N X (u (Fin.last n))) id φ
      (x :> Fin.init u)) (ih.of_iff fun w ↦ (substRel_cons φ w).symm)).of_iff fun u ↦ ?_
  simp only [SubstRel, evalPN_bexs, Semiterm.val_bShift]
  rfl

omit hP hN in
private lemma definable_substRel_exs {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ℕ 0 (n + 1)}
    (ih : (omega 𝓑).Definable (𝚺⁰ 1) (SubstRel P N φ)) :
    (omega 𝓑).Definable (𝚺⁰ 1) (SubstRel P N (∃¹ φ)) :=
  (Definable.exs Nat.one_pos
    (P' := fun x u ↦ EvalPN (fun X ↦ P X (u (Fin.last n))) (fun X ↦ N X (u (Fin.last n))) id φ
      (x :> Fin.init u)) (ih.of_iff fun w ↦ (substRel_cons φ w).symm)).of_iff fun _ ↦ Iff.rfl

private lemma definable_substRel_bounded {n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ℕ 0 n}
    (hφ : IsBounded φ) : (omega 𝓑).Definable (𝚺⁰ 1) (SubstRel P N φ) := by
  induction hφ with
  | verum => exact Definable.const_true.of_iff fun _ ↦ Iff.rfl
  | falsum => exact Definable.const_false.of_iff fun _ ↦ Iff.rfl
  | rel R v => exact definable_substRel_rel R v
  | nrel R v => exact definable_substRel_nrel R v
  | bvar X t => exact X.elim0
  | nbvar X t => exact X.elim0
  | fvar X t => exact definable_substRel_fvar hP X t
  | nfvar X t => exact definable_substRel_nfvar hN X t
  | and _ _ ih₁ ih₂ => exact (ih₁.and ih₂).of_iff fun _ ↦ Iff.rfl
  | or _ _ ih₁ ih₂ => exact (ih₁.or ih₂).of_iff fun _ ↦ Iff.rfl
  | ball ht _ ih => exact definable_substRel_ball ht ih
  | bexs ht _ ih => exact definable_substRel_bexs ht ih

/-- **Substitution of definitions for set parameters.** If the readings `P X σ`, `N X σ` of the
positive and negative atoms of each set parameter `X` are `Σ⁰₁`-definable relations of `σ` and
the argument, then a `Σ⁰₁` formula `φ`, read through them, defines a `Σ⁰₁` relation of its own
variables and `σ` (the last variable). -/
theorem definable_evalPN {Γ : Polarity} {s n : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ℕ 0 n}
    (hφ : IsArithHier Γ s φ) (hs : s = 0 ∨ Γ = 𝚺 ∧ s = 1) :
    (omega 𝓑).Definable (𝚺⁰ 1) fun u : Fin (n + 1) → ℕ ↦
      EvalPN (fun X ↦ P X (u (Fin.last n))) (fun X ↦ N X (u (Fin.last n))) id φ (Fin.init u) := by
  induction hφ with
  | bounded _ _ h => exact definable_substRel_bounded hP hN h
  | and _ _ ih₁ ih₂ => exact ((ih₁ hs).and (ih₂ hs)).of_iff fun _ ↦ Iff.rfl
  | or _ _ ih₁ ih₂ => exact ((ih₁ hs).or (ih₂ hs)).of_iff fun _ ↦ Iff.rfl
  | ball ht _ ih => exact definable_substRel_ball ht (ih hs)
  | bexs ht _ ih => exact definable_substRel_bexs ht (ih hs)
  | exs _ ih => exact definable_substRel_exs (ih hs)
  | sigma _ ih => exact definable_substRel_exs (ih (.inl (by simpa using hs)))
  | all | pi | dummy_sigma | dummy_pi => simp at hs

end Rel

/-- `definable_evalPN` without the extra variable. -/
theorem definable_evalPN₀ {P N : Ξ → ℕ → Prop} (hP : ∀ X, (omega 𝓑).DefinablePred (𝚺⁰ 1) (P X))
    (hN : ∀ X, (omega 𝓑).DefinablePred (𝚺⁰ 1) (N X)) {Γ : Polarity} {s n : ℕ}
    {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ℕ 0 n} (hφ : IsArithHier Γ s φ)
    (hs : s = 0 ∨ Γ = 𝚺 ∧ s = 1) :
    (omega 𝓑).Definable (𝚺⁰ 1) fun v : Fin n → ℕ ↦ EvalPN P N id φ v := by
  have h := definable_evalPN (P := fun X _ ↦ P X) (N := fun X _ ↦ N X)
    (fun X ↦ (hP X).comp_var ![1]) (fun X ↦ (hN X).comp_var ![1]) hφ hs
  have ht : ∀ i : Fin (n + 1), (omega 𝓑).TermFn fun v : Fin n → ℕ ↦
      Fin.snoc (α := fun _ ↦ ℕ) v 0 i := fun i ↦ by
    cases i using Fin.lastCases with
    | last => exact ⟨‘0’, fun v ↦ by simp⟩
    | cast j => exact ⟨#j, fun v ↦ by simp⟩
  exact (h.comp ht).of_iff fun v ↦ by simp

/-- `definable_evalPN` for a formula with one free number variable: the relation of `n` and `σ`. -/
theorem definable_evalPN₁ {Γ : Polarity} {s : ℕ} {φ : SecondOrder.Semiformula ℒₒᵣ Ξ ℕ 0 1}
    (hP : ∀ X, (omega 𝓑).DefinableRel (𝚺⁰ 1) (P X))
    (hN : ∀ X, (omega 𝓑).DefinableRel (𝚺⁰ 1) (N X)) (hφ : IsArithHier Γ s φ)
    (hs : s = 0 ∨ Γ = 𝚺 ∧ s = 1) :
    (omega 𝓑).DefinableRel (𝚺⁰ 1) fun n σ ↦ EvalPN (P · σ) (N · σ) id φ ![n] :=
  (definable_evalPN hP hN hφ hs).of_iff fun u ↦ by
    have : Fin.init u = ![u 0] := funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl
    rw [this]
    rfl

end Model

end Substitution

/-! ## The `Δ⁰₁` closure -/

section Support

variable {L : Language} {M : Type*} [FirstOrder.Tarski.Structure L M] {Ξ ξ : Type*} {f : ξ → M}

/-- A formula mentions only finitely many set parameters: its split evaluation depends on the
readings of finitely many of them.

Proof: induction on the formula; a formula mentions finitely many set variables. -/
lemma EvalPN.exists_finite_support {K n : ℕ} (φ : SecondOrder.Semiformula L Ξ ξ K n) :
    ∃ S : Set Ξ, S.Finite ∧ ∀ P N P' N' : Ξ → M → Prop, (∀ X ∈ S, P X = P' X ∧ N X = N' X) →
      ∀ e, EvalPN P N f φ e ↔ EvalPN P' N' f φ e := by
  induction φ with
  | rel | nrel | bvar | nbvar | verum | falsum | all₂ | exs₂ =>
    exact ⟨∅, Set.finite_empty, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  | fvar X t =>
    exact ⟨{X}, Set.finite_singleton X, fun P N P' N' h e ↦ by
      change P X _ ↔ P' X _
      rw [(h X rfl).1]⟩
  | nfvar X t =>
    exact ⟨{X}, Set.finite_singleton X, fun P N P' N' h e ↦ by
      change N X _ ↔ N' X _
      rw [(h X rfl).2]⟩
  | and φ ψ ihφ ihψ =>
    obtain ⟨S, hS, hφ⟩ := ihφ
    obtain ⟨T, hT, hψ⟩ := ihψ
    exact ⟨S ∪ T, hS.union hT, fun P N P' N' h e ↦ and_congr
      (hφ P N P' N' (fun X hX ↦ h X (.inl hX)) e) (hψ P N P' N' (fun X hX ↦ h X (.inr hX)) e)⟩
  | or φ ψ ihφ ihψ =>
    obtain ⟨S, hS, hφ⟩ := ihφ
    obtain ⟨T, hT, hψ⟩ := ihψ
    exact ⟨S ∪ T, hS.union hT, fun P N P' N' h e ↦ or_congr
      (hφ P N P' N' (fun X hX ↦ h X (.inl hX)) e) (hψ P N P' N' (fun X hX ↦ h X (.inr hX)) e)⟩
  | all₁ φ ih =>
    obtain ⟨S, hS, hφ⟩ := ih
    exact ⟨S, hS, fun P N P' N' h e ↦ forall_congr' fun x ↦ hφ P N P' N' h _⟩
  | exs₁ φ ih =>
    obtain ⟨S, hS, hφ⟩ := ih
    exact ⟨S, hS, fun P N P' N' h e ↦ exists_congr fun x ↦ hφ P N P' N' h _⟩

end Support

namespace Model

/-- The `Δ⁰₁` closure of `𝓐`: the sets `Δ⁰₁`-definable in `ℕ` with parameters from `𝓐`. -/
def deltaClosure (𝓐 : Set (Set ℕ)) : Set (Set ℕ) :=
  {X | (omega 𝓐).DeltaDefinablePred 1 (· ∈ X)}

variable {𝓐 𝓑 : Set (Set ℕ)}

/-- Truth of a formula with parameters from an ω-model is split evaluation with the atoms read
as membership and non-membership. -/
lemma realize_iff_evalPN {k : ℕ} {φ : (omega 𝓐).Formula k} (hφ : IsArith φ) (v : Fin k → ℕ) :
    (omega 𝓐).Realize φ v ↔ EvalPN (fun X x ↦ x ∈ X.1) (fun X x ↦ x ∉ X.1) id φ v :=
  (evalPN_iff_eval (fun _ _ ↦ Iff.rfl) (fun _ _ ↦ Iff.rfl) hφ v).symm

/-- A `Σ⁰₁` definition with parameters that are `Δ⁰₁` in `𝓑` turns into one with parameters
from `𝓑`. -/
theorem Definable.sigma01_of_subset (h : 𝓐 ⊆ deltaClosure 𝓑) {k : ℕ}
    {R : (Fin k → ℕ) → Prop} (hR : (omega 𝓐).Definable (𝚺⁰ 1) R) :
    (omega 𝓑).Definable (𝚺⁰ 1) R := by
  obtain ⟨φ, hφ, hRφ⟩ := hR
  refine (definable_evalPN₀ (P := fun X x ↦ x ∈ X.1) (N := fun X x ↦ x ∉ X.1)
    (fun X ↦ (h X.2).1) (fun X ↦ Definable.not_sigma (h X.2).2) hφ (.inr ⟨rfl, rfl⟩)).of_iff
    fun v ↦ ?_
  rw [hRφ, realize_iff_evalPN (IsArithHier.isArith hφ)]

/-- `Definable.sigma01_of_subset` for `Π⁰₁` definitions. -/
theorem Definable.pi01_of_subset (h : 𝓐 ⊆ deltaClosure 𝓑) {k : ℕ}
    {R : (Fin k → ℕ) → Prop} (hR : (omega 𝓐).Definable (𝚷⁰ 1) R) :
    (omega 𝓑).Definable (𝚷⁰ 1) R :=
  (Definable.not_pi (Definable.sigma01_of_subset h (Definable.not_sigma hR))).of_iff
    fun _ ↦ not_not

/-- `Definable.sigma01_of_subset` for `Δ⁰₁` definitions: a `Δ⁰₁` relation over `𝓐 ⊆ deltaClosure 𝓑`
is `Δ⁰₁` over `𝓑`. -/
lemma DeltaDefinable.of_subset (h : 𝓐 ⊆ deltaClosure 𝓑) {k : ℕ} {R : (Fin k → ℕ) → Prop}
    (hR : (omega 𝓐).DeltaDefinable 1 R) : (omega 𝓑).DeltaDefinable 1 R :=
  ⟨Definable.sigma01_of_subset h hR.1, Definable.pi01_of_subset h hR.2⟩

/-- Every family is contained in its `Δ⁰₁` closure. -/
lemma subset_deltaClosure : 𝓐 ⊆ deltaClosure 𝓐 := fun _ hX ↦
  ⟨Definable.mem (𝔐 := omega 𝓐) hX (.var 0), Definable.mem (𝔐 := omega 𝓐) hX (.var 0)⟩

/-- The empty set is in every `Δ⁰₁` closure. -/
lemma empty_mem_deltaClosure : ∅ ∈ deltaClosure 𝓐 :=
  ⟨Definable.const_false.of_iff fun _ ↦ Iff.rfl, Definable.const_false.of_iff fun _ ↦ Iff.rfl⟩

/-- Adding sets that are `Δ⁰₁` in `𝓑` to the parameters does not enlarge the closure. -/
lemma deltaClosure_subset (h : 𝓐 ⊆ deltaClosure 𝓑) : deltaClosure 𝓐 ⊆ deltaClosure 𝓑 :=
  fun _ hX ↦ DeltaDefinable.of_subset h hX

/-- The `Δ⁰₁` closure is monotone in the family. -/
lemma deltaClosure_mono (h : 𝓐 ⊆ 𝓑) : deltaClosure 𝓐 ⊆ deltaClosure 𝓑 :=
  deltaClosure_subset (h.trans subset_deltaClosure)

/-- The `Δ⁰₁` closure is idempotent. -/
@[simp] lemma deltaClosure_deltaClosure : deltaClosure (deltaClosure 𝓐) = deltaClosure 𝓐 :=
  (deltaClosure_subset subset_rfl).antisymm subset_deltaClosure

/-- The `Δ⁰₁` closure of any family is an ω-model of `RCA₀`. -/
instance deltaClosure_rca₀ (𝓐 : Set (Set ℕ)) : RCA₀ (omega (deltaClosure 𝓐)) :=
  (rca₀_omega_iff _).2 fun _ hS hP ↦
    deltaClosure_subset subset_rfl ⟨hS.of_iff fun _ ↦ Iff.rfl, hP.of_iff fun _ ↦ Iff.rfl⟩

/-- A `Σ⁰₁` definition with parameters from an increasing union has its parameters in one member
of the union.

Proof: the defining formula mentions finitely many set parameters (`EvalPN.exists_finite_support`),
each in some `𝓐 j`. Since the family increases, all lie in `𝓐 J` for the largest such `j = J`, and
the formula defines the same relation when read in `omega (𝓐 J)`, where the other sets are
irrelevant. -/
theorem Definable.exists_sigma01_of_iUnion {𝓐 : ℕ → Set (Set ℕ)} (h𝓐 : Monotone 𝓐) {k : ℕ}
    {R : (Fin k → ℕ) → Prop} (hR : (omega (⋃ j, 𝓐 j)).Definable (𝚺⁰ 1) R) :
    ∃ j, (omega (𝓐 j)).Definable (𝚺⁰ 1) R := by
  classical
  obtain ⟨φ, hφ, hRφ⟩ := hR
  obtain ⟨S, hS, hsupp⟩ := EvalPN.exists_finite_support (f := id) φ
  have hj (X : ↥(⋃ j, 𝓐 j)) : ∃ j, X.1 ∈ 𝓐 j := Set.mem_iUnion.1 X.2
  choose j hj using hj
  obtain ⟨J, hJ⟩ := (hS.image j).bddAbove
  have hSJ : ∀ X ∈ S, X.1 ∈ 𝓐 J := fun X hX ↦ h𝓐 (hJ ⟨X, hX, rfl⟩) (hj X)
  refine ⟨J, (definable_evalPN₀ (𝓑 := 𝓐 J) (P := fun X x ↦ X.1 ∈ 𝓐 J ∧ x ∈ X.1)
    (N := fun X x ↦ X.1 ∈ 𝓐 J ∧ x ∉ X.1) (fun X ↦ ?_) (fun X ↦ ?_) hφ
    (.inr ⟨rfl, rfl⟩)).of_iff fun v ↦ ?_⟩
  · by_cases hX : X.1 ∈ 𝓐 J
    · exact (Definable.mem (𝔐 := omega (𝓐 J)) hX (.var 0)).of_iff fun _ ↦ by simp [hX]
    · exact Definable.const_false.of_iff fun _ ↦ by simp [hX]
  · by_cases hX : X.1 ∈ 𝓐 J
    · exact (Definable.not_mem (𝔐 := omega (𝓐 J)) hX (.var 0)).of_iff fun _ ↦ by simp [hX]
    · exact Definable.const_false.of_iff fun _ ↦ by simp [hX]
  · rw [hRφ, realize_iff_evalPN (IsArithHier.isArith hφ)]
    exact hsupp _ _ _ _ (fun X hX ↦ ⟨by funext x; simp [hSJ X hX], by funext x; simp [hSJ X hX]⟩) v

/-- The `Δ⁰₁` closure of an increasing union is the union of the closures. -/
theorem deltaClosure_iUnion {𝓐 : ℕ → Set (Set ℕ)} (h𝓐 : Monotone 𝓐) :
    deltaClosure (⋃ j, 𝓐 j) = ⋃ j, deltaClosure (𝓐 j) := by
  refine subset_antisymm (fun X hX ↦ ?_)
    (Set.iUnion_subset fun j ↦ deltaClosure_mono (Set.subset_iUnion 𝓐 j))
  obtain ⟨j₁, h₁⟩ := Definable.exists_sigma01_of_iUnion h𝓐 hX.1
  obtain ⟨j₂, h₂⟩ := Definable.exists_sigma01_of_iUnion h𝓐 (Definable.not_sigma hX.2)
  have hsub : ∀ j, j ≤ max j₁ j₂ → 𝓐 j ⊆ deltaClosure (𝓐 (max j₁ j₂)) := fun j hj ↦
    (h𝓐 hj).trans subset_deltaClosure
  exact Set.mem_iUnion.2 ⟨max j₁ j₂, Definable.sigma01_of_subset (hsub _ (le_max_left _ _)) h₁,
    (Definable.not_pi (Definable.sigma01_of_subset (hsub _ (le_max_right _ _)) h₂)).of_iff
      fun _ ↦ not_not⟩

/-- The `Δ⁰₁` closure of a countable family is countable: there are countably many formulas. -/
theorem countable_deltaClosure (h : 𝓐.Countable) : (deltaClosure 𝓐).Countable := by
  have := h.to_subtype
  refine (Set.countable_range fun φ : (omega 𝓐).Formula 1 ↦ {x | (omega 𝓐).Realize φ ![x]}).mono
    fun X hX ↦ ?_
  obtain ⟨φ, -, hφ⟩ := hX.1
  exact ⟨φ, Set.ext fun x ↦ (hφ ![x]).symm⟩

end Model

end ReverseMath
