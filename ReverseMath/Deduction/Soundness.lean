module

public import ReverseMath.Deduction.Substitution
public import ReverseMath.Theories.Basic
public import Foundation.SecondOrder.LK.RestrictedComprehension

/-!
# Soundness of second-order LK with restricted comprehension

Foundation's second-order sequent calculus is sound for Henkin semantics, the semantics of
reverse mathematics, once its comprehension is restricted to a class of formulas that the
structure satisfies. This is why `RCA₀` is formalized as a theory with a weak (bounded) logical
comprehension and its comprehension schemes as axioms
([`Deduction.Axioms`](##ReverseMath.Deduction.Axioms)).

## Main definitions

* `HenkinComprehension 𝓈 C`: the structure `𝓈` is closed under the sets defined by the formulas
  of `C`, with parameters.

## Main results

* `sound_aux`: a derivation with restricted comprehension is sound, under every valuation of the
  free variables (sets in `𝓈.sets`).
* `sound_proof`: provability from a `TheoryRestrictedComprehension` implies truth in every
  structure with a set that satisfies the axioms and `HenkinComprehension`.
* `Model.henkinComprehension`: for the library's `Model`, `ComprehensionScheme c` gives
  `HenkinComprehension 𝔐.toStruc c.Mem` for every formula class `c` without set quantifiers
  (that is, all but the `𝚺¹`/`𝚷¹` classes).

## Implementation notes

Foundation's calculus (`FFL.SecondOrder.LK`) has *comprehension in the logic*: the rule `exs₂`
instantiates a set quantifier by an arbitrary formula `ψ`, and
`LK.Derivation.RestrictedComprehension C` restricts this to the formulas `ψ` with `C ψ`. A Henkin
structure need not satisfy comprehension, so the unrestricted calculus is not sound for Henkin
semantics; the restricted one is, for structures satisfying comprehension for `C`
(`HenkinComprehension`).

The structure needs a set because `∃² ⊤` is derivable.

## See also

* [`Deduction.Substitution`](##ReverseMath.Deduction.Substitution): the substitution lemma used
  in the proof.
* [`Deduction.Calculus`](##ReverseMath.Deduction.Calculus): the soundness corollaries for `𝗥𝗖𝗔₀`.
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder

variable {L : Language}

/-! ## Henkin comprehension -/

/-- The Henkin structure `𝓈` satisfies comprehension for the formulas of `C`, with all
parameters (free set variables interpreted in `𝓈.sets`, free number variables arbitrarily). -/
def HenkinComprehension (𝓈 : SecondOrder.Tarski.Struc L)
    (C : Semiproposition L 0 1 → Prop) : Prop :=
  ∀ ψ, C ψ → ∀ (F : ℕ → Set 𝓈.Dom) (f : ℕ → 𝓈.Dom), (∀ i, F i ∈ 𝓈.sets) →
    {x | ψ.Eval 𝓈.sets F f ![] ![x]} ∈ 𝓈.sets

/-! ## Evaluation under shifts of variables -/

section eval

variable {Ξ ξ : Type*} {M : Type*} [FirstOrder.Tarski.Structure L M] {𝓢 : Set (Set M)}
  {N n : ℕ}

/-- Shifting the free number variables. -/
lemma eval_shift₀ (γ : SecondOrder.Semiformula L Ξ ℕ N n) (F : Ξ → Set M) (f : ℕ → M)
    (x : M) (E : Fin N → Set M) (e : Fin n → M) :
    (Rewriting.shift γ).Eval 𝓢 F (x :>ₙ f) E e ↔ γ.Eval 𝓢 F f E e := by
  rw [eval_rew]
  let ω : FirstOrder.SyntacticRew L n n := FirstOrder.Rew.shift
  have h₁ : (Semiterm.val e (x :>ₙ f) ∘ ⇑ω ∘ Semiterm.fvar : ℕ → M) = f := by
    funext i; simp [ω]
  have h₂ : (Semiterm.val e (x :>ₙ f) ∘ ⇑ω ∘ Semiterm.bvar : Fin n → M) = e := by
    funext i; simp [ω]
  rw [h₁, h₂]

/-- Freeing the last bound number variable as the first free one. -/
lemma eval_free₀ (γ : SecondOrder.Semiformula L Ξ ℕ N (n + 1)) (F : Ξ → Set M) (f : ℕ → M)
    (x : M) (E : Fin N → Set M) (e : Fin n → M) :
    (Rewriting.free γ).Eval 𝓢 F (x :>ₙ f) E e ↔ γ.Eval 𝓢 F f E (Fin.snoc e x) := by
  rw [eval_rew]
  let ω : FirstOrder.SyntacticRew L (n + 1) n := FirstOrder.Rew.free
  have h₁ : (Semiterm.val e (x :>ₙ f) ∘ ⇑ω ∘ Semiterm.fvar : ℕ → M) = f := by
    funext i; simp [ω]
  have h₂ : (Semiterm.val e (x :>ₙ f) ∘ ⇑ω ∘ Semiterm.bvar : Fin (n + 1) → M) =
      Fin.snoc e x := by
    funext i; cases i using Fin.lastCases <;> simp [ω]
  rw [h₁, h₂]

/-- Shifting the free set variables. -/
lemma eval_shift₁ (γ : SecondOrder.Semiformula L ℕ ℕ N n) (F : ℕ → Set M) (f : ℕ → M)
    (X : Set M) (E : Fin N → Set M) (e : Fin n → M) :
    (SecondOrder.Rew.shift.app γ).Eval 𝓢 (X :>ₙ F) f E e ↔ γ.Eval 𝓢 F f E e := by
  rw [eval_app]
  refine iff_of_eq (congrArg₂ (fun A B ↦ γ.Eval 𝓢 A f B e) ?_ ?_)
  · funext Y; ext x; simp
  · funext Y; ext x; simp

/-- Freeing the last bound set variable as the first free one. -/
lemma eval_free₁ (γ : SecondOrder.Semiformula L ℕ ℕ (N + 1) n) (F : ℕ → Set M) (f : ℕ → M)
    (X : Set M) (E : Fin N → Set M) (e : Fin n → M) :
    (SecondOrder.Rew.free.app γ).Eval 𝓢 (X :>ₙ F) f E e ↔ γ.Eval 𝓢 F f (Fin.snoc E X) e := by
  rw [eval_app]
  refine iff_of_eq (congrArg₂ (fun A B ↦ γ.Eval 𝓢 A f B e) ?_ ?_)
  · funext Y; ext x; simp
  · funext Y; cases Y using Fin.lastCases <;> ext x <;> simp

end eval

/-! ## Soundness of derivations and proofs -/

section sound

variable {𝓈 : SecondOrder.Tarski.Struc L} {C : Semiproposition L 0 1 → Prop}

/-- Soundness of derivations with restricted comprehension, for sequents with free
variables: under every valuation in `𝓈.sets`, some formula of the sequent holds. -/
theorem sound_aux (hC : HenkinComprehension 𝓈 C) {Γ : SecondOrder.LK.Sequent L}
    {d : SecondOrder.LK.Derivation Γ} (hd : SecondOrder.LK.Derivation.RestrictedComprehension C d)
    (F : ℕ → Set 𝓈.Dom) (hF : ∀ i, F i ∈ 𝓈.sets) (f : ℕ → 𝓈.Dom) :
    ∃ φ ∈ Γ, φ.Eval 𝓈.sets F f ![] ![] := by
  induction hd generalizing F f with
  | @identity φ =>
    by_cases h : φ.Eval 𝓈.sets F f ![] ![]
    · exact ⟨φ, by simp, h⟩
    · exact ⟨∼φ, by simp, by simpa using h⟩
  | @cut Γ Δ φ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨χ, hχ, h⟩ := ih₁ F hF f
    rcases Multiset.mem_add.1 hχ with hχ | hχ
    · exact ⟨χ, Multiset.mem_add.2 (Or.inl hχ), h⟩
    · obtain rfl : χ = φ := by simpa using hχ
      obtain ⟨χ', hχ', h'⟩ := ih₂ F hF f
      rcases Multiset.mem_add.1 hχ' with hχ' | hχ'
      · exact ⟨χ', Multiset.mem_add.2 (Or.inr hχ'), h'⟩
      · obtain rfl : χ' = ∼χ := by simpa using hχ'
        exact absurd h (by simpa using h')
  | contraction _ ih =>
    obtain ⟨χ, hχ, h⟩ := ih F hF f
    exact ⟨χ, by simpa [or_assoc] using hχ, h⟩
  | weakening _ ih =>
    obtain ⟨χ, hχ, h⟩ := ih F hF f
    exact ⟨χ, Multiset.mem_add.2 (Or.inl hχ), h⟩
  | verum => exact ⟨⊤, by simp, by simp⟩
  | @and Γ φ ψ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨χ, hχ, h⟩ := ih₁ F hF f
    rcases Multiset.mem_add.1 hχ with hχ | hχ
    · exact ⟨χ, Multiset.mem_add.2 (Or.inl hχ), h⟩
    · obtain rfl : χ = φ := by simpa using hχ
      obtain ⟨χ', hχ', h'⟩ := ih₂ F hF f
      rcases Multiset.mem_add.1 hχ' with hχ' | hχ'
      · exact ⟨χ', Multiset.mem_add.2 (Or.inl hχ'), h'⟩
      · obtain rfl : χ' = ψ := by simpa using hχ'
        exact ⟨χ ⋏ χ', by simp, by simp [h, h']⟩
  | @or Γ φ ψ _ _ ih =>
    obtain ⟨χ, hχ, h⟩ := ih F hF f
    rcases Multiset.mem_add.1 hχ with hχ | hχ
    · exact ⟨χ, Multiset.mem_add.2 (Or.inl hχ), h⟩
    · refine ⟨φ ⋎ ψ, by simp, ?_⟩
      rcases (by simpa using hχ : χ = φ ∨ χ = ψ) with rfl | rfl <;> simp [h]
  | @all₁ Γ φ _ _ ih =>
    by_contra hcon
    push Not at hcon
    have hall := hcon (∀¹ φ) (by simp)
    simp only [SecondOrder.Semiformula.eval_fal₀, not_forall] at hall
    obtain ⟨x, hx⟩ := hall
    obtain ⟨χ, hχ, h⟩ := ih F hF (x :>ₙ f)
    rcases Multiset.mem_add.1 hχ with hχ | hχ
    · obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 hχ
      exact hcon γ (Multiset.mem_add.2 (Or.inl hγ)) ((eval_shift₀ γ _ _ _ _ _).1 h)
    · obtain rfl : χ = Semiproposition.free₀ φ := by simpa using hχ
      refine hx ?_
      have := (eval_free₀ φ F f x ![] ![]).1 h
      convert this using 2
      funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp
  | @exs₁ Γ φ t _ _ ih =>
    obtain ⟨χ, hχ, h⟩ := ih F hF f
    rcases Multiset.mem_add.1 hχ with hχ | hχ
    · exact ⟨χ, Multiset.mem_add.2 (Or.inl hχ), h⟩
    · obtain rfl : χ = φ/[t] := by simpa using hχ
      refine ⟨∃¹ φ, by simp, ?_⟩
      simp only [SecondOrder.Semiformula.eval_exs₀]
      exact ⟨t.val ![] f, (eval_subst_one φ t).1 h⟩
  | @all₂ Γ φ _ _ ih =>
    by_contra hcon
    push Not at hcon
    have hall := hcon (∀² φ) (by simp)
    simp only [SecondOrder.Semiformula.eval_fal₁, not_forall] at hall
    obtain ⟨X, hX, hx⟩ := hall
    obtain ⟨χ, hχ, h⟩ := ih (X :>ₙ F) (fun i ↦ by cases i <;> simp [hX, hF]) f
    rcases Multiset.mem_add.1 hχ with hχ | hχ
    · obtain ⟨γ, hγ, rfl⟩ := Multiset.mem_map.1 hχ
      exact hcon γ (Multiset.mem_add.2 (Or.inl hγ)) ((eval_shift₁ γ _ _ _ _ _).1 h)
    · obtain rfl : χ = Semiproposition.free₁ φ := by simpa using hχ
      refine hx ?_
      have := (eval_free₁ φ F f X ![] ![]).1 h
      convert this using 2
      funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp
  | @exs₂ Γ φ ψ _ _ hψ ih =>
    obtain ⟨χ, hχ, h⟩ := ih F hF f
    rcases Multiset.mem_add.1 hχ with hχ | hχ
    · exact ⟨χ, Multiset.mem_add.2 (Or.inl hχ), h⟩
    · obtain rfl : χ = φ/⟦ψ⟧ := by simpa using hχ
      refine ⟨∃² φ, by simp, ?_⟩
      simp only [SecondOrder.Semiformula.eval_exs₁]
      refine ⟨{x | ψ.Eval 𝓈.sets F f ![] ![x]}, hC ψ hψ F f hF, ?_⟩
      have := (eval_app (𝓢 := 𝓈.sets) _ φ F f ![] ![]).1 h
      convert this using 2
      · funext Y; ext x; simp
      · funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp

/-- Evaluating an embedded sentence. -/
lemma eval_emb {M : Type*} [FirstOrder.Tarski.Structure L M] {𝓢 : Set (Set M)}
    (a : SecondOrder.Sentence L) (F : ℕ → Set M) (f : ℕ → M) :
    (SecondOrder.Rew.emb.app (FirstOrder.Rewriting.emb a) : SecondOrder.Proposition L).Eval
        𝓢 F f ![] ![] ↔
      a.Eval 𝓢 Empty.elim Empty.elim ![] ![] := by
  rw [eval_app, eval_rew]
  refine iff_of_eq ?_
  congr! 3

/-- Soundness of second-order provability with restricted comprehension in Henkin structures
with a set and comprehension for `T.comprehension`. -/
theorem sound_proof {T : TheoryRestrictedComprehension L} {σ : SecondOrder.Sentence L}
    (h : T ⊢ σ) {𝓈 : SecondOrder.Tarski.Struc L} (hne : 𝓈.sets.Nonempty)
    (hC : HenkinComprehension 𝓈 T.comprehension) (hT : 𝓈 ⊧* T.theory) : 𝓈 ⊧ σ := by
  obtain ⟨b⟩ := h
  obtain ⟨X₀, hX₀⟩ := hne
  obtain ⟨φ, hφ, hφe⟩ := sound_aux hC b.derivation.2 (fun _ ↦ X₀) (fun _ ↦ hX₀)
    (fun _ ↦ Classical.arbitrary _)
  rw [Multiset.map_add, Multiset.mem_add] at hφ
  rcases hφ with hφ | hφ
  · obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 hφ
    obtain rfl : χ = σ := by simpa using hχ
    exact (eval_emb χ _ _).1 hφe
  · obtain ⟨χ, hχ, rfl⟩ := Multiset.mem_map.1 hφ
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hχ
    have hmem := (hT.models_set (b.axioms_mem a ha))
    rw [LogicalConnective.HomClass.map_neg] at hφe
    exact absurd ((eval_emb a _ _).2 hmem) (by simpa using hφe)

end sound

/-! ## Library models satisfy Henkin comprehension -/

namespace Model

variable {𝔐 : Model.{0}}

/-- Comprehension for a class `c` of formulas without set quantifiers, in the library's
sense (with parameters), gives Foundation's comprehension for the formulas `c.Mem` of `L₂`
with free variables. -/
theorem henkinComprehension {c : FormulaClass} (hc : ∀ Γ s, c ≠ .analHier Γ s)
    (h : 𝔐.ComprehensionScheme c) : HenkinComprehension 𝔐.toStruc c.Mem := by
  intro ψ hψ
  change ∀ (F : ℕ → Set 𝔐.N) (f : ℕ → 𝔐.N), (∀ i, F i ∈ 𝔐.sets) →
    {x | ψ.Eval 𝔐.sets F f ![] ![x]} ∈ 𝔐.sets
  intro F f hF
  let Ω : SecondOrder.Rew ℒₒᵣ ℕ 0 𝔐.sets 0 ℕ :=
    SecondOrder.Rew.rewrite fun i ↦ (⟨F i, hF i⟩ : 𝔐.sets)
  have hΩ : SimpleRew Ω := ⟨fun X ↦ X.elim0, fun X ↦ .fvar _ _⟩
  have hmem : c.Mem (FirstOrder.Rew.rewriteMap f ▹ Ω.app ψ : 𝔐.Formula 1) :=
    (FormulaClass.Mem.app hc hΩ hψ).rew _
  refine h (fun x ↦ ψ.Eval 𝔐.sets F f ![] ![x]) ⟨_, hmem, fun v ↦ ?_⟩
  unfold Model.Realize
  beta_reduce
  rw [eval_rew, eval_app]
  have hf' : (Semiterm.val v id ∘ ⇑(FirstOrder.Rew.rewriteMap (L := ℒₒᵣ) (n := 1) f) ∘
      Semiterm.fvar : ℕ → 𝔐.N) = f := by
    funext i; simp
  have hv' : (Semiterm.val v id ∘ ⇑(FirstOrder.Rew.rewriteMap (L := ℒₒᵣ) (n := 1) f) ∘
      Semiterm.bvar : Fin 1 → 𝔐.N) = v := by
    funext i; simp
  have hv : ![v 0] = v := by
    funext i; obtain rfl : i = 0 := Subsingleton.elim _ _; simp
  simp only [hf', hv', hv]
  refine iff_of_eq ?_
  congr! 3

end Model

end ReverseMath
