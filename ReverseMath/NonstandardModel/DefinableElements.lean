module

public import ReverseMath.NonstandardModel.Incompleteness

/-!
# The `Σₛ₊₁`-definable elements of a model of `𝗣𝗔`

An element `x` of a model `M` of arithmetic is *`Σₙ`-definable* if some `Σₙ` formula `φ(y)`
without parameters holds in `M` for `y = x` and for no other `y`. For `n ≥ 1` these elements
contain `0` and `1` and are closed under `+` and `·`, so they form a substructure `K` of `M`.
This file shows that if `M` is a model of Peano arithmetic `𝗣𝗔` and `n = s + 1`, then `K`
satisfies `𝗣𝗔⁻` (the axioms of the non-negative part of a discretely ordered ring) and `Σₛ`
induction `𝗜𝚺ₛ`. [DzhafarovMummert2022], §6.3, writes `Kₙ(M)` for `K`. For a suitable `M`, `K` is
the countermodel of Parsons' theorem that `𝗜𝚺ₛ` does not prove `Σₛ₊₁` bounding ([ParisKirby1978]).

**Least witnesses.** The results rest on one fact. Suppose a formula `ψ(y)` has
definable parameters and a witness in `M`. By the least number principle in `M` it has a least
witness, and this least witness is defined by `ψ(y) ∧ ∀ z < y, ¬ψ(z)`. If `ψ` is both `Σₛ₊₁` and
`Πₛ₊₁`, this formula is `Σₛ₊₁`, so the least witness lies in `K`. Two results follow.

* *Absoluteness.* A formula that is both `Σₛ₊₁` and `Πₛ₊₁`, with parameters in `K`, is true in
  `K` exactly when it is true in `M`. A quantifier `∃ x` with a witness in `M` has its least
  witness in `K` (the Tarski–Vaught test).
* *Induction.* Suppose a `Σₛ` formula `φ(x)` holds for `0` in `K` and passes from `x` to `x + 1`
  in `K`, but fails for some `a` in `K`. By absoluteness `φ(a)` fails in `M`, so `M` has a least
  `y` with `¬φ(y)`, and `y` lies in `K`. Then `y = z + 1` for some `z` in `K` with `φ(z)`, and the
  step from `z` to `z + 1` contradicts `¬φ(y)`.

## Main definitions

* `IsSigmaDefinable s x`: `x` is `Σₛ`-definable in `M`, without parameters.
* `SigmaDefinable s M`: the `Σₛ`-definable elements of `M`, as a subtype. For `s ≥ 1` it is a
  structure for the language of arithmetic, with the operations and the order of `M`.
* `SigmaDefinable.inclusion`: the inclusion into `M`, an embedding of structures.

## Main results

* `isSigmaDefinable_of_unique`: parameters that are themselves `Σₛ₊₁`-definable can be removed
  from a `Σₛ₊₁` definition.
* `isSigmaDefinable_of_least`: the least witness of a formula that is both `Σₛ₊₁` and `Πₛ₊₁`,
  with `Σₛ₊₁`-definable parameters, is `Σₛ₊₁`-definable.
* `SigmaDefinable.evalb_iff`: absoluteness, for `M ⊧ 𝗣𝗔`.
* `SigmaDefinable.models_peanoMinus`, `SigmaDefinable.models_iSigma`: the `Σₛ₊₁`-definable
  elements of a model of `𝗣𝗔` satisfy `𝗣𝗔⁻` and `𝗜𝚺ₛ`.

## Implementation notes

* The formula classes are Foundation's `ℬ[<, ℒₒᵣ].Hierarchy 𝚺 s` and `ℬ[<, ℒₒᵣ].Hierarchy 𝚷 s`,
  in which bounded quantifiers may stand anywhere, as in the library's own classes.
* [DzhafarovMummert2022], Lemma 6.3.3, shows that `K` is a `Σₛ₊₁`-elementary substructure of
  `M`. Here absoluteness is proved only for formulas that are both `Σₛ₊₁` and `Πₛ₊₁`, which
  suffices for induction in `K` and for
  [`NonstandardModel.SigmaBounding`](##ReverseMath.NonstandardModel.SigmaBounding). The proof is
  then a plain induction on the formula: the body of each quantifier is again in both classes
  (`hierarchy_of_all`, `hierarchy_of_exs`), so its least witness is definable.
* The instances live on `SigmaDefinable (s + 1) M` only: removing a parameter adds an unbounded
  `∃`, so closure under `+` and `·` needs `s + 1 ≥ 1`.
* The results assume `M ⊧ 𝗣𝗔`, although they use the least number principle only for `Σₛ₊₁`
  formulas.

## See also

* [`NonstandardModel.SigmaBounding`](##ReverseMath.NonstandardModel.SigmaBounding): in the
  `Σ₂`-definable elements of a suitable model of `𝗣𝗔`, `Σ₂` bounding fails; hence
  `RCA₀ ⊬ BΣ⁰₂`.
* [`NonstandardModel.Incompleteness`](##ReverseMath.NonstandardModel.Incompleteness): models of
  `𝗣𝗔` in which `Con(𝗣𝗔)` fails.

## References

* [DzhafarovMummert2022], §6.3
* [ParisKirby1978]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic

variable {M : Type*} [ORingStructure M]

/-! ## Definable elements -/

/-- `x` is *`Σₛ`-definable* in `M`: some `Σₛ` formula `φ(y)` without parameters holds in `M` exactly
for `y = x`. -/
def IsSigmaDefinable (s : ℕ) (x : M) : Prop :=
  ∃ φ : ArithmeticSemisentence 1, ℬ[<, ℒₒᵣ].Hierarchy 𝚺 s φ ∧ ∀ y : M, M ⊧/![y] φ ↔ y = x

/-- **Parameters can be eliminated.** If a `Σₛ₊₁` formula `χ(y, p)` defines `x` in `M` from
parameters `p` that are `Σₛ₊₁`-definable, then `x` is `Σₛ₊₁`-definable.

Proof: by induction on the number of parameters. If `δ(u)` defines the first parameter, then
`∃ u, δ(u) ∧ χ(y, u, p')` defines `x` from the remaining parameters `p'`; it is `Σₛ₊₁`. -/
theorem isSigmaDefinable_of_unique {s : ℕ} : ∀ {k : ℕ} (χ : ArithmeticSemisentence (k + 1)),
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1) χ → ∀ (p : Fin k → M), (∀ i, IsSigmaDefinable (s + 1) (p i)) →
    ∀ x : M, (∀ y, M ⊧/(y :> p) χ ↔ y = x) → IsSigmaDefinable (s + 1) x
  | 0, χ, hχ, p, _, x, h => ⟨χ, hχ, fun y ↦ by simpa [Matrix.empty_eq] using h y⟩
  | k + 1, χ, hχ, p, hp, x, h => by
    obtain ⟨δ, hδ, hδx⟩ := hp 0
    refine isSigmaDefinable_of_unique
      (∃¹ ((δ ⇜ ![#0]) ⋏ (χ ⇜ (#1 :> #0 :> fun i ↦ #i.succ.succ)))) ?_ (Fin.tail p)
      (fun i ↦ hp i.succ) x fun y ↦ ?_
    · exact ((hδ.rew _).and (hχ.rew _)).exs
    · rw [← h y]
      have e : Semiterm.val (p 0 :> y :> Fin.tail p) Empty.elim ∘
          (#1 :> #0 :> fun i ↦ #i.succ.succ : Fin (k + 2) → ArithmeticSemiterm Empty (k + 2)) =
          y :> p := by
        funext i
        cases i using Fin.cases with
        | zero => simp
        | succ i => cases i using Fin.cases with
          | zero => simp
          | succ i => simp [Fin.tail]
      simp [Semiformula.eval_substs, hδx, e]

section Closure

variable {s : ℕ}

private lemma isSigmaDefinable_of_unique₀ (χ : ArithmeticSemisentence 1)
    (hχ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 χ) (x : M) (h : ∀ y : M, M ⊧/![y] χ ↔ y = x) :
    IsSigmaDefinable (s + 1) x :=
  isSigmaDefinable_of_unique (k := 0) χ (hχ.mono (Nat.zero_le _)) ![] (fun i ↦ i.elim0) x
    fun y ↦ by simpa [Matrix.empty_eq] using h y

private lemma isSigmaDefinable_of_unique₂ (χ : ArithmeticSemisentence 3)
    (hχ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 χ) {a b : M} (ha : IsSigmaDefinable (s + 1) a)
    (hb : IsSigmaDefinable (s + 1) b) (x : M) (h : ∀ y : M, M ⊧/![y, a, b] χ ↔ y = x) :
    IsSigmaDefinable (s + 1) x :=
  isSigmaDefinable_of_unique (k := 2) χ (hχ.mono (Nat.zero_le _)) ![a, b]
    (Fin.forall_fin_two.2 ⟨ha, hb⟩) x h

/-- `0` is definable. -/
lemma isSigmaDefinable_zero : IsSigmaDefinable (s + 1) (0 : M) :=
  isSigmaDefinable_of_unique₀ “y. y = 0” (by simp) 0 fun y ↦ by simp

/-- `1` is definable. -/
lemma isSigmaDefinable_one : IsSigmaDefinable (s + 1) (1 : M) :=
  isSigmaDefinable_of_unique₀ “y. y = 1” (by simp) 1 fun y ↦ by simp

/-- The definable elements are closed under addition. -/
lemma IsSigmaDefinable.add {a b : M} (ha : IsSigmaDefinable (s + 1) a)
    (hb : IsSigmaDefinable (s + 1) b) : IsSigmaDefinable (s + 1) (a + b) :=
  isSigmaDefinable_of_unique₂ “y a b. y = a + b” (by simp) ha hb _ fun y ↦ by simp

/-- The definable elements are closed under multiplication. -/
lemma IsSigmaDefinable.mul {a b : M} (ha : IsSigmaDefinable (s + 1) a)
    (hb : IsSigmaDefinable (s + 1) b) : IsSigmaDefinable (s + 1) (a * b) :=
  isSigmaDefinable_of_unique₂ “y a b. y = a * b” (by simp) ha hb _ fun y ↦ by simp

/-- The numerals are definable. -/
lemma isSigmaDefinable_natCast [M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻] : ∀ n : ℕ, IsSigmaDefinable (s + 1) (n : M)
  | 0 => by simpa using isSigmaDefinable_zero
  | n + 1 => by simpa using (isSigmaDefinable_natCast n).add isSigmaDefinable_one

end Closure

/-! ## The substructure of definable elements -/

/-- The `Σₛ`-definable elements of `M`, written `Kₛ(M)` in [DzhafarovMummert2022], §6.3. For
`s ≥ 1` they are closed under the operations of `M`, and form a structure for the language of
arithmetic. -/
def SigmaDefinable (s : ℕ) (M : Type*) [ORingStructure M] : Type _ :=
  {x : M // IsSigmaDefinable s x}

namespace SigmaDefinable

variable {s : ℕ}

/-- `0` is definable. -/
instance : Zero (SigmaDefinable (s + 1) M) := ⟨⟨0, isSigmaDefinable_zero⟩⟩

/-- `1` is definable. -/
instance : One (SigmaDefinable (s + 1) M) := ⟨⟨1, isSigmaDefinable_one⟩⟩

/-- The sum of definable elements, which is definable. -/
instance : Add (SigmaDefinable (s + 1) M) := ⟨fun a b ↦ ⟨a.1 + b.1, a.2.add b.2⟩⟩

/-- The product of definable elements, which is definable. -/
instance : Mul (SigmaDefinable (s + 1) M) := ⟨fun a b ↦ ⟨a.1 * b.1, a.2.mul b.2⟩⟩

/-- The order of `M`, restricted to the definable elements. -/
instance : LT (SigmaDefinable (s + 1) M) := ⟨fun a b ↦ a.1 < b.1⟩

/-- The element of `M` that a definable element is. -/
@[coe] def val (a : SigmaDefinable (s + 1) M) : M := Subtype.val a

/-- A definable element is an element of `M`. -/
instance : CoeOut (SigmaDefinable (s + 1) M) M := ⟨val⟩

/-- `0` is the `0` of `M`. -/
@[simp] lemma val_zero : ((0 : SigmaDefinable (s + 1) M) : M) = 0 := rfl

/-- `1` is the `1` of `M`. -/
@[simp] lemma val_one : ((1 : SigmaDefinable (s + 1) M) : M) = 1 := rfl

/-- Addition is that of `M`. -/
@[simp] lemma val_add (a b : SigmaDefinable (s + 1) M) :
    ((a + b : SigmaDefinable (s + 1) M) : M) = a + b := rfl

/-- Multiplication is that of `M`. -/
@[simp] lemma val_mul (a b : SigmaDefinable (s + 1) M) :
    ((a * b : SigmaDefinable (s + 1) M) : M) = a * b := rfl

/-- The order is that of `M`. -/
@[simp] lemma val_lt {a b : SigmaDefinable (s + 1) M} : (a : M) < b ↔ a < b := Iff.rfl

/-- A definable element is determined by the element of `M` it is. -/
lemma val_injective : Function.Injective (val : SigmaDefinable (s + 1) M → M) :=
  Subtype.val_injective

/-- Two definable elements are equal if they are equal in `M`. -/
@[simp] lemma val_inj {a b : SigmaDefinable (s + 1) M} : (a : M) = b ↔ a = b := val_injective.eq_iff

/-- The numeral `n` is the numeral `n` of `M`. -/
@[simp] lemma val_numeral : ∀ n : ℕ,
    ((ORingStructure.numeral n : SigmaDefinable (s + 1) M) : M) = ORingStructure.numeral n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [ORingStructure.numeral, val_numeral (n + 1)]

/-- A definable element is `Σₛ₊₁`-definable. -/
lemma isSigmaDefinable (a : SigmaDefinable (s + 1) M) : IsSigmaDefinable (s + 1) (a : M) := a.2

/-- The inclusion of the definable elements in `M`, an embedding of structures. -/
def inclusion : SigmaDefinable (s + 1) M ↪ₛ[ℒₒᵣ] M where
  toFun := val
  func' := by
    intro k f v
    cases f <;> rfl
  rel' := by
    intro k r v
    cases r with
    | eq => exact congrArg val
    | lt => exact id
  toFun_inj := val_injective
  rel_inv' := by
    intro k r v
    cases r with
    | eq => exact fun h ↦ val_injective h
    | lt => exact id

/-- The inclusion maps a definable element to the element of `M` it is. -/
@[simp] lemma inclusion_apply (a : SigmaDefinable (s + 1) M) : inclusion a = (a : M) := rfl

end SigmaDefinable

/-! ## Absoluteness -/

section Hierarchy

variable {ξ : Type*} {Γ : Polarity} {s n : ℕ}

/-- If `∀ x, φ` is `Σₛ` (or `Πₛ`), so is `φ`. -/
lemma hierarchy_of_all {φ : ArithmeticSemiformula ξ (n + 1)}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s (∀¹ φ)) : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ := by
  cases h
  case bounded h =>
    cases h
    case ball =>
      exact Bounding.Hierarchy.imp_iff.mpr
        ⟨Bounding.Hierarchy.Small.operator ‹_› _, .bounded _ _ _ ‹_›⟩
  case ball => exact Bounding.Hierarchy.imp_iff.mpr ⟨Bounding.Hierarchy.Small.operator ‹_› _, ‹_›⟩
  case all hp => exact hp
  case pi hp => exact hp.accum _
  case dummy_sigma hp => exact hp.accum _

/-- If `∃ x, φ` is `Σₛ` (or `Πₛ`), so is `φ`. -/
lemma hierarchy_of_exs {φ : ArithmeticSemiformula ξ (n + 1)}
    (h : ℬ[<, ℒₒᵣ].Hierarchy Γ s (∃¹ φ)) : ℬ[<, ℒₒᵣ].Hierarchy Γ s φ := by
  cases h
  case bounded h =>
    cases h
    case bexs =>
      exact Bounding.Hierarchy.and_iff.mpr
        ⟨Bounding.Hierarchy.Small.operator ‹_› _, .bounded _ _ _ ‹_›⟩
  case bexs => exact Bounding.Hierarchy.and_iff.mpr ⟨Bounding.Hierarchy.Small.operator ‹_› _, ‹_›⟩
  case exs hp => exact hp
  case sigma hp => exact hp.accum _
  case dummy_pi hp => exact hp.accum _

end Hierarchy

section Absoluteness

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {s : ℕ}

/-- The least number principle in a model of `𝗣𝗔`, for a formula with parameters. -/
lemma exists_least_of_evalb {n m : ℕ} {ψ : ArithmeticSemisentence (n + 1)}
    (hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 m ψ) (v : Fin n → M) {x : M} (hx : M ⊧/(x :> v) ψ) :
    ∃ y, M ⊧/(y :> v) ψ ∧ ∀ z < y, ¬M ⊧/(z :> v) ψ := by
  have : M↓[ℒₒᵣ] ⊧* 𝗜𝚺⁺ m := models_of_subtheory (U := 𝗣𝗔) inferInstance
  refine InductionOnHierarchy.least_number 𝚺 m (P := fun y ↦ M ⊧/(y :> v) ψ) ?_ hx
  refine .mkPolarity (Rew.bind (#0 :> fun i ↦ &(v i)) Empty.elim ▹ ψ) (hψ.rew _) fun w ↦ ?_
  have e₁ : (Semiterm.val (L := ℒₒᵣ) w id ∘ ⇑(Rew.bind (#0 :> fun i ↦ &(v i)) Empty.elim) ∘
      Semiterm.bvar : Fin (n + 1) → M) = w 0 :> v := by
    funext i; cases i using Fin.cases <;> simp
  have e₂ : (Semiterm.val (L := ℒₒᵣ) w id ∘ ⇑(Rew.bind (#0 :> fun i ↦ &(v i)) Empty.elim) ∘
      Semiterm.fvar : Empty → M) = Empty.elim := funext fun x ↦ x.elim
  rw [Semiformula.eval_rew, e₁, e₂]

/-- **The least witness is definable.** If `ψ` is both `Σₛ₊₁` and `Πₛ₊₁`, its parameters are
`Σₛ₊₁`-definable and `x` is the least element of `M` that satisfies it, then `x` is
`Σₛ₊₁`-definable, by `ψ(y) ∧ ∀ z < y, ¬ψ(z)`. This formula is `Σₛ₊₁` because `ψ` is `Σₛ₊₁` and
`¬ψ` is `Σₛ₊₁` (as `ψ` is `Πₛ₊₁`). -/
lemma isSigmaDefinable_of_least {n : ℕ} {ψ : ArithmeticSemisentence (n + 1)}
    (hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1) ψ) (hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (s + 1) ψ)
    {v : Fin n → M} (hv : ∀ i, IsSigmaDefinable (s + 1) (v i)) {x : M}
    (hx : M ⊧/(x :> v) ψ) (hmin : ∀ y < x, ¬M ⊧/(y :> v) ψ) : IsSigmaDefinable (s + 1) x := by
  refine isSigmaDefinable_of_unique
    (ψ ⋏ Semiformula.ballLT #0 ((∼ψ) ⇜ (#0 :> fun i ↦ #i.succ.succ))) ?_ v hv x fun y ↦ ?_
  · simp [hσ, hπ]
  · have e : ∀ z, (Semiterm.val (z :> y :> v) Empty.elim ∘
        (#0 :> fun i ↦ #i.succ.succ : Fin (n + 1) → ArithmeticSemiterm Empty (n + 2))) =
        z :> v := fun z ↦ by
      funext i; cases i using Fin.cases <;> simp
    simp only [LogicalConnective.HomClass.map_and, Semiformula.eval_ballLT,
      Semiformula.eval_substs, e, LogicalConnective.Prop.and_eq, LogicalConnective.HomClass.map_neg,
      LogicalConnective.Prop.neg_eq]
    refine ⟨fun ⟨h₁, h₂⟩ ↦ ?_, fun e ↦ e ▸ ⟨hx, hmin⟩⟩
    rcases lt_trichotomy y x with h | h | h
    · exact absurd h₁ (hmin y h)
    · exact h
    · exact absurd hx (h₂ x (by simpa using h))

namespace SigmaDefinable

local notation "K" => SigmaDefinable (s + 1) M

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
private lemma val_cons {n : ℕ} (x : K) (v : Fin n → K) :
    (fun i ↦ ((x :> v) i : M)) = (x : M) :> fun i ↦ (v i : M) := by
  funext i; cases i using Fin.cases <;> rfl

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- An open formula means the same in the definable elements and in `M`. -/
lemma evalb_iff_of_open {n : ℕ} {φ : ArithmeticSemisentence n} (h : φ.Open) (v : Fin n → K) :
    K ⊧/v φ ↔ M ⊧/(fun i ↦ (v i : M)) φ := by
  have := Semiformula.eval_hom_iff_of_open (inclusion (M := M) (s := s)) (e₁ := v)
    (ε₁ := Empty.elim) h
  rwa [show (⇑inclusion ∘ Empty.elim : Empty → M) = Empty.elim from funext fun x ↦ x.elim] at this

/-- **Absoluteness.** A formula that is both `Σₛ₊₁` and `Πₛ₊₁`, with parameters among the
`Σₛ₊₁`-definable elements, is true among them exactly when it is true in `M`.

Proof: by induction on the formula (the Tarski–Vaught test). The body of each quantifier is
again both `Σₛ₊₁` and `Πₛ₊₁`. So a quantifier `∃ x` that has a witness in `M` has one among the
definable elements, namely the least one (`isSigmaDefinable_of_least`); a quantifier `∀ x` that
has a counterexample in `M` likewise has its least counterexample among them. -/
theorem evalb_iff : ∀ {n : ℕ} (φ : ArithmeticSemisentence n),
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1) φ → ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (s + 1) φ →
    ∀ v : Fin n → K, K ⊧/v φ ↔ M ⊧/(fun i ↦ (v i : M)) φ
  | _, ⊤, _, _, v => by simp
  | _, ⊥, _, _, v => by simp
  | _, .rel r w, _, _, v => evalb_iff_of_open (by simp) v
  | _, .nrel r w, _, _, v => evalb_iff_of_open (by simp) v
  | _, φ ⋏ ψ, hσ, hπ, v => by
    simp only [Bounding.Hierarchy.and_iff] at hσ hπ
    simp [evalb_iff φ hσ.1 hπ.1 v, evalb_iff ψ hσ.2 hπ.2 v]
  | _, φ ⋎ ψ, hσ, hπ, v => by
    simp only [Bounding.Hierarchy.or_iff] at hσ hπ
    simp [evalb_iff φ hσ.1 hπ.1 v, evalb_iff ψ hσ.2 hπ.2 v]
  | _, ∀¹ φ, hσ, hπ, v => by
    have hσ' := hierarchy_of_all hσ
    have hπ' := hierarchy_of_all hπ
    have ih : ∀ x : K, K ⊧/(x :> v) φ ↔ M ⊧/((x : M) :> fun i ↦ (v i : M)) φ := fun x ↦ by
      rw [evalb_iff φ hσ' hπ' (x :> v), val_cons]
    simp only [Semiformula.eval_all]
    refine ⟨fun h ↦ ?_, fun h x ↦ (ih x).2 (h x)⟩
    by_contra hne
    push Not at hne
    obtain ⟨x, hx⟩ := hne
    obtain ⟨y, hy, hmin⟩ := exists_least_of_evalb (ψ := ∼φ) hπ'.neg _ (x := x) (by simpa using hx)
    have hdef :=
      isSigmaDefinable_of_least hπ'.neg (by simpa using hσ'.neg) (fun i ↦ (v i).2) hy hmin
    have hy' : ¬M ⊧/(y :> fun i ↦ (v i : M)) φ := by simpa using hy
    exact hy' ((ih ⟨y, hdef⟩).1 (h ⟨y, hdef⟩))
  | _, ∃¹ φ, hσ, hπ, v => by
    have hσ' := hierarchy_of_exs hσ
    have hπ' := hierarchy_of_exs hπ
    have ih : ∀ x : K, K ⊧/(x :> v) φ ↔ M ⊧/((x : M) :> fun i ↦ (v i : M)) φ := fun x ↦ by
      rw [evalb_iff φ hσ' hπ' (x :> v), val_cons]
    simp only [Semiformula.eval_ex]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨x, (ih x).1 hx⟩, fun ⟨x, hx⟩ ↦ ?_⟩
    obtain ⟨y, hy, hmin⟩ := exists_least_of_evalb hσ' _ hx
    exact ⟨⟨y, isSigmaDefinable_of_least hσ' hπ' (fun i ↦ (v i).2) hy hmin⟩, (ih _).2 hy⟩

end SigmaDefinable

end Absoluteness

/-! ## `𝗣𝗔⁻` and `𝗜𝚺ₛ` -/

namespace SigmaDefinable

variable [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] {s : ℕ}

local notation "K" => SigmaDefinable (s + 1) M

/-- The definable elements satisfy `𝗣𝗔⁻`. Its universal axioms hold in `M`, hence in every
substructure. The one existential axiom, `x < y → ∃ z, x + z = y`, has a definable witness `z`:
the unique solution in `M`. -/
instance models_peanoMinus : K↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory (U := 𝗣𝗔) inferInstance
  refine ⟨fun σ h ↦ ?_⟩
  cases h
  case equal hσ =>
    exact models_theory_iff.mp (inferInstance : K↓[ℒₒᵣ] ⊧* (𝗘𝗤 ℒₒᵣ : ArithmeticTheory)) _ hσ
  all_goals simp only [models_iff]
  all_goals simp only [Semiformula.eval_all, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.Fin1.eq_one,
    Fin.isValue, Semiformula.eval_operator, Matrix.comp₂, Semiterm.val_operator, Semiterm.val_bvar,
    Matrix.cons_val_fin_one, Matrix.comp₀, Tarski.Structure.numeral_eq_numeral,
    ORingStructure.zero_eq_zero, Tarski.Structure.Add.add, Tarski.Structure.eq_iff_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_app_two,
    LogicalConnective.HomClass.map_imply, Tarski.Structure.lt_iff_lt, Semiformula.eval_bexsLTSucc,
    LogicalConnective.Prop.arrow_eq, Tarski.Structure.le_iff_of_eq_of_lt, ORingStructure.one_eq_one,
    Tarski.Structure.Mul.mul, LogicalConnective.HomClass.map_and, LogicalConnective.Prop.and_eq,
    and_imp, LogicalConnective.HomClass.map_neg, LogicalConnective.Prop.neg_eq,
    LogicalConnective.HomClass.map_or, LogicalConnective.Prop.or_eq]
  case addZero => exact fun x ↦ val_injective (by simp)
  case addAssoc => exact fun x y z ↦ val_injective (by simp [add_assoc])
  case addComm => exact fun x y ↦ val_injective (by simp [add_comm])
  case addEqOfLt =>
    intro x y h
    obtain ⟨z, hz⟩ := add_eq_of_lt (x : M) y h
    have hdef : IsSigmaDefinable (s + 1) z :=
      isSigmaDefinable_of_unique₂ “z a b. a + z = b” (by simp) x.isSigmaDefinable
        y.isSigmaDefinable z fun w ↦ by simp [← hz]
    refine ⟨⟨z, hdef⟩, ?_, val_injective hz⟩
    change z < (y : M) + 1
    exact lt_succ_iff_le.mpr (hz ▸ le_add_self)
  case zeroLe =>
    intro x
    rcases eq_or_lt_of_le (zero_le : (0 : M) ≤ x) with h | h
    · exact Or.inl (val_injective (by simpa using h))
    · exact Or.inr h
  case zeroLtOne => exact (_root_.zero_lt_one : (0 : M) < 1)
  case oneLeOfZeroLt =>
    intro x hx
    rcases eq_or_lt_of_le (one_le_of_zero_lt (x : M) hx) with h | h
    · exact Or.inl (val_injective (by simpa using h))
    · exact Or.inr h
  case addLtAdd => exact fun x y z h ↦ add_lt_add_left (show (x : M) < y from h) (z : M)
  case mulZero => exact fun x ↦ val_injective (by simp)
  case mulOne => exact fun x ↦ val_injective (by simp)
  case mulAssoc => exact fun x y z ↦ val_injective (by simp [mul_assoc])
  case mulComm => exact fun x y ↦ val_injective (by simp [mul_comm])
  case mulLtMul =>
    exact fun x y z h hz ↦ mul_lt_mul_of_pos_right (show (x : M) < y from h)
      (show (0 : M) < z from hz)
  case distr => exact fun x y z ↦ val_injective (by simp [mul_add])
  case ltIrrefl => exact fun x ↦ _root_.lt_irrefl (x : M)
  case ltTrans => exact fun x y z h₁ h₂ ↦ lt_trans (show (x : M) < y from h₁) h₂
  case ltTri =>
    intro x y
    rcases lt_trichotomy (x : M) y with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl (val_injective h))
    · exact Or.inr (Or.inr h)

/-- The formula `φ(y)` with free variables `&0, …, &(m - 1)` turned into bound variables
`#1, …, #m` after `y = #0`, where `m` bounds the free variables of `φ`. -/
def closeFVar (φ : ArithmeticSemiformula ℕ 1) : ArithmeticSemisentence (φ.fvSup + 1) :=
  Rew.bind ![#0] (fun x ↦ if h : x < φ.fvSup then #(Fin.succ ⟨x, h⟩) else #0) ▹ φ

omit [M↓[ℒₒᵣ] ⊧* 𝗣𝗔] in
/-- `closeFVar φ` with the values of the free variables as parameters means what `φ` means. -/
lemma evalb_closeFVar (φ : ArithmeticSemiformula ℕ 1) (f : ℕ → M) (y : M) :
    M ⊧/(y :> fun i ↦ f i) (closeFVar φ) ↔ φ.Eval ![y] f := by
  rw [closeFVar, Semiformula.eval_rew]
  have e : (Semiterm.val (L := ℒₒᵣ) (y :> fun i : Fin φ.fvSup ↦ f i) Empty.elim ∘
      ⇑(Rew.bind ![#0] (fun x ↦ if h : x < φ.fvSup then #(Fin.succ ⟨x, h⟩) else #0)) ∘
      Semiterm.bvar : Fin 1 → M) = ![y] := by
    funext i; cases i using Fin.cases with
    | zero => simp
    | succ i => exact i.elim0
  rw [e]
  refine Semiformula.eval_iff_of_funEqOn φ fun x hx ↦ ?_
  simp [Semiformula.lt_fvSup_of_fvar? hx]

/-- The `Σₛ₊₁`-definable elements satisfy `𝗜𝚺ₛ`, induction for `Σₛ` formulas.

Proof: suppose a `Σₛ` formula `φ` with definable parameters holds for `0` and passes from `x` to
`x + 1` among the definable elements, but fails for some definable `a`. By absoluteness it fails
for `a` in `M`. Let `y` be the least element of `M` where it fails. As `¬φ` is `Πₛ`, hence both
`Σₛ₊₁` and `Πₛ₊₁`, `y` is definable (`isSigmaDefinable_of_least`), and `y ≠ 0`. So `y = z + 1`
for a definable `z`. As `z < y`, `φ(z)` holds in `M`, hence among the definable elements, and so
does `φ(z + 1)`. By absoluteness `φ(y)` holds in `M`, a contradiction. -/
instance models_iSigma : K↓[ℒₒᵣ] ⊧* 𝗜𝚺 s := by
  simp only [ISigma, InductionOnPrenexHierarchy, Semantics.ModelsSet.union_iff]
  refine ⟨inferInstance, Semantics.ModelsSet.setOf_iff.mpr ?_⟩
  rintro _ ⟨φ, hφ, rfl⟩
  suffices ∀ f : ℕ → K, φ.Eval ![0] f → (∀ x, φ.Eval ![x] f → φ.Eval ![x + 1] f) →
      ∀ x, φ.Eval ![x] f by
    simpa [models_iff, Semiformula.eval_univCl, succInd, Matrix.constant_eq_singleton,
      Semiformula.eval_substs]
  intro f h0 hsucc a
  set ψ := closeFVar φ
  set p : Fin φ.fvSup → K := fun i ↦ f i
  have hψ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 s ψ := hφ.hierarchy.rew _
  have hσ : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1) ψ := hψ.mono (Nat.le_succ s)
  have hπ : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (s + 1) ψ := hψ.accum _
  have habs : ∀ x : K, φ.Eval ![x] f ↔ M ⊧/((x : M) :> fun i ↦ (p i : M)) ψ := fun x ↦ by
    rw [← evalb_closeFVar, evalb_iff ψ hσ hπ, val_cons]
  by_contra ha
  have hna : M ⊧/((a : M) :> fun i ↦ (p i : M)) (∼ψ) := by simpa [habs] using ha
  have hσ' : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 (s + 1) (∼ψ) := by simpa using hψ.accum 𝚷
  have hπ' : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 (s + 1) (∼ψ) := by simpa using hψ.mono (Nat.le_succ s)
  obtain ⟨y, hy, hmin⟩ := exists_least_of_evalb hσ' _ hna
  set Y : K := ⟨y, isSigmaDefinable_of_least hσ' hπ' (fun i ↦ (p i).isSigmaDefinable) hy hmin⟩
  have hy' : ¬M ⊧/(y :> fun i ↦ (p i : M)) ψ := by simpa using hy
  have hY : ¬φ.Eval ![Y] f := fun h ↦ hy' ((habs Y).1 h)
  have hY0 : Y ≠ 0 := fun e ↦ hY (e ▸ h0)
  obtain ⟨z, hz⟩ := eq_succ_of_pos (pos_iff_ne_zero.mpr hY0)
  have hzy : (z : M) < y := by
    have : z < Y := hz ▸ lt_add_one z
    exact this
  have hz' : φ.Eval ![z] f := (habs z).2 (by simpa using hmin _ hzy)
  exact hY (hz ▸ hsucc z hz')

end SigmaDefinable

end ReverseMath
