module

public import ReverseMath.NonstandardModel.Incompleteness
public import ReverseMath.RCA0.Functions
public import ReverseMath.Theories.Collection
public import ReverseMath.Theories.RCA0Star

/-!
# Exponential cuts: `RCA₀*` does not prove `RCA₀`

The system [`RCA₀*`](##ReverseMath.RCA₀Star) has induction only for bounded formulas, in which every
number quantifier ranges over the numbers below a term. Its other axioms are the basic axioms, the
totality of `2ˣ` and `Δ⁰₁` comprehension. [`RCA₀`](##ReverseMath.RCA₀) is `RCA₀*` with `Σ⁰₁`
induction. This file shows that `RCA₀*` does not prove `Σ⁰₁` induction, so it is strictly weaker
than `RCA₀` ([Simpson2009], §X.4; [SimpsonSmith1986]).

**Why the countermodel is nonstandard.** In an ω-model the numbers are `ℕ`, where induction holds
for every property. So `RCA₀*` and `RCA₀` have the same ω-models, and a countermodel needs
*nonstandard* numbers, which are larger than each of `0, 1, 2, …`.

**The countermodel.** Let `𝔐` be a model of `RCA₀` with a nonstandard number `a`, and let
`f(0) = a` and `f(n + 1) = 2^f(n)`. Keep only the numbers that are below `f(n)` for some standard
`n`, that is, below one of `a, 2^a, 2^(2^a), …`. Keep from each set of `𝔐` its elements among these
numbers.

* *`Σ⁰₁` induction fails.* The formula "`f(n)` exists" is `Σ⁰₁`. It holds for `n = 0`, and if it
  holds for `n`, then it holds for `n + 1`, because the new model is closed under `2ˣ`. But `a` is a
  number of the new model and `f(a)` is not, because `f(a)` is larger than `f(n)` for every standard
  `n`.
* *`RCA₀*` holds.* This is a general theorem about *cuts*, the sets `I` of numbers of `𝔐` that
  contain with each number all smaller ones. If a cut is closed under `2ˣ` and is not all of `𝔐`,
  then `I`, with the sets of `𝔐` restricted to `I`, satisfies `RCA₀*`.

## Main definitions

* `Model.IsExpCut I`: `I` is an exponential cut, an initial segment of the numbers that contains `0`
  and is closed under `2ˣ`, and hence under `+` and `·`.
* `Model.IsExpCut.model`: the `L₂` model with numbers `I` and the sets `X ∩ I`, for `X` in `𝔐`.

## Main results

* `Model.IsExpCut.exists_definable_of_isBounded`: a bounded formula over the cut defines the
  restriction of a relation that a bounded formula defines in `𝔐`.
* `Model.IsExpCut.bPi0_zero`: a proper exponential cut of a model of `RCA₀` satisfies bounding for
  bounded formulas.
* `Model.IsExpCut.rca₀Star`: a proper exponential cut of a model of `RCA₀` is a model of `RCA₀*`.
* `Model.exists_rca₀Star_not_iSigma0_one`: from a nonstandard model of `RCA₀`, a model of `RCA₀*`
  and `BΣ⁰₁` without `Σ⁰₁` induction.
* `not_rca₀Star_entails_iSigma0_one`, `not_rca₀Star_entails_rca₀`: the separations.
* `not_rca₀Star_and_bSigma0_one_entails_iSigma0_one`: over `RCA₀*`, `BΣ⁰₁` does not prove `IΣ⁰₁`.

## Implementation notes

The proof that a proper exponential cut `I` satisfies `RCA₀*` has four steps.

**Bounded formulas.** A quantifier `∃ x < t` with `t ∈ I` ranges over the same numbers in `I` and in
`𝔐`. So a bounded formula with parameters in `I` means the same in both, and bounded induction in
the cut follows from induction in `𝔐`. The totality of `2ˣ` follows in the same way, because
`y = 2ˣ` is a bounded formula and `I` is closed under `2ˣ`.

**Underspill.** If a bounded formula holds in `𝔐` for all `c ∉ I`, then it also holds for some
`c ∈ I`. Otherwise the least `c` that satisfies it is outside `I`. Then `c - 1` is outside `I` as
well, so it satisfies the formula and is smaller than `c`.

**Bounding.** Suppose that every `x < u` has a `y ∈ I` with `θ(x, y)`, where `θ` is bounded. Every
`c ∉ I` is larger than all these `y`. By underspill some `c ∈ I` is a common bound too. This is
bounding for bounded formulas (`BΠ⁰₀`), which is equivalent to `Σ⁰₁` bounding `BΣ⁰₁`
([`bSigma0_succ_iff_bPi0`](##ReverseMath.bSigma0_succ_iff_bPi0)). It brings every `Σ⁰₁` formula into
the form `∃ y, θ(x, y)` with `θ` bounded. `RCA₀*` proves `BΣ⁰₁` ([Simpson2009], Theorem X.4.2), but
the library shows it only for these cuts.

**`Δ⁰₁` comprehension.** Let `P(x) ↔ ∃ y ∈ I, θ(x, y)` and `¬P(x) ↔ ∃ z ∈ I, θ'(x, z)` for `x ∈ I`,
with `θ` and `θ'` bounded. `P` has to be the restriction of a set of `𝔐`. The quantifier `∃ y ∈ I`
is not available in `𝔐`, so it is replaced by `∃ y < b` for some `b ∉ I`. This can add a false
witness `y ∉ I` for an `x` with `¬P(x)`. Such an `x` has a witness `z ∈ I` for `θ'`, and `z < y`. So
the set of all `x` such that some `y < b` satisfies `θ(x, y)`, but no `z ≤ y` satisfies `θ'(x, z)`,
agrees with `P` on `I`. It is a set of `𝔐`, because its definition is bounded.

## See also

* [`Theories.RCA0Star`](##ReverseMath.Theories.RCA0Star): the system `RCA₀*`.
* [`Theories.Collection`](##ReverseMath.Theories.Collection): bounding and the normal form of `Σ⁰₁`
  formulas.
* [`NonstandardModel.Incompleteness`](##ReverseMath.NonstandardModel.Incompleteness): nonstandard
  models of `RCA₀`.

## References

* [Simpson2009], §X.4
* [SimpsonSmith1986]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

/-! ## Exponential cuts -/

variable {𝔐 : Model.{u}}

/-- `2u ≤ 2ᵘ`. -/
private lemma two_mul_le_exp [RCA₀ 𝔐] (u : 𝔐.N) : 2 * u ≤ Exp.exp u := by
  rcases zero_or_succ u with rfl | ⟨v, rfl⟩
  · simp
  · rw [exp_succ]
    exact mul_le_mul_right (succ_le_iff_lt.2 (lt_exp v)) 2

/-- `u² ≤ 2^(2ᵘ)`. -/
private lemma mul_self_le_exp_exp [RCA₀ 𝔐] (u : 𝔐.N) : u * u ≤ Exp.exp (Exp.exp u) :=
  calc u * u ≤ Exp.exp u * Exp.exp u := mul_le_mul' (lt_exp u).le (lt_exp u).le
    _ = Exp.exp (2 * u) := by rw [two_mul, exp_add]
    _ ≤ Exp.exp (Exp.exp u) := exp_monotone_le.2 (two_mul_le_exp u)

/-- `I` is an *exponential cut* of `𝔐`: an initial segment of the numbers that contains `0` and is
closed under `x ↦ 2ˣ`. Such a segment is also closed under `+` and `·` (`IsExpCut.add_mem`,
`IsExpCut.mul_mem`). It may be all of `𝔐`; the theorems that need a proper cut assume a number
`b ∉ I`. -/
structure IsExpCut [RCA₀ 𝔐] (I : Set 𝔐.N) : Prop where
  /-- `0` is in the cut. -/
  zero_mem : 0 ∈ I
  /-- The cut contains all numbers below its elements. -/
  mem_of_lt : ∀ {x y}, y ∈ I → x < y → x ∈ I
  /-- The cut is closed under `x ↦ 2ˣ`. -/
  exp_mem : ∀ {x}, x ∈ I → Exp.exp x ∈ I

namespace IsExpCut

variable [RCA₀ 𝔐] {I : Set 𝔐.N}

/-- `1` is in the cut. -/
lemma one_mem (h : IsExpCut I) : 1 ∈ I := by simpa using h.exp_mem h.zero_mem

/-- The cut contains all numbers less than or equal to its elements. -/
lemma mem_of_le (h : IsExpCut I) {x y : 𝔐.N} (hy : y ∈ I) (hxy : x ≤ y) : x ∈ I :=
  hxy.lt_or_eq.elim (h.mem_of_lt hy) fun e ↦ e ▸ hy

/-- The larger of two elements of a set `I` is in `I`. -/
private lemma max_mem {I : Set 𝔐.N} {x y : 𝔐.N} (hx : x ∈ I) (hy : y ∈ I) : max x y ∈ I := by
  rcases max_choice x y with hmax | hmax <;> rwa [hmax]

/-- The cut is closed under addition, as `x + y ≤ 2u ≤ 2ᵘ` for the larger `u` of `x` and `y`. -/
lemma add_mem (h : IsExpCut I) {x y : 𝔐.N} (hx : x ∈ I) (hy : y ∈ I) : x + y ∈ I :=
  h.mem_of_le (h.exp_mem (max_mem hx hy)) <|
    calc x + y ≤ max x y + max x y := add_le_add (le_max_left x y) (le_max_right x y)
      _ = 2 * max x y := (two_mul _).symm
      _ ≤ Exp.exp (max x y) := two_mul_le_exp _

/-- The cut is closed under multiplication, as `x · y ≤ u² ≤ 2^(2ᵘ)` for the larger `u` of `x` and
`y`. -/
lemma mul_mem (h : IsExpCut I) {x y : 𝔐.N} (hx : x ∈ I) (hy : y ∈ I) : x * y ∈ I :=
  h.mem_of_le (h.exp_mem (h.exp_mem (max_mem hx hy))) <|
    (mul_le_mul' (le_max_left x y) (le_max_right x y)).trans (mul_self_le_exp_exp _)

/-- The arithmetical operations and the order of `𝔐`, restricted to the cut. -/
abbrev oRing (h : IsExpCut I) : ORingStructure I where
  zero := ⟨0, h.zero_mem⟩
  one := ⟨1, h.one_mem⟩
  add x y := ⟨x + y, h.add_mem x.2 y.2⟩
  mul x y := ⟨x * y, h.mul_mem x.2 y.2⟩
  lt x y := x.1 < y.1

/-- The model of an exponential cut `I`: its numbers are the elements of `I`, its sets are the
restrictions `X ∩ I` of the sets `X` of `𝔐`. -/
def model (h : IsExpCut I) : Model.{u} :=
  letI := h.oRing
  ⟨I, {Y | ∃ X ∈ 𝔐.sets, Y = Subtype.val ⁻¹' X}⟩

variable (h : IsExpCut I)

/-- The inclusion of the cut into `𝔐`. -/
def val (x : h.model.N) : 𝔐.N := Subtype.val (p := (· ∈ I)) x

/-- The values of the inclusion are in the cut. -/
lemma val_mem (x : h.model.N) : h.val x ∈ I := Subtype.property (p := (· ∈ I)) x

/-- Every element of the cut is a number of its model. -/
lemma exists_val {x : 𝔐.N} (hx : x ∈ I) : ∃ y : h.model.N, h.val y = x := ⟨⟨x, hx⟩, rfl⟩

/-- The inclusion is injective. -/
lemma val_injective : Function.Injective h.val := Subtype.val_injective

/-- Two numbers of the cut are equal iff they are equal in `𝔐`. -/
@[simp] lemma val_inj {x y : h.model.N} : h.val x = h.val y ↔ x = y := h.val_injective.eq_iff
/-- The inclusion preserves `0`. -/
@[simp] lemma val_zero : h.val 0 = 0 := rfl
/-- The inclusion preserves `1`. -/
@[simp] lemma val_one : h.val 1 = 1 := rfl
/-- The inclusion preserves addition. -/
@[simp] lemma val_add (x y : h.model.N) : h.val (x + y) = h.val x + h.val y := rfl
/-- The inclusion preserves multiplication. -/
@[simp] lemma val_mul (x y : h.model.N) : h.val (x * y) = h.val x * h.val y := rfl
/-- The inclusion preserves and reflects the order. -/
@[simp] lemma val_lt {x y : h.model.N} : h.val x < h.val y ↔ x < y := Iff.rfl

/-- The sets of the cut are the restrictions of the sets of `𝔐`. -/
lemma mem_sets {Y : Set h.model.N} : Y ∈ h.model.sets ↔ ∃ X ∈ 𝔐.sets, Y = h.val ⁻¹' X := Iff.rfl

/-- The cut satisfies the basic axioms `𝗣𝗔⁻`. They are universal, except for
`x < y → ∃ z ≤ y, x + z = y`, whose witness `z` is below `y` and so in the cut. -/
instance models_peanoMinus : h.model.N↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := by
  refine ⟨fun φ hφ ↦ ?_⟩
  have inj {x y : h.model.N} : x = y ↔ h.val x = h.val y := h.val_inj.symm
  have le_iff (x y : h.model.N) : 
      (op(≤) : Semiformula.Operator ℒₒᵣ 2).val ![x, y] ↔ h.val x ≤ h.val y := by
    simp [Semiformula.Operator.LE.def_of_Eq_of_LT, le_iff_eq_or_lt, inj, ← val_lt, -val_inj]
  rcases hφ with _ | _
  case equal hφ => exact (inferInstance : h.model.N↓[ℒₒᵣ] ⊧* 𝗘𝗤 ℒₒᵣ).models _ hφ
  case addAssoc => simp [FirstOrder.models_iff, inj, -val_inj, add_assoc]
  case addComm => simp [FirstOrder.models_iff, inj, -val_inj, add_comm]
  case mulAssoc => simp [FirstOrder.models_iff, inj, -val_inj, mul_assoc]
  case mulComm => simp [FirstOrder.models_iff, inj, -val_inj, mul_comm]
  case distr => simp [FirstOrder.models_iff, inj, -val_inj, mul_add]
  case ltTrans =>
    simpa [FirstOrder.models_iff, inj, ← val_lt, -val_inj, le_iff] using fun _ _ _ ↦ lt_trans
  case ltTri =>
    simpa [FirstOrder.models_iff, inj, ← val_lt, -val_inj, le_iff] using fun _ _ ↦ lt_trichotomy _ _
  case mulLtMul =>
    simpa [FirstOrder.models_iff, inj, ← val_lt, -val_inj, le_iff] using
      fun _ _ _ hxy hz ↦ mul_lt_mul_of_pos_right hxy hz
  case oneLeOfZeroLt =>
    simpa [FirstOrder.models_iff, inj, ← val_lt, -val_inj, le_iff] using fun _ hx ↦ by
      simpa using succ_le_iff_lt.2 hx
  case addEqOfLt =>
    suffices ∀ x y : h.model.N, h.val x < h.val y →
        ∃ z : h.model.N, z < y + 1 ∧ h.val x + h.val z = h.val y by
      simpa [FirstOrder.models_iff, inj, ← val_lt, -val_inj, le_iff,
        Semiformula.eval_bexsLTSucc] using this
    intro x y hxy
    obtain ⟨z, hz⟩ := le_iff_exists_add.1 hxy.le
    obtain ⟨z, rfl⟩ := h.exists_val (h.mem_of_le (h.val_mem y) (hz ▸ le_add_self))
    refine ⟨z, ?_, hz.symm⟩
    simpa [← val_lt, hz] using lt_succ_iff_le.2 (le_add_self (a := h.val z) (b := h.val x))
  all_goals simp [FirstOrder.models_iff, inj, ← val_lt, -val_inj, le_iff]

/-! ### Absoluteness of bounded formulas -/

/-- A term over the cut defines the restriction of a term function of `𝔐`. -/
private lemma exists_termFn {k : ℕ} (t : h.model.Term k) :
    ∃ f, TermFn (𝔐 := 𝔐) f ∧ ∀ v, f (h.val ∘ v) = h.val (termVal t v) := by
  induction t with
  | bvar i => exact ⟨_, .var i, fun v ↦ by simp⟩
  | fvar x => exact ⟨_, .const (h.val x), fun v ↦ by simp⟩
  | func f v ih =>
    choose g hg hgv using ih
    rcases f with _ | _ | _ | _
    · exact ⟨_, .const 0, fun _ ↦ rfl⟩
    · exact ⟨_, .const 1, fun _ ↦ rfl⟩
    · exact ⟨_, (hg 0).add (hg 1), fun w ↦ by simp only [hgv]; rfl⟩
    · exact ⟨_, (hg 0).mul (hg 1), fun w ↦ by simp only [hgv]; rfl⟩

/-- A term without the new first variable does not depend on its value. -/
private lemma termVal_bShift {k : ℕ} (t : h.model.Term k) (x : h.model.N)
    (v : Fin k → h.model.N) :
    termVal (Rew.bShift t) (x :> v) = termVal t v := by simp

/-- The inclusion, applied to a vector with a new first entry. -/
private lemma comp_cons {n : ℕ} (x : h.model.N) (v : Fin n → h.model.N) :
    h.val ∘ (x :> v) = h.val x :> h.val ∘ v := by
  funext i; cases i using Fin.cases <;> simp

/-- **Bounded formulas mean the same in the cut and in `𝔐`**: the relation that a bounded formula
defines over the cut is the restriction of a relation that a bounded formula defines in `𝔐`.

Proof: induction on the formula. A set parameter `X ∩ I` becomes `X`. A quantifier bounded by an
element of `I` ranges over elements of `I` only. -/
lemma exists_definable_of_isBounded {n : ℕ} {φ : h.model.Formula n} (hφ : IsBounded φ) :
    ∃ R, 𝔐.Definable (𝚺⁰ 0) R ∧ ∀ v, h.model.Realize φ v ↔ R (h.val ∘ v) := by
  induction hφ with
  | verum => exact ⟨_, .const True, fun v ↦ by simp [Realize]⟩
  | falsum => exact ⟨_, .const False, fun v ↦ by simp [Realize]⟩
  | @rel _ k R v =>
    choose g hg hgv using fun i ↦ h.exists_termFn (v i)
    rcases R with _ | _
    all_goals obtain ⟨t, u, rfl⟩ : ∃ t u, v = ![t, u] := ⟨v 0, v 1, Matrix.fun_eq_vec_two _⟩
    · exact ⟨_, .eq (hg 0) (hg 1), fun w ↦ by simp only [hgv, val_inj]; exact realize_eq⟩
    · exact ⟨_, .lt (hg 0) (hg 1), fun w ↦ by simp only [hgv, val_lt]; exact realize_lt⟩
  | @nrel _ k R v =>
    choose g hg hgv using fun i ↦ h.exists_termFn (v i)
    rcases R with _ | _
    all_goals obtain ⟨t, u, rfl⟩ : ∃ t u, v = ![t, u] := ⟨v 0, v 1, Matrix.fun_eq_vec_two _⟩
    · exact ⟨_, .ne (hg 0) (hg 1), fun w ↦ by
        simp only [hgv, ne_eq, val_inj]
        exact (realize_neg (φ := eqFormula t u)).trans (not_congr realize_eq)⟩
    · exact ⟨_, .not_of_alt (.lt (hg 0) (hg 1)), fun w ↦ by
        simp only [hgv, val_lt]
        exact (realize_neg (φ := ltFormula t u)).trans (not_congr realize_lt)⟩
  | bvar X => exact X.elim0
  | nbvar X => exact X.elim0
  | fvar X t =>
    obtain ⟨g, hg, hgv⟩ := h.exists_termFn t
    obtain ⟨_, Y, hY, rfl⟩ := X
    exact ⟨_, .mem hY hg, fun w ↦ by rw [hgv]; exact realize_mem⟩
  | nfvar X t =>
    obtain ⟨g, hg, hgv⟩ := h.exists_termFn t
    obtain ⟨_, Y, hY, rfl⟩ := X
    exact ⟨_, .not_mem hY hg, fun w ↦ by rw [hgv]; exact realize_nmem⟩
  | and _ _ ih₁ ih₂ =>
    obtain ⟨R₁, h₁, hR₁⟩ := ih₁
    obtain ⟨R₂, h₂, hR₂⟩ := ih₂
    exact ⟨_, h₁.and h₂, fun v ↦ by rw [realize_and, hR₁, hR₂]⟩
  | or _ _ ih₁ ih₂ =>
    obtain ⟨R₁, h₁, hR₁⟩ := ih₁
    obtain ⟨R₂, h₂, hR₂⟩ := ih₂
    exact ⟨_, h₁.or h₂, fun v ↦ by rw [realize_or, hR₁, hR₂]⟩
  | ball ht _ ih =>
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨R, hR, hRv⟩ := ih
    obtain ⟨g, hg, hgv⟩ := h.exists_termFn t
    refine ⟨_, .ball (P' := fun x v ↦ R (x :> v)) hg (hR.of_iff fun w ↦ by simp), fun v ↦ ?_⟩
    simp only [realize_ball, hRv, termVal_bShift, hgv, h.comp_cons]
    refine ⟨fun H x hx ↦ ?_, fun H x hx ↦ H _ hx⟩
    obtain ⟨x, rfl⟩ := h.exists_val (h.mem_of_lt (h.val_mem _) hx)
    exact H x hx
  | bexs ht _ ih =>
    obtain ⟨t, rfl⟩ := Rew.positive_iff.mp ht
    obtain ⟨R, hR, hRv⟩ := ih
    obtain ⟨g, hg, hgv⟩ := h.exists_termFn t
    refine ⟨_, .bexs (P' := fun x v ↦ R (x :> v)) hg (hR.of_iff fun w ↦ by simp), fun v ↦ ?_⟩
    simp only [realize_bexs, hRv, termVal_bShift, hgv, h.comp_cons]
    refine ⟨fun ⟨x, hx, H⟩ ↦ ⟨_, hx, H⟩, fun ⟨x, hx, H⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := h.exists_val (h.mem_of_lt (h.val_mem _) hx)
    exact ⟨x, hx, H⟩

/-- `exists_definable_of_isBounded` for `Σ⁰₀` predicates of one number. -/
private lemma exists_definablePred {P : h.model.N → Prop} (hP : h.model.DefinablePred (𝚺⁰ 0) P) :
    ∃ R, 𝔐.DefinablePred (𝚺⁰ 0) R ∧ ∀ x, P x ↔ R (h.val x) := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨R, hR, hφR⟩ := h.exists_definable_of_isBounded hφ.isBounded_of_zero
  refine ⟨fun x ↦ R ![x], hR.of_iff fun v ↦ ?_, fun x ↦ ?_⟩
  · exact iff_of_eq (congrArg R (Matrix.fun_eq_vec_one _))
  · exact ((hP ![x]).trans (hφR ![x])).trans (iff_of_eq (congrArg R (Matrix.fun_eq_vec_one _)))

/-- `exists_definable_of_isBounded` for `Σ⁰₀` relations of two numbers. -/
private lemma exists_definableRel {P : h.model.N → h.model.N → Prop}
    (hP : h.model.DefinableRel (𝚺⁰ 0) P) :
    ∃ R, 𝔐.DefinableRel (𝚺⁰ 0) R ∧ ∀ x y, P x y ↔ R (h.val x) (h.val y) := by
  obtain ⟨φ, hφ, hP⟩ := hP
  obtain ⟨R, hR, hφR⟩ := h.exists_definable_of_isBounded hφ.isBounded_of_zero
  refine ⟨fun x y ↦ R ![x, y], hR.of_iff fun v ↦ ?_, fun x y ↦ ?_⟩
  · exact iff_of_eq (congrArg R (Matrix.fun_eq_vec_two _))
  · exact ((hP ![x, y]).trans (hφR ![x, y])).trans
      (iff_of_eq (congrArg R (Matrix.fun_eq_vec_two _)))

/-! ### The model satisfies `RCA₀*` -/

/-- Bounded induction holds in the cut, by induction up to `a ∈ I` in `𝔐`. -/
lemma sigma00_induction : h.model.InductionScheme (𝚺⁰ 0) := by
  intro P hP h0 hs a
  obtain ⟨R, hR, hPR⟩ := h.exists_definablePred hP
  refine (hPR a).2 (RCA₀.induction (P := fun x ↦ x ≤ h.val a → R x) (fun _ ↦ (hPR 0).1 h0)
    (fun x ih hx ↦ ?_) (h.val a) (by rm_definability) le_rfl)
  obtain ⟨x, rfl⟩ := h.exists_val (h.mem_of_lt (h.val_mem a) (succ_le_iff_lt.1 hx))
  exact (hPR (x + 1)).1 (hs x ((hPR x).2 (ih (le_of_lt (succ_le_iff_lt.1 hx)))))

/-- The cut satisfies the part of `RCA₀*` without exponentiation and comprehension. -/
instance rca₀StarBase : RCA₀Star.Base h.model where
  basic := h.models_peanoMinus
  sigma00_induction := h.sigma00_induction

/-- Exponentiation is total in the cut.

Proof: the number `2ˣ` of `𝔐` is in the cut. It remains to show that the cut also takes it for `2ˣ`.
The bounded formula `y = 2ˣ`, read in the cut, defines the restriction of a relation `R` that a
bounded formula defines in `𝔐`. By induction on `z ≤ x` in `𝔐`, the relation `R` holds for `z` and
`2ᶻ`. -/
lemma exp_total (x : h.model.N) : ∃ y, Exponential x y := by
  obtain ⟨R, hR, hER⟩ := h.exists_definableRel (P := Exponential) (.of_firstOrder (by definability))
  obtain ⟨y, hy⟩ := h.exists_val (h.exp_mem (h.val_mem x))
  refine ⟨y, (hER x y).2 (hy ▸ RCA₀.induction (P := fun z ↦ z ≤ h.val x → R z (Exp.exp z))
    (fun _ ↦ ?_) (fun z ih hz ↦ ?_) (h.val x) (by rm_definability) le_rfl)⟩
  · simpa using (hER 0 1).1 (by simp)
  · obtain ⟨z, rfl⟩ := h.exists_val (h.mem_of_lt (h.val_mem x) (succ_le_iff_lt.1 hz))
    obtain ⟨w, hw⟩ := h.exists_val (h.exp_mem (h.val_mem z))
    have := ih (le_of_lt (succ_le_iff_lt.1 hz))
    rw [← hw, ← hER] at this
    have key := (hER (z + 1) (2 * w)).1 (Exponential.exponential_succ_mul_two.2 this)
    rwa [two_mul, val_add, val_add, val_one, hw, ← two_mul, ← exp_succ] at key

/-- **Underspill**: a bounded formula that holds for all numbers outside the cut holds for some
number in the cut, if the cut is proper.

Proof: otherwise the least number `c` that satisfies the formula is outside the cut. Then `c` is not
`0`, and `c - 1` is outside the cut as well. So `c - 1` satisfies the formula, a contradiction. -/
lemma exists_mem_of_notMem (h : IsExpCut I) {b : 𝔐.N} (hb : b ∉ I) {P : 𝔐.N → Prop}
    (hP : 𝔐.DefinablePred (𝚺⁰ 0) P) (hPI : ∀ c ∉ I, P c) : ∃ c ∈ I, P c := by
  obtain ⟨c, hc, hmin⟩ := RCA₀.least_number (P := P) (hPI b hb) hP.arithHier_zero
  by_contra hcon
  have hcI : c ∉ I := fun h ↦ hcon ⟨c, h, hc⟩
  rcases zero_or_succ c with rfl | ⟨d, rfl⟩
  · exact hcI h.zero_mem
  · exact hmin d (lt_add_one d) (hPI d fun hd ↦ hcI (h.add_mem hd h.one_mem))

/-- **Bounding for bounded formulas in a proper cut**: if every `x < a` has a witness `y` with
`P x y`, where `P` is bounded, then some number `c` of the cut is above a witness for every `x < a`.

Proof: every number outside the cut is above all witnesses. By underspill, some number in the cut is
above a witness for every `x < a`. -/
lemma bPi0_zero {b : 𝔐.N} (hb : b ∉ I) : BPi0 0 h.model := by
  intro P hP a hPa
  obtain ⟨R, hR, hPR⟩ := h.exists_definableRel hP.arithHier_zero
  obtain ⟨c, hc, hRc⟩ := h.exists_mem_of_notMem hb
    (P := fun c ↦ ∀ x < h.val a, ∃ y < c, R x y) (by rm_definability) fun c hc x hx ↦ by
      obtain ⟨x, rfl⟩ := h.exists_val (h.mem_of_lt (h.val_mem a) hx)
      obtain ⟨y, hy⟩ := hPa x hx
      exact ⟨_, lt_of_not_ge fun hcy ↦ hc (h.mem_of_le (h.val_mem y) hcy), (hPR x y).1 hy⟩
  obtain ⟨c, rfl⟩ := h.exists_val hc
  refine ⟨c, fun x hx ↦ ?_⟩
  obtain ⟨y, hy, hR⟩ := hRc _ hx
  obtain ⟨y, rfl⟩ := h.exists_val (h.mem_of_lt (h.val_mem c) hy)
  exact ⟨y, hy, (hPR x y).2 hR⟩

/-- `Δ⁰₁` comprehension holds in a proper cut.

Proof: by the normal form, `P x` says that some `y` in the cut satisfies a bounded formula `R x y`,
and `¬P x` that some `z` in the cut satisfies a bounded formula `S x z`. Let `b` be outside the cut.
The set of all `x` such that `R x y` holds for some `y < b` and `S x z` for no `z ≤ y` is a set of
`𝔐`. For `x` in the cut, it contains `x` iff `P x`:

* If `P x`, then a witness `y` in the cut is below `b`, and no `z ≤ y` satisfies `S x z`, because
  such a `z` would be in the cut.
* If `¬P x`, then every `y` with `R x y` is outside the cut, so it is above a witness `z` of
  `¬P x`. -/
lemma delta01_comprehension {b : 𝔐.N} (hb : b ∉ I) : h.model.DeltaComprehensionScheme 1 := by
  have key {P : h.model.N → Prop} (hP : h.model.DefinablePred (𝚺⁰ 1) P) :
      ∃ R, 𝔐.DefinableRel (𝚺⁰ 0) R ∧ ∀ x, P x ↔ ∃ y, R (h.val x) (h.val y) := by
    obtain ⟨θ, hθ, hPθ⟩ := SigmaNormalForm.of_definable (h.bPi0_zero hb) hP
    obtain ⟨R, hR, hθR⟩ := h.exists_definableRel (P := fun x y ↦ θ ![y, x]) <|
      (hθ.arithHier_zero.comp (t := ![fun v ↦ v 1, fun v ↦ v 0])
        (Fin.forall_fin_two.2 ⟨.var 1, .var 0⟩)).of_iff fun v ↦
          iff_of_eq (congrArg θ (Matrix.fun_eq_vec_two _))
    exact ⟨R, hR, fun x ↦ (hPθ ![x]).trans (exists_congr fun y ↦ hθR x y)⟩
  intro P hP hP'
  obtain ⟨R, hR, hPR⟩ := key hP
  obtain ⟨S, hS, hPS⟩ := key (P := (¬P ·)) (Definable.not_sigma hP')
  refine h.mem_sets.2 ⟨{x | ∃ y < b, R x y ∧ ∀ z ≤ y, ¬S x z}, RCA₀.setOf_mem, ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (hPR x).1 hx
    refine ⟨h.val y, lt_of_not_ge fun h' ↦ hb (h.mem_of_le (h.val_mem y) h'), hy, fun z hz hS ↦ ?_⟩
    obtain ⟨z, rfl⟩ := h.exists_val (h.mem_of_le (h.val_mem y) hz)
    exact (hPS x).2 ⟨z, hS⟩ hx
  · rintro ⟨y, -, hy, hyS⟩
    by_contra hx
    obtain ⟨z, hz⟩ := (hPS x).1 hx
    obtain ⟨y, rfl⟩ := h.exists_val
      (h.mem_of_lt (h.val_mem z) (lt_of_not_ge fun h' ↦ hyS _ h' hz))
    exact hx ((hPR x).2 ⟨y, hy⟩)

/-- **A proper exponential cut of a model of `RCA₀` is a model of `RCA₀*`**
([SimpsonSmith1986]). -/
theorem rca₀Star {b : 𝔐.N} (hb : b ∉ I) : RCA₀Star h.model where
  exp_total := h.exp_total
  delta01_comprehension := h.delta01_comprehension hb

/-- The inclusion preserves pairing. -/
@[simp] lemma val_pair (x y : h.model.N) : h.val ⟪x, y⟫ = ⟪h.val x, h.val y⟫ := by
  unfold pair
  by_cases hxy : x < y
  · rw [ite_eq_left hxy, ite_eq_left (h.val_lt.2 hxy)]; rfl
  · rw [ite_eq_right hxy, ite_eq_right (h.val_lt.not.2 hxy)]; rfl

/-- If the cut satisfies `Σ⁰₁` induction, then this induction can prove `f n ∈ I` for all `n ∈ I`,
where `f` is a function of `𝔐`. The reason is that `f n ∈ I` says that `f n` exists in the cut,
which is a `Σ⁰₁` condition on `n`. -/
lemma mem_of_iSigma0_one (hI : ISigma0 1 h.model) {f : 𝔐.N → 𝔐.N} (hf : f ∈ 𝔐.funs)
    (h0 : f 0 ∈ I) (hs : ∀ n ∈ I, f n ∈ I → f (n + 1) ∈ I) {a : 𝔐.N} (ha : a ∈ I) : f a ∈ I := by
  have hG : h.val ⁻¹' graph f ∈ h.model.sets := ⟨_, hf, rfl⟩
  have hiff (n : h.model.N) : (∃ y, ⟪n, y⟫ ∈ h.val ⁻¹' graph f) ↔ f (h.val n) ∈ I := by
    simp only [Set.mem_preimage, val_pair, pair_mem_graph]
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ h.val_mem y, fun hn ↦ h.exists_val hn⟩
  obtain ⟨a, rfl⟩ := h.exists_val ha
  refine (hiff a).1 (hI (fun n ↦ ∃ y, ⟪n, y⟫ ∈ h.val ⁻¹' graph f) ?_ ((hiff 0).2 h0)
    (fun n hn ↦ (hiff (n + 1)).2 (hs _ (h.val_mem n) ((hiff n).1 hn))) a)
  generalize h.val ⁻¹' graph f = G at hG
  rm_definability

end IsExpCut

/-! ## The cut of a tower of exponentials -/

section Tower

variable [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N}

/-- A tower of exponentials, a function `f` with `f (n + 1) = 2^(f n)`, is monotone. -/
private lemma tower_mono (hf : f ∈ 𝔐.funs) (hs : ∀ n, f (n + 1) = Exp.exp (f n)) {n m : 𝔐.N}
    (hnm : n ≤ m) : f n ≤ f m := by
  have := DefinableFn.of_mem_funs hf
  obtain ⟨d, rfl⟩ := le_iff_exists_add.1 hnm
  refine RCA₀.induction (P := fun d ↦ f n ≤ f (n + d)) (by simp) (fun d hd ↦ ?_) d
  rw [← add_assoc, hs]
  exact hd.trans (lt_exp _).le

/-- For a tower of exponentials `f (n + 1) = 2^(f n)`, the numbers below `f n` for some standard `n`
form an exponential cut. -/
lemma isExpCut_tower (hs : ∀ n, f (n + 1) = Exp.exp (f n)) :
    IsExpCut {x | ∃ n : ℕ, x < f (n : 𝔐.N)} := by
  have hs' (n : ℕ) : f ((n + 1 : ℕ) : 𝔐.N) = Exp.exp (f (n : 𝔐.N)) := by
    rw [Nat.cast_add, Nat.cast_one, hs]
  constructor
  · exact ⟨1, by rw [← Nat.zero_add 1, hs']; exact exp_pos _⟩
  · exact fun ⟨n, hn⟩ hxy ↦ ⟨n, hxy.trans hn⟩
  · exact fun ⟨n, hn⟩ ↦ ⟨n + 1, by rw [hs']; exact exp_monotone.2 hn⟩

/-- **A model of `RCA₀*` and `Σ⁰₁` bounding without `Σ⁰₁` induction**, from a model `𝔐` of `RCA₀`
with a nonstandard number `a`.

Proof: let `f 0 = a` and `f (n + 1) = 2^(f n)`, and take the cut of the numbers below `f n` for some
standard `n`. It is proper, because `f a` is not in it: every standard `n` is below `a`, so
`f n ≤ f a`. Hence the cut is a model of `RCA₀*` and `BΣ⁰₁`. With `Σ⁰₁` induction, `f n`
would be in the cut for every `n` in the cut, in particular for `n = a`. -/
theorem exists_rca₀Star_not_iSigma0_one {a : 𝔐.N} (ha : ∀ n : ℕ, a ≠ n) :
    ∃ 𝔑 : Model.{u}, RCA₀Star 𝔑 ∧ BSigma0 1 𝔑 ∧ ¬ISigma0 1 𝔑 := by
  obtain ⟨f, hf, hf0, hs⟩ := RCA₀.primrec a (g := fun _ y ↦ Exp.exp y)
  have h := isExpCut_tower hs
  have hfa : f a ∉ {x | ∃ n : ℕ, x < f (n : 𝔐.N)} := by
    rintro ⟨n, hn⟩
    refine (tower_mono hf hs (le_of_not_gt fun hlt ↦ ?_)).not_gt hn
    obtain ⟨m, hm⟩ := eq_nat_of_lt_nat hlt
    exact ha m hm
  have ha1 : a < f (1 : ℕ) := by
    have := lt_exp (f 0)
    rwa [← hs, hf0, zero_add, ← Nat.cast_one] at this
  refine ⟨h.model, h.rca₀Star hfa, bSigma0_succ_iff_bPi0.2 (h.bPi0_zero hfa), fun hI ↦ hfa ?_⟩
  refine h.mem_of_iSigma0_one hI hf ⟨1, by rw [hf0]; exact ha1⟩ (fun n _ hn ↦ ?_) ⟨1, ha1⟩
  rw [hs]
  exact h.exp_mem hn

end Tower

end Model

/-- **Over `RCA₀*`, `Σ⁰₁` bounding does not prove `Σ⁰₁` induction**: some
exponential cut of a nonstandard model of `RCA₀` satisfies `RCA₀*` and `BΣ⁰₁`, but not `IΣ⁰₁`. -/
theorem not_rca₀Star_and_bSigma0_one_entails_iSigma0_one :
    ¬((fun 𝔐 ↦ RCA₀Star 𝔐 ∧ BSigma0 1 𝔐) ⊨ₛ ISigma0 1) := by
  obtain ⟨𝔐, _, -, a, ha⟩ := exists_nonstandard_rca₀_not_con
  obtain ⟨𝔑, h, hB, hI⟩ := Model.exists_rca₀Star_not_iSigma0_one (𝔐 := 𝔐) (a := a)
    fun n ↦ numeral_eq_natCast_app (M := 𝔐.N) n ▸ ha n
  exact not_entails_of_model 𝔑 ⟨h, hB⟩ hI

/-- **`RCA₀*` does not prove `Σ⁰₁` induction**: some model of `RCA₀*`, an exponential cut of a
nonstandard model of `RCA₀`, does not satisfy it. -/
theorem not_rca₀Star_entails_iSigma0_one : ¬(@RCA₀Star ⊨ₛ ISigma0 1) := fun h ↦
  not_rca₀Star_and_bSigma0_one_entails_iSigma0_one fun 𝔐 h𝔐 ↦ h 𝔐 h𝔐.1

/-- **`RCA₀*` does not prove `RCA₀`**, as `RCA₀` includes `Σ⁰₁` induction. -/
theorem not_rca₀Star_entails_rca₀ : ¬(@RCA₀Star ⊨ₛ RCA₀) := fun h ↦
  not_rca₀Star_entails_iSigma0_one fun 𝔐 h𝔐 ↦ have := h 𝔐 h𝔐; iSigma0_one 𝔐

end ReverseMath
