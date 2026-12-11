module

public import ReverseMath.Numbers.RealSeq
public import ReverseMath.Principles.ACA
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Sequential completeness of the reals

Every Cauchy sequence of reals converges. Over [`RCA₀`](##ReverseMath.RCA₀) this is equivalent to
arithmetical comprehension ([Simpson2009], Theorem III.2.2); this file proves the direction from
[`ACA`](##ReverseMath.ACA). The reversal is in
[`Principles.Analysis`](##ReverseMath.Principles.Analysis).

## Main definitions

* `CauchyComplete 𝔐`: every Cauchy sequence of reals of the model converges.

## Main results

* `RCA₀.cauchyComplete_of_aca`: `ACA` proves `CauchyComplete`.

## Implementation notes

* The least moduli of Cauchy convergence form a function by arithmetical comprehension. They speed
  `x` up to a fast Cauchy sequence, whose limit is `RealSeq.fastLim`. [Simpson2009] instead derives
  completeness from the Bolzano–Weierstrass theorem (Theorem III.2.2, (2) → (3)).

## References

* [Simpson2009]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

section Principles

variable (𝔐 : Model.{u}) [RCA₀ 𝔐]

/-- Sequential completeness: every Cauchy sequence of reals of the model converges ([Simpson2009],
Theorem III.2.2 (3)). -/
def CauchyComplete : Prop := ∀ x : RealSeq 𝔐, x.Cauchy → ∃ L, x.Converges L

end Principles

namespace RCA₀

variable {𝔐 : Model.{u}} [RCA₀ 𝔐]

/-! ### Arithmetical comprehension proves sequential completeness -/

/-- `N` is a modulus of Cauchy convergence of `x` for `2⁻ᵏ`: `|x_n - x_n'| ≤ 2⁻ᵏ` for
`n, n' ≥ N`. -/
private def CauchyMod (x : RealSeq 𝔐) (k N : 𝔐.N) : Prop :=
  ∀ n n', N ≤ n → N ≤ n' → (x.row n).DistLe (x.row n') (QCode.twoInvPow k)

/-- `CauchyMod` at the level of codes, which makes it arithmetical in `x`. -/
private lemma cauchyMod_iff_code (x : RealSeq 𝔐) (k N : 𝔐.N) : CauchyMod x k N ↔
    ∀ n n', N ≤ n → N ≤ n' → ∀ m, qLe (qAbs (qSub (x.seq ⟪n, m⟫) (x.seq ⟪n', m⟫)))
      (qAdd (qInvPow2 k) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) :=
  forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ imp_congr_right fun _ ↦
    ModelReal.distLe_iff_code (qValid_qInvPow2 k)

/-- **Least moduli**: with `ACA`, a Cauchy sequence has moduli `g k` of convergence for `2⁻ᵏ` that
form an increasing function `g` of the model. The set of pairs `⟪k, N⟫` with `CauchyMod x k N`
exists by arithmetical comprehension, and `g k` is the least `N` in it. -/
private lemma exists_leastModulus (hA : ACA 𝔐) {x : RealSeq 𝔐} (hx : x.Cauchy) :
    ∃ g ∈ 𝔐.funs, (∀ k, CauchyMod x k (g k)) ∧ ∀ k i, g k ≤ g (k + i) := by
  have := x.mem_funs
  obtain ⟨Z, hZ, hZmem⟩ : ∃ Z ∈ 𝔐.sets, ∀ k N, ⟪k, N⟫ ∈ Z ↔ CauchyMod x k N := by
    refine ⟨{p | CauchyMod x (π₁ p) (π₂ p)}, hA _ ?_, fun k N ↦ by simp⟩
    simp only [cauchyMod_iff_code]
    rm_definability
  have hleast (k : 𝔐.N) : ∃ N, ⟪k, N⟫ ∈ Z ∧ ∀ N' < N, ⟪k, N'⟫ ∉ Z := by
    obtain ⟨N, hN⟩ := hx k
    exact RCA₀.least_number (P := fun N ↦ ⟪k, N⟫ ∈ Z) ((hZmem k N).2 hN)
  choose g hg hgmin using hleast
  have hgMod (k : 𝔐.N) : CauchyMod x k (g k) := (hZmem k (g k)).1 (hg k)
  refine ⟨g, RCA₀.fun_mem (hf := RCA₀.definableFn_of_least
    (P := fun k N ↦ ⟪k, N⟫ ∈ Z) hg hgmin), hgMod, fun k i ↦ ?_⟩
  by_contra h
  push Not at h
  refine hgmin k _ h ((hZmem _ _).2 fun n n' hn hn' ↦ ?_)
  exact ((hgMod (k + i)) n n' hn hn').mono (QCode.twoInvPow_antitone (by simp))

/-- `ACA` proves that Cauchy sequences converge: the moduli `g k` of `exists_leastModulus` speed `x`
up to the fast Cauchy sequence `n ↦ x_(g n)`, whose limit `fastLim` is the limit of `x`. -/
theorem cauchyComplete_of_aca (hA : ACA 𝔐) : CauchyComplete 𝔐 := by
  intro x hx
  obtain ⟨g, hgfn, hgMod, hgmono⟩ := exists_leastModulus hA hx
  set y := x.comp g hgfn with hy
  have hyrow := x.distLe_row_comp g hgfn
  have hyfast : y.FastCauchy := fun k i m ↦ by
    have := hgMod k (g k) (g (k + i)) le_rfl (hgmono k i) m
    simpa only [RealSeq.row_val, hy, RealSeq.val_comp] using this
  refine ⟨RealSeq.fastLim y hyfast, fun k ↦ ⟨g (k + 1), fun n hn ↦ ?_⟩⟩
  have h1 := hgMod (k + 1) n (g (k + 1)) hn le_rfl
  have h2 := (hyrow (k + 1) _ _).1 (RealSeq.distLe_fastLim hyfast (k + 1))
  refine (h1.trans h2).mono (le_of_eq ?_)
  rw [QCode.twoInvPow_succ]
  ring

end RCA₀

end ReverseMath
