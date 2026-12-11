module

public import ReverseMath.Principles.SigmaSep
public import ReverseMath.OmegaModel.Basic
public import ReverseMath.OmegaModel.Computable

/-!
# `REC` is not a model of `WKL₀`

`REC`, the computable sets, does not satisfy `Σ⁰₁` separation, hence is not a model of
[`WKL₀`](##ReverseMath.WKL₀). This proves a theorem of Friedman: [`RCA₀`](##ReverseMath.RCA₀) does
not prove weak König's lemma ([Friedman1975]; [Hirschfeldt2014], Theorem 4.20; [Simpson2009], Remark
I.10.2).

## Main results

* `Model.not_sigma01Sep_rec`: `Σ⁰₁` separation fails in `REC`.
* `Model.not_wkl₀_rec`: `REC` is not a model of `WKL₀`.
* `not_rca₀_entails_wkl₀`: `¬(RCA₀ ⊨ₛ WKL₀)`, that is, some model of `RCA₀` fails `WKL₀`
  ([`Entails`](##ReverseMath.Entails)); Friedman's theorem.

## Implementation notes

The two sets `{e | φₑ(e) = 0}` and `{e | φₑ(e) = 1}` are computably enumerable, disjoint and
computably inseparable. If a computable `X` separated them, the index `e` of the
characteristic function of `X` would satisfy `e ∈ X ↔ φₑ(e) = 1 ↔ e ∉ X`. So `Σ⁰₁` separation
fails in `REC`. Because `WKL₀` proves `Σ⁰₁` separation
([`Principles.SigmaSep`](##ReverseMath.Principles.SigmaSep)), `REC` is not a model of `WKL₀`.

This route avoids the Kleene tree. Mathlib provides the computability theory (codes,
`Nat.Partrec.Code.eval`), and Foundation's representation theorem turns computably enumerable
sets into `Σ₁` definitions.

## See also

* [`OmegaModel.Computable`](##ReverseMath.OmegaModel.Computable): `REC` and its basic properties.
* [`OmegaModel.ScottIdeal`](##ReverseMath.OmegaModel.ScottIdeal): an ω-model of `WKL₀` that is not
  a model of `ACA₀`.

## References

* [Friedman1975]
* [Hirschfeldt2014]
* [Simpson2009]
-/

@[expose] public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace Model

open Encodable Denumerable
open Nat.Partrec (Code)
open Nat.Partrec.Code (eval eval_part exists_code)

/-- The relation `k ∈ f a` of a partial recursive function `f` is r.e. -/
private lemma rePred_mem {α : Type*} [Primcodable α] {f : α →. ℕ} (hf : Partrec f) (k : ℕ) :
    REPred fun a ↦ k ∈ f a := by
  have hk : REPred (· = k) := (Primrec.eq.comp .id (.const k)).computablePred.to_re
  refine (hf.bind (hk.comp Computable.snd).to₂).dom_re.of_eq fun _ ↦ ?_
  simp [Part.dom_iff_mem]

/-- The set of indices `e` with `φₑ(e) = k` is `Σ⁰₁`-definable in `REC`. -/
private lemma definablePred_diag (k : ℕ) :
    REC.DefinablePred (𝚺⁰ 1) fun e ↦ k ∈ eval (ofNat Code e) e :=
  Definable.of_firstOrder <| rePred_iff_sigma1.mp <|
    rePred_mem (eval_part.comp (Computable.ofNat Code) .id) k

/-- `Σ⁰₁` separation fails in `REC`: computably inseparable c.e. sets exist. -/
theorem not_sigma01Sep_rec : ¬Sigma01Sep REC := by
  intro h
  -- `X` separates `{e | φₑ(e) = 0}` from `{e | φₑ(e) = 1}`.
  obtain ⟨X, ⟨_, hX⟩, h₀, h₁⟩ := h _ _ (definablePred_diag 0) (definablePred_diag 1)
    fun _ h₀ h₁ ↦ zero_ne_one (Part.mem_unique h₀ h₁)
  -- The code `c` computes `n ↦ if n ∈ X then 1 else 0`. Its index `e = encode c` satisfies
  -- `e ∈ X ↔ φₑ(e) = 1 ↔ e ∉ X`.
  obtain ⟨c, hc⟩ := exists_code.1 <| Partrec.nat_iff.1 <|
    (Computable.cond hX (.const 1) (.const 0)).partrec
  by_cases he : encode c ∈ X
  · exact h₁ _ (by simp [hc, he]) he
  · exact he (h₀ _ (by simp [hc, he]))

/-- `REC` is not a model of `WKL₀` ([Simpson2009], Remark I.10.2). -/
theorem not_wkl₀_rec : ¬WKL₀ REC := fun _ ↦ not_sigma01Sep_rec WKL₀.sigma01Sep

end Model

/-- **`RCA₀` does not prove weak König's lemma** ([Friedman1975]; [Hirschfeldt2014], Theorem
4.20). -/
theorem not_rca₀_entails_wkl₀ : ¬(RCA₀ ⊨ₛ WKL₀) :=
  not_entails_of_model Model.REC inferInstance Model.not_wkl₀_rec

end ReverseMath
