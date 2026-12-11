module

public import ReverseMath.NonstandardModel.Incompleteness
public import ReverseMath.OmegaModel.Arith
public import ReverseMath.Principles.IteratedJump

/-!
# `ACA₀`, `ACA₀′` and `ACA₀⁺` are different

`ACA₀′` is [`ACA₀`](##ReverseMath.ACA₀) plus the existence of the first `n` Turing jumps of every
set, for every number `n` of the model. `ACA₀⁺` is `ACA₀` plus the existence of the `ω`-jump of
every set, which contains all its jumps
([`Principles.IteratedJump`](##ReverseMath.Principles.IteratedJump)). This file proves that `ACA₀`
does not prove `ACA₀′`, and that `ACA₀′` does not prove `ACA₀⁺` ([DzhafarovMummert2022],
Propositions 5.6.6 and 5.6.9).

All sets of the two countermodels are arithmetical. By Post's theorem, an arithmetical set of a
model is Turing reducible to `∅⁽𝑞⁾` for some *standard* `q`, one of the numbers `0, 1, 2, …`. The
next jump `∅⁽𝑞⁺¹⁾` is not, so no set of the countermodels contains all standard jumps of `∅`
([`RCA₀.not_arith_of_isJumpSeq`](##ReverseMath.RCA₀.not_arith_of_isJumpSeq)).

* **`ACA₀ ⊬ ACA₀′`.** The countermodel consists of a nonstandard model of Peano arithmetic `𝗣𝗔` and
  its first-order definable sets. Let `n` be a nonstandard number. The sequence `∅, ∅′, …, ∅⁽ⁿ⁾`
  contains all standard jumps, because every standard number is below `n`. So it is not a set of the
  model, and `ACA₀′` fails.
* **`ACA₀′ ⊬ ACA₀⁺`.** The countermodel is `ARITH`, the ω-model of the arithmetical sets. It
  satisfies `ACA₀′`, because in an ω-model every `n` is standard, and for standard `n` the first `n`
  jumps exist by `ACA₀`. The `ω`-jump of `∅` contains all standard jumps, so it is not a set of
  `ARITH`.

The first separation needs a nonstandard model: `ACA₀` and `ACA₀′` have the same ω-models.

## Main results

* `Model.not_mem_arithSets_of_isJumpSeq`: in a model of `𝗣𝗔`, a set that contains all standard jumps
  of `∅` is not first-order definable.
* `Model.aca₀Prime_omega`: every ω-model of `ACA₀` is a model of `ACA₀′`.
* `not_aca₀_entails_aca₀Prime`: `¬(ACA₀ ⊨ₛ ACA₀′)`, that is, some model of `ACA₀` fails `ACA₀′`
  ([`Entails`](##ReverseMath.Entails)).
* `not_aca₀Prime_entails_aca₀Plus`: `¬(ACA₀′ ⊨ₛ ACA₀⁺)`.

## See also

* [`NonstandardModel.Peano`](##ReverseMath.NonstandardModel.Peano): the model of `ACA₀` built from a
  model of `𝗣𝗔`.
* [`OmegaModel.Arith`](##ReverseMath.OmegaModel.Arith): `ARITH` is a model of `ACA₀`, but not of
  `ATR₀`.

## References

* [DzhafarovMummert2022]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

open Model

/-- In a model `M` of `𝗣𝗔`, a set whose columns include all standard jumps of `∅` is not first-order
definable. -/
theorem Model.not_mem_arithSets_of_isJumpSeq {M : Type u} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* 𝗣𝗔]
    {Y : Set M} (h : ∀ q : ℕ, IsJumpSeq (𝔐 := ofFirstOrderArith M) (q : M) ∅ Y) :
    Y ∉ arithSets M := by
  intro hY
  obtain ⟨s, hs⟩ := id hY
  refine RCA₀.not_arith_of_isJumpSeq (𝔐 := ofFirstOrderArith M) hY h ?_
  have : ((ofFirstOrderArith M).withSets {∅}).DefinablePred (𝚺⁰ s) (· ∈ Y) :=
    Definable.of_firstOrder hs
  exact this.arith_of_arithHier

/-- **`ACA₀` does not prove `ACA₀′`** ([DzhafarovMummert2022], Proposition 5.6.6). The countermodel
consists of a nonstandard model of `𝗣𝗔` and its first-order definable sets. For a nonstandard `n`,
the sequence of the first `n` jumps of `∅` is not among them. -/
theorem not_aca₀_entails_aca₀Prime : ¬(ACA₀ ⊨ₛ ACA₀Prime) := by
  -- any nonstandard model of `𝗣𝗔` works; the incompleteness theorem provides one, because a model
  -- in which `Con(𝗣𝗔)` fails is nonstandard
  obtain ⟨M, _, hM, hcon⟩ := exists_model_not_con 𝗣𝗔
  have : M↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := models_of_subtheory hM
  obtain ⟨n, hn⟩ := exists_nonstandard_of_not_models (M := M) (consistent_nat 𝗣𝗔) hcon
  refine not_entails_of_model (ofFirstOrderArith M) inferInstance fun h ↦ ?_
  obtain ⟨Y, hY, hJ⟩ := h.exists_isJumpSeq ∅ RCA₀.empty_mem n
  refine not_mem_arithSets_of_isJumpSeq (fun q ↦ hJ.mono (le_of_not_gt fun h ↦ ?_)) hY
  obtain ⟨m, rfl⟩ := eq_nat_of_lt_nat h
  exact hn m (numeral_eq_natCast_app m).symm

/-- Every ω-model of `ACA₀` is a model of `ACA₀′`: all its numbers `n` are standard, and for
standard `n` the first `n` jumps exist by `ACA₀`. -/
theorem Model.aca₀Prime_omega {𝓢 : Set (Set ℕ)} [ACA₀ (omega 𝓢)] : ACA₀Prime (omega 𝓢) :=
  ⟨fun _ hX n ↦ by simpa using ACA₀.exists_isJumpSeq_natCast (𝔐 := omega 𝓢) hX n⟩

/-- **`ACA₀′` does not prove `ACA₀⁺`** ([DzhafarovMummert2022], Proposition 5.6.9). The countermodel
is the ω-model `ARITH` of the arithmetical sets, which does not contain the `ω`-jump of `∅`. -/
theorem not_aca₀Prime_entails_aca₀Plus : ¬(ACA₀Prime ⊨ₛ ACA₀Plus) :=
  not_entails_of_model ARITH aca₀Prime_omega fun h ↦
    have ⟨_, hY, hJ⟩ := h.exists_isOmegaJump ∅ (RCA₀.empty_mem (𝔐 := ARITH))
    not_mem_arithSets_of_isJumpSeq (M := ℕ) (fun q ↦ by simpa using hJ.isJumpSeq q) hY

end ReverseMath
