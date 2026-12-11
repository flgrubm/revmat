module

public import ReverseMath.Principles.ACA
public import ReverseMath.Principles.Trees

/-!
# Pre-homogeneous sequences in `ACA₀`

The construction behind Ramsey's theorem in `ACA₀`: an increasing sequence `x₀ < x₁ < ⋯` built as
the leftmost path through the *good* finite sequences. It is used for pairs
([`Principles.RamseyACA`](##ReverseMath.Principles.RamseyACA)) and for triples
([`Principles.RamseyTriples`](##ReverseMath.Principles.RamseyTriples)), and is stated for an
abstract notion of pre-homogeneity. The construction is that of [Hirschfeldt2014], §6.1 (version 2);
carrying it out in `ACA₀` is Exercise 6.8 there, after Simpson.

## Main results

* `ACA₀.exists_preHomPath`: given a notion `Ok` of pre-homogeneous finite sequences, with the
  conditions on a new entry `y` given by a relation `A σ y`, there is an increasing function of
  the model all of whose initial segments are `Ok`.
* `ACA₀.exists_iterated_color`: pigeonhole for finitely many colorings of one infinite set.

## Implementation notes

* A finite sequence `σ` is *good* if it is `Ok` and has unboundedly many one-point extensions
  `σ ⁀' y` that are `Ok`, that is, unboundedly many `y` with `A σ y`.
* The good sequences form a set by arithmetical comprehension. Every good `σ` has a good
  extension `σ ⁀' x`. By the pigeonhole hypothesis `hpig`, some `x` among the extensions has
  infinitely many larger extensions `z` that *agree* with `x` (`Agree σ x z`); the hypothesis
  `hcomb` says that these `z` are extensions of `σ ⁀' x`.
* The leftmost path through the good sequences
  ([`RCA₀.exists_isFunPath`](##ReverseMath.RCA₀.exists_isFunPath)) is the required function.

## References

* [Hirschfeldt2014]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

namespace ACA₀

variable {𝔐 : Model.{u}} [ACA₀ 𝔐]

/-- **Iterated pigeonhole in `ACA₀`**: let `h ⟪i, y⟫ < k` for `y` in the infinite set `Y`, a family
of colorings `y ↦ h ⟪i, y⟫`, one for each `i`. Then for every `l` some `x ∈ Y` has infinitely many
larger `z ∈ Y` with `h ⟪i, z⟫ = h ⟪i, x⟫` for all `i < l`.

Proof: by arithmetical induction on `l`. The set of these `z` for `l` is infinite; the pigeonhole
principle ([`ACA₀.exists_infinite_color`](##ReverseMath.ACA₀.exists_infinite_color)) for
`y ↦ h ⟪l, y⟫` on this set gives the step to `l + 1`. -/
theorem exists_iterated_color {Y : Set 𝔐.N} (hY : Y ∈ 𝔐.sets) (hinf : IsInfinite Y)
    {h : 𝔐.N → 𝔐.N} (hh : h ∈ 𝔐.funs) {k : 𝔐.N} (hk : ∀ i, ∀ y ∈ Y, h ⟪i, y⟫ < k) (l : 𝔐.N) :
    ∃ x ∈ Y, IsInfinite {z | z ∈ Y ∧ x < z ∧ ∀ i < l, h ⟪i, z⟫ = h ⟪i, x⟫} := by
  have hhd := Model.DefinableFn.of_mem_funs hh
  refine ACA₀.induction (P := fun l ↦ ∃ x ∈ Y, IsInfinite {z | z ∈ Y ∧ x < z ∧
    ∀ i < l, h ⟪i, z⟫ = h ⟪i, x⟫}) ?_ (fun l ⟨x, hxY, hxinf⟩ ↦ ?_) l
  · obtain ⟨x, hxY, -⟩ := hinf 0
    refine ⟨x, hxY, fun m ↦ ?_⟩
    obtain ⟨z, hzY, hz⟩ := hinf (max m x)
    exact ⟨z, ⟨hzY, (le_max_right m x).trans_lt hz, fun i hi ↦ absurd hi (by simp)⟩,
      (le_max_left m x).trans_lt hz⟩
  · have hYl : {z | z ∈ Y ∧ x < z ∧ ∀ i < l, h ⟪i, z⟫ = h ⟪i, x⟫} ∈ 𝔐.sets :=
      ACA₀.setOf_mem
    have hg : (fun z ↦ h ⟪l, z⟫) ∈ 𝔐.funs := RCA₀.fun_mem (by rm_definability)
    obtain ⟨x', hx'Y, hx'inf⟩ := ACA₀.exists_infinite_color hYl hxinf hg
      (k := k) fun y hy ↦ hk l y hy.1
    refine ⟨x', hx'Y.1, fun m ↦ ?_⟩
    obtain ⟨z, ⟨hzY, hx'z, hzg⟩, hmz⟩ := hx'inf m
    refine ⟨z, ⟨hzY.1, hx'z, fun i hi ↦ ?_⟩, hmz⟩
    rcases (lt_succ_iff_le.1 hi).lt_or_eq with hi | rfl
    · exact (hzY.2.2 i hi).trans (hx'Y.2.2 i hi).symm
    · exact hzg

/-- A finite sequence `σ` is good for `Ok` and `A`: it is `Ok`, and has unboundedly many
one-point extensions `σ ⁀' y` with `A σ y`. -/
private def Good (Ok : 𝔐.N → Prop) (A : 𝔐.N → 𝔐.N → Prop) (σ : 𝔐.N) : Prop :=
  Seq σ ∧ Ok σ ∧ ∀ m, ∃ y, A σ y ∧ m < y

/-- Every good sequence `σ` has a good one-point extension `σ ⁀' x`: by pigeonhole (`hpig`) some
`x` with `A σ x` has infinitely many larger `z` with `A σ z` that agree with `x`, and these are
extensions of `σ ⁀' x` (`hcomb`). -/
private lemma exists_good_child {Ok : 𝔐.N → Prop} {A : 𝔐.N → 𝔐.N → Prop}
    {Agree : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hA : 𝔐.DefinableRel .arith A)
    (hext : ∀ σ y : 𝔐.N, Seq σ → (Ok (σ ⁀' y) ↔ Ok σ ∧ A σ y))
    (hpig : ∀ σ : 𝔐.N, Seq σ → Ok σ → ∀ Y ∈ 𝔐.sets, IsInfinite Y → (∀ y ∈ Y, A σ y) →
      ∃ x ∈ Y, IsInfinite {z | z ∈ Y ∧ x < z ∧ Agree σ x z})
    (hcomb : ∀ σ x z : 𝔐.N, Seq σ → Ok σ → A σ x → A σ z → x < z → Agree σ x z → A (σ ⁀' x) z)
    {σ : 𝔐.N} (hσ : Good Ok A σ) : ∃ x, Good Ok A (σ ⁀' x) := by
  obtain ⟨hseq, hok, hinf⟩ := hσ
  have hYs : {y | A σ y} ∈ 𝔐.sets := ACA₀.setOf_mem
  obtain ⟨x, hxY, hxinf⟩ := hpig σ hseq hok _ hYs hinf fun y hy ↦ hy
  refine ⟨x, hseq.seqCons x, (hext σ x hseq).2 ⟨hok, hxY⟩, fun m ↦ ?_⟩
  obtain ⟨z, ⟨hzY, hxz, hag⟩, hmz⟩ := hxinf m
  exact ⟨z, hcomb σ x z hseq hok hxY hzY hxz hag, hmz⟩

/-- **A pre-homogeneous path in `ACA₀`.** Let `Ok σ` say that the finite sequence `σ` is
pre-homogeneous, `A σ y` that the new entry `y` is admissible for `σ`, so that
`Ok (σ ⁀' y) ↔ Ok σ ∧ A σ y` (`hext`), and `Agree σ x z` an agreement relation of admissible
entries. Suppose pre-homogeneous sequences are increasing (`hmono`), the empty sequence is
pre-homogeneous with unboundedly many admissible entries (`hOk0`, `hroot`), pigeonhole holds for
`Agree` (`hpig`: on an infinite set `Y` of admissible entries some `x` agrees with infinitely many
larger `z ∈ Y`), and agreeing admissible entries `x < z` for `σ` make `z` admissible for `σ ⁀' x`
(`hcomb`). Then some increasing function `f` of the model has pre-homogeneous initial segments
`⟨f 0, …, f (n - 1)⟩` for all `n`.

Proof: the good sequences form a set by arithmetical comprehension, every good sequence has a good
extension (`exists_good_child`), and `f` is the leftmost path
([`RCA₀.exists_isFunPath`](##ReverseMath.RCA₀.exists_isFunPath)). -/
theorem exists_preHomPath {Ok : 𝔐.N → Prop} {A : 𝔐.N → 𝔐.N → Prop}
    {Agree : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hOk : 𝔐.DefinablePred .arith Ok)
    (hA : 𝔐.DefinableRel .arith A) (hOk0 : Ok ∅)
    (hmono : ∀ σ : 𝔐.N, Ok σ → ∀ i j, i < j → j < lh σ → znth σ i < znth σ j)
    (hext : ∀ σ y : 𝔐.N, Seq σ → (Ok (σ ⁀' y) ↔ Ok σ ∧ A σ y))
    (hroot : ∀ m, ∃ y, A ∅ y ∧ m < y)
    (hpig : ∀ σ : 𝔐.N, Seq σ → Ok σ → ∀ Y ∈ 𝔐.sets, IsInfinite Y → (∀ y ∈ Y, A σ y) →
      ∃ x ∈ Y, IsInfinite {z | z ∈ Y ∧ x < z ∧ Agree σ x z})
    (hcomb : ∀ σ x z : 𝔐.N, Seq σ → Ok σ → A σ x → A σ z → x < z → Agree σ x z → A (σ ⁀' x) z) :
    ∃ f ∈ 𝔐.funs, StrictMono f ∧
      ∀ n, ∃ σ, Ok σ ∧ lh σ = n ∧ ∀ i < n, znth σ i = f i := by
  have hE : {σ | Good Ok A σ} ∈ 𝔐.sets := by
    simp only [Good]
    exact ACA₀.setOf_mem
  obtain ⟨f, hf, hpath⟩ := RCA₀.exists_isFunPath hE ⟨seq_empty, hOk0, hroot⟩
    fun σ hσ ↦ exists_good_child hA hext hpig hcomb hσ
  refine ⟨f, hf, fun i j hij ↦ ?_, fun n ↦ ?_⟩
  · obtain ⟨s, ⟨-, hok, -⟩, hl, hz⟩ := hpath (j + 1)
    have := hmono s hok i j hij (hl ▸ lt_add_one j)
    rwa [hz i (hij.trans (lt_add_one j)), hz j (lt_add_one j)] at this
  · obtain ⟨s, ⟨-, hok, -⟩, hl, hz⟩ := hpath n
    exact ⟨s, hok, hl, hz⟩

end ACA₀

end ReverseMath
