module

public import ReverseMath.Algebra.Group
public import ReverseMath.Principles.ACA
public import Mathlib.Algebra.Group.Subgroup.Defs

/-!
# Torsion subgroups, from arithmetical comprehension

Over [`RCA₀`](##ReverseMath.RCA₀), arithmetical comprehension ([`ACA`](##ReverseMath.ACA)) proves
that every countable abelian group has a subgroup that consists of its torsion elements, the `a`
with `n a = 0` for some `n ≥ 1` ([Simpson2009], Theorem III.6.2). Arithmetical comprehension is used
only to show that these elements form a set of the model. The condition `∃ n ≥ 1, n a = 0` that
defines them is `Σ⁰₁`, hence arithmetical.

## Main definitions

* `AbGroupCode.IsTorsion a`: `a` is a torsion element.
* `TorsionSubgroup`: every countable abelian group has a subgroup that consists of its torsion
  elements.

## Main results

* `ACA₀.torsionSubgroup`: `ACA₀` proves `TorsionSubgroup`.

## References

* [Simpson2009], §III.6
* [FriedmanSimpsonSmith1983]
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic

/-- `a` is a torsion element: `n a = 0` for some `n ≥ 1`, where `n` is any number of the model
([Simpson2009], Definition III.6.1). -/
def AbGroupCode.IsTorsion {𝔐 : Model.{u}} [RCA₀ 𝔐] {G : AbGroupCode 𝔐} (a : G.Elem) : Prop :=
  ∃ n, 0 < n ∧ G.nmul n a = 0

/-- Every countable abelian group has a subgroup that consists of its torsion elements and is a set
of the model ([Simpson2009], Theorem III.6.2). -/
def TorsionSubgroup (𝔐 : Model.{u}) [RCA₀ 𝔐] : Prop :=
  ∀ G : AbGroupCode 𝔐, ∃ H : AddSubgroup G.Elem, (∀ a, a ∈ H ↔ AbGroupCode.IsTorsion a) ∧
    {x | ∃ a ∈ H, a.code = x} ∈ 𝔐.sets

variable {𝔐 : Model.{u}}

/-- `ACA₀` proves that the torsion elements of a countable abelian group form a subgroup that is a
set of the model ([Simpson2009], Theorem III.6.2, first half). -/
theorem ACA₀.torsionSubgroup [ACA₀ 𝔐] : TorsionSubgroup 𝔐 := by
  intro G
  have hcar := G.carrier_mem
  let H : AddSubgroup G.Elem :=
    { carrier := {a | AbGroupCode.IsTorsion a}
      zero_mem' := ⟨1, by simp, by simp⟩
      add_mem' := by
        rintro a b ⟨n, hn, ha⟩ ⟨m, hm, hb⟩
        refine ⟨n * m, mul_pos hn hm, ?_⟩
        rw [AbGroupCode.nmul_add, AbGroupCode.mul_nmul, ha, _root_.mul_comm,
          AbGroupCode.mul_nmul, hb]
        simp
      neg_mem' := fun {a} ⟨n, hn, ha⟩ ↦ ⟨n, hn, by rw [AbGroupCode.nmul_neg, ha, neg_zero]⟩ }
  refine ⟨H, fun _ ↦ Iff.rfl, ?_⟩
  have : {x | ∃ a ∈ H, a.code = x} =
      {x | x ∈ G.carrier ∧ ∃ n, 0 < n ∧ G.nmul n (G.ofCode x) = 0} := by
    ext x
    refine ⟨?_, fun ⟨hx, h⟩ ↦ ⟨G.elem x hx, ?_, rfl⟩⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨a.code_mem, by rw [AbGroupCode.ofCode_code]; exact ha⟩
    · rwa [AbGroupCode.ofCode_of_mem hx] at h
  rw [this]
  exact ACA₀.setOf_mem

end ReverseMath
