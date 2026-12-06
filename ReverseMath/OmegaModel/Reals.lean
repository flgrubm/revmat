module

public import ReverseMath.Numbers.RealQuot
public import ReverseMath.OmegaModel.Basic
public import Mathlib.Algebra.Order.Archimedean.Defs

/-!
# The reals of an ω-model

In an ω-model `Model.omega 𝓢` of [`RCA₀`](##ReverseMath.RCA₀) the numbers are the standard
natural numbers, so the ordered field `RealQuot` of reals
([`Numbers.RealQuot`](##ReverseMath.Numbers.RealQuot)) is Archimedean in Mathlib's sense. In a
nonstandard model it is not: the infinite numbers of the model give reals above every standard
natural number, and only the relative statement `RealQuot.exists_lt_ofV` holds.

## Main results

* `RealQuot.ofV_eq_natCast`: in an ω-model, `ofV n` is the cast of the natural number `n`.
* `RealQuot.instArchimedean`: `RealQuot (Model.omega 𝓢)` is an `Archimedean` field.

## See also

* [`Numbers.RealQuot`](##ReverseMath.Numbers.RealQuot): the reals of a model as an ordered field.
* [`OmegaModel.Basic`](##ReverseMath.OmegaModel.Basic): `Model.omega`.

## References

* [Simpson2009], §II.4, §VIII.1
-/

public section

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

namespace RealQuot

/-- In an ω-model, `ofV` of the natural number `n` is the cast of `n`. -/
lemma ofV_eq_natCast {𝓢 : Set (Set ℕ)} [RCA₀ (Model.omega 𝓢)] (n : ℕ) :
    (ofV (𝔐 := Model.omega 𝓢) n : RealQuot (Model.omega 𝓢)) = n := by
  convert ofV_natCast (𝔐 := Model.omega 𝓢) n using 2
  simp

/-- The reals of an ω-model are Archimedean in Mathlib's sense, as its numbers are the standard
natural numbers. -/
instance instArchimedean {𝓢 : Set (Set ℕ)} [RCA₀ (Model.omega 𝓢)] :
    Archimedean (RealQuot (Model.omega 𝓢)) :=
  ⟨fun x _ hy ↦ by
    obtain ⟨n, hn⟩ := exists_lt_ofV_mul x hy
    exact ⟨n, by rw [nsmul_eq_mul, ← ofV_eq_natCast]; exact hn.le⟩⟩

end RealQuot

end ReverseMath
