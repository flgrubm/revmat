module

public import ReverseMath.Numbers.RealSeq

/-!
# Comparing a real with a rational, at the level of codes

A real `x` of a model of [`RCA₀`](##ReverseMath.RCA₀) compared with the class `mk c` of a rational
code `c`: `x < r` is `Σ⁰₁` and `x ≤ r`, `r ≤ x` are `Π⁰₁` in the sequence of `x` and the code `c`
([Simpson2009], §II.4). These forms, stated with the code-level relations `qLt`, `qLe`, `qAdd`,
are in the scope of [`rm_definability`](##ReverseMath.Meta.Definability), so conditions such as
"`x` lies in the interval with endpoints `c` and `c'`" can be used in comprehension and induction.

## Main results

* `ModelReal.lt_ofQ_mk_iff_code`, `ModelReal.ofQ_mk_lt_iff_code`: `x < r` and `r < x`, `Σ⁰₁`.
* `ModelReal.le_ofQ_mk_iff_code`: `x ≤ r`, `Π⁰₁` (the form `r ≤ x` is
  `ModelReal.ofQ_mk_le_iff_code`).

## References

* [Simpson2009], §II.4
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus

namespace ModelReal

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {x : ModelReal 𝔐}

/-- `x ≤ r` for the rational `r` of a code `c`, at the level of codes. -/
lemma le_ofQ_mk_iff_code {c : 𝔐.N} (hc : qValid c) :
    x ≤ ofQ (QCode.mk c hc) ↔ ∀ m, qLe (x.seq m)
      (qAdd c (qMul (qOfZ (zNat 2)) (qInvPow2 m))) := by
  rw [le_ofQ_iff]
  refine forall_congr' fun m ↦ ?_
  have h2 := qValid_qMul (qValid_qOfZ (zNat (2 : 𝔐.N))) (qValid_qInvPow2 m)
  rw [← QCode.mk_le_mk (hx := x.valid m) (hy := qValid_qAdd hc h2),
    QCode.mk_qAdd hc h2, QCode.mk_two_mul_twoInvPow]
  rfl

/-- `x < r` for the rational `r` of a code `c`, at the level of codes. -/
lemma lt_ofQ_mk_iff_code {c : 𝔐.N} (hc : qValid c) :
    x < ofQ (QCode.mk c hc) ↔ ∃ m, qLt (qAdd (x.seq m) (qMul (qOfZ (zNat 2)) (qInvPow2 m))) c := by
  rw [lt_def]
  refine exists_congr fun m ↦ ?_
  rw [← QCode.mk_lt_mk (hx := qValid_qAdd (x.valid m)
    (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 m))) (hy := hc),
    QCode.mk_add_two_mul_twoInvPow (x.valid m)]
  simp only [val_ofQ]
  rfl

/-- `r < x` for the rational `r` of a code `c`, at the level of codes. -/
lemma ofQ_mk_lt_iff_code {c : 𝔐.N} (hc : qValid c) :
    ofQ (QCode.mk c hc) < x ↔ ∃ m, qLt (qAdd c (qMul (qOfZ (zNat 2)) (qInvPow2 m))) (x.seq m) := by
  rw [lt_def]
  refine exists_congr fun m ↦ ?_
  rw [← QCode.mk_lt_mk (hx := qValid_qAdd hc
    (qValid_qMul (qValid_qOfZ _) (qValid_qInvPow2 m))) (hy := x.valid m),
    QCode.mk_add_two_mul_twoInvPow hc]
  simp only [val_ofQ]
  rfl

end ModelReal

end ReverseMath
