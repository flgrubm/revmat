module

public import ReverseMath.Algebra.RationalVectors
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-!
# A countable abelian group that encodes an injection

Let `f` be an injective function on the natural numbers. This file constructs a countable abelian
group `A` with elements `a₀, a₁, …` such that `aₖ` can be divided by `2` in `A` iff `k` is in the
range of `f`. So whoever can decide which elements of `A` can be divided by `2` can also decide
which numbers are in the range of `f`.

[`RCA₀`](##ReverseMath.RCA₀) is enough to construct `A`, but it does not prove that the range of `f`
is a set. That the range of every injection is a set is equivalent to arithmetical comprehension
([`RCA₀.aca_iff_rangeInj`](##ReverseMath.RCA₀.aca_iff_rangeInj)). This makes `A` useful for proving
that a theorem about groups implies arithmetical comprehension: apply the theorem to `A`, and read
off the range of `f` from the result. Two theorems about divisible closures are treated in this way
([`Principles.DivisibleClosure`](##ReverseMath.Principles.DivisibleClosure),
[`Principles.StrongDivisibleClosure`](##ReverseMath.Principles.StrongDivisibleClosure)).

## The construction

**A group with the right halves.** Let `V` be the group of the rational vectors, the finite sums
`∑ vᵢ xᵢ` of basis vectors `x₀, x₁, …` with rational coefficients. The coefficient `vᵢ` is the
*coordinate* of the vector at `i`. Let `V'` be the subgroup of the vectors whose coordinate at `k`
is an integer unless `k` is a value of `f`. All `x_k` are in `V'`, but the half `x_k / 2` is in `V'`
iff `k` is in the range of `f`. For example, if `f 5 = 3`, then `x₃ / 2` is in `V'`.

**The difficulty.** `V'` need not be a set of the model. To decide whether `x_k / 2` is in `V'`, one
has to search for an `m` with `f m = k`, and if there is none, the search does not end.

**The remedy.** Each `v` in `V'` is paired with a second component that bounds the search.

* Let `T` be the quotient of `V` by the integer vectors, with the projection `π : V → T`: two
  vectors have the same class in `T` if their coordinates differ by integers.
* Let `κ : V' → T` be the homomorphism that takes `v` to the class of the vector whose coordinate at
  `m` is that of `v` at `f m`. It takes integer vectors to `0`, and it takes `x_k / 2` to the class
  of `x_m / 2` if `k = f m`. In the example, `κ (x₃ / 2)` is the class of `x₅ / 2`.

The pairs `(v, κ v)` form a set of the model. To decide whether `(v, t)` is such a pair, choose a
vector `c` in the class `t`. The only difficulty is to find, for every `k` at which the coordinate
of `v` is not an integer, an `m` with `f m = k`. If `t = κ v`, the coordinate of `c` at this `m` is
not an integer either. So only the finitely many `m` at which `c` has a coordinate other than `0`
have to be checked.

**The group `A`.** It consists of the triples `(v, κ v, u)` with `v` in `V'` and `u` in `T`, and
`aₖ` is `(x_k, 0, 0)`. The component `u` is not needed to encode `f`. It is there because with it,
`A` has two different embeddings in `V × T` that are both divisible closures of `A`. The theorem
that divisible closures are unique is applied to these two.

## Main definitions

* `InjectionGroup.IsKappa f v c`: `v` is in `V'`, and `κ v` is the class of `c`.
* `InjectionGroup.kappaSubgroup f π`: the group `A`, as a subgroup of `V × (T × T)`.

## Main results

* `InjectionGroup.codeSet_kappaSubgroup_mem`: `A` is a set of the model.
* `InjectionGroup.exists_group`: there are a group `A` and elements `aₖ` such that `aₖ` can be
  divided by `2` in `A` iff `k` is in the range of `f`.
-/

@[expose] public section

universe u

namespace ReverseMath

open FFL FFL.FirstOrder FFL.SecondOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic.PeanoMinus
open AbGroupCode

namespace InjectionGroup

variable {𝔐 : Model.{u}} [RCA₀ 𝔐] {f : 𝔐.N → 𝔐.N} {v w c d : (ratSpace 𝔐).Elem}

/-- The relation that defines the homomorphism `κ : V' → T` of the module description. For rational
vectors `v` and `c`, it says that `v` is in the domain `V'` of `κ` and that `κ v` is the class of
`c` modulo the integer vectors:

* for every `m`, the coordinate of `c` at `m` is that of `v` at `f m`, up to an integer;
* for every `k`, the coordinate of `v` at `k` is an integer, or `k` is a value of `f`. -/
def IsKappa (f : 𝔐.N → 𝔐.N) (v c : (ratSpace 𝔐).Elem) : Prop :=
  (∀ m, coord c m - coord v (f m) ∈ ratInt 𝔐) ∧ ∀ k, coord v k ∈ ratInt 𝔐 ∨ ∃ m, f m = k

/-- If the coordinate of `c` at `m` is not an integer, then `m` is below the bound of `c`. -/
lemma lt_coordBound {m : 𝔐.N} (h : coord c m ∉ ratInt 𝔐) : m < coordBound c :=
  not_le.1 fun h' ↦ h (by rw [coord_of_bound_le h']; exact (ratInt 𝔐).zero_mem)

/-- `IsKappa f v c` is decidable, because all quantifiers in it can be bounded. The only difficulty
is the search for an `m` with `f m = k`. It is needed only if the coordinate of `v` at `k` is not an
integer. But then the coordinate of `c` at `m` is not an integer either, so `m` is below the bound
of `c`, the number from which on the coordinates of `c` are `0`. -/
lemma isKappa_iff (hf : Function.Injective f) : IsKappa f v c ↔
    (∀ m < coordBound c, coord c m - coord v (f m) ∈ ratInt 𝔐) ∧
      ∀ k < coordBound v, coord v k ∈ ratInt 𝔐 ∨ ∃ m < coordBound c, f m = k := by
  refine ⟨fun ⟨h₁, h₂⟩ ↦ ⟨fun m _ ↦ h₁ m, fun k _ ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ ⟨fun m ↦ ?_, fun k ↦ ?_⟩⟩
  · refine or_iff_not_imp_left.2 fun hk ↦ ?_
    obtain ⟨m, rfl⟩ := (h₂ k).resolve_left hk
    exact ⟨m, lt_coordBound fun hc ↦ hk (by simpa using (ratInt 𝔐).sub_mem hc (h₁ m)), rfl⟩
  · by_cases hm : m < coordBound c
    · exact h₁ m hm
    · rw [coord_of_bound_le (not_lt.1 hm), _root_.zero_sub, neg_mem_iff]
      by_contra hv
      obtain ⟨m', hm', h⟩ := (h₂ _ (lt_coordBound hv)).resolve_left hv
      exact hm (hf h ▸ hm')
  · by_cases hk : coord v k ∈ ratInt 𝔐
    · exact .inl hk
    · exact (h₂ k (lt_coordBound hk)).imp_right fun ⟨m, _, h⟩ ↦ ⟨m, h⟩

/-- `κ` preserves sums. -/
lemma IsKappa.add (h : IsKappa f v c) (h' : IsKappa f w d) :
    IsKappa f (v + w) (c + d) := by
  refine ⟨fun m ↦ ?_, fun k ↦ ?_⟩
  · convert (ratInt 𝔐).add_mem (h.1 m) (h'.1 m) using 1
    rw [coord_add, coord_add]
    abel
  · rcases h.2 k with hv | hv
    · rcases h'.2 k with hw | hw
      · exact .inl (by rw [coord_add]; exact (ratInt 𝔐).add_mem hv hw)
      · exact .inr hw
    · exact .inr hv

/-- `κ` preserves negatives. -/
lemma IsKappa.neg (h : IsKappa f v c) : IsKappa f (-v) (-c) := by
  refine ⟨fun m ↦ ?_, fun k ↦ ?_⟩
  · convert (ratInt 𝔐).neg_mem (h.1 m) using 1
    rw [coord_neg, coord_neg]
    abel
  · rw [coord_neg, neg_mem_iff]
    exact h.2 k

/-- `κ v = 0` for integer vectors `v`: the class `κ v` is that of every integer vector `c`. -/
lemma IsKappa.of_mem_intVec (hv : v ∈ intVec 𝔐) (hc : c ∈ intVec 𝔐) : IsKappa f v c :=
  ⟨fun m ↦ (ratInt 𝔐).sub_mem (hc m) (hv _), fun k ↦ .inl (hv k)⟩

/-- If `κ v` is the class of `c`, it is also the class of every `d` that differs from `c` by an
integer vector. -/
lemma IsKappa.congr (h : IsKappa f v c) (hd : d - c ∈ intVec 𝔐) : IsKappa f v d := by
  simpa using h.add (IsKappa.of_mem_intVec (intVec 𝔐).zero_mem hd)

/-- If `k = f m`, then `x_k / 2` is in `V'`, and `κ (x_k / 2)` is the class of `x_m / 2`. -/
lemma isKappa_half (hf : Function.Injective f) (m : 𝔐.N) :
    IsKappa f ((ratOf (2 : 𝔐.N))⁻¹ • basisVec (f m)) ((ratOf (2 : 𝔐.N))⁻¹ • basisVec m) := by
  refine ⟨fun m' ↦ ?_, fun k ↦ ?_⟩
  · rcases eq_or_ne m' m with rfl | h
    · simp [(ratInt 𝔐).zero_mem]
    · simp [coord_basisVec_of_ne h, coord_basisVec_of_ne (hf.ne h), (ratInt 𝔐).zero_mem]
  · rcases eq_or_ne k (f m) with rfl | h
    · exact .inr ⟨m, rfl⟩
    · simp [coord_basisVec_of_ne h, (ratInt 𝔐).zero_mem]

/-! ### The group `A`

`A` is the group of the triples `(v, κ v, u)`, a subgroup of `V × (T × T)`. -/

variable {T : AbGroupCode 𝔐} {π : (ratSpace 𝔐).Elem →+ T.Elem}

/-- The first component `v` of a triple `(v, t, u)` in `V × (T × T)`. -/
noncomputable def fstV (T : AbGroupCode 𝔐) :
    ((ratSpace 𝔐).prod (T.prod T)).Elem →+ (ratSpace 𝔐).Elem :=
  (AddMonoidHom.fst _ _).comp (prodEquiv _ _).toAddMonoidHom

/-- The second component `t` of a triple `(v, t, u)`. -/
noncomputable def sndT (T : AbGroupCode 𝔐) :
    ((ratSpace 𝔐).prod (T.prod T)).Elem →+ T.Elem :=
  ((AddMonoidHom.fst _ _).comp (prodEquiv _ _).toAddMonoidHom).comp
    ((AddMonoidHom.snd _ _).comp (prodEquiv _ _).toAddMonoidHom)

/-- The third component `u` of a triple `(v, t, u)`. -/
noncomputable def thdT (T : AbGroupCode 𝔐) :
    ((ratSpace 𝔐).prod (T.prod T)).Elem →+ T.Elem :=
  ((AddMonoidHom.snd _ _).comp (prodEquiv _ _).toAddMonoidHom).comp
    ((AddMonoidHom.snd _ _).comp (prodEquiv _ _).toAddMonoidHom)

/-- The triple `(v, t, u)`. -/
noncomputable def triple (v : (ratSpace 𝔐).Elem) (t u : T.Elem) :
    ((ratSpace 𝔐).prod (T.prod T)).Elem :=
  (prodEquiv _ _).symm (v, (prodEquiv _ _).symm (t, u))

/-- The first component of `(v, t, u)` is `v`. -/
@[simp] lemma fstV_triple (t u : T.Elem) : fstV T (triple v t u) = v := by
  simp [fstV, triple]

/-- The second component of `(v, t, u)` is `t`. -/
@[simp] lemma sndT_triple (t u : T.Elem) : sndT T (triple v t u) = t := by
  simp [sndT, triple]

/-- The third component of `(v, t, u)` is `u`. -/
@[simp] lemma thdT_triple (t u : T.Elem) : thdT T (triple v t u) = u := by
  simp [thdT, triple]

/-- Triples with the same components are equal. -/
lemma triple_ext {p q : ((ratSpace 𝔐).prod (T.prod T)).Elem} (h₁ : fstV T p = fstV T q)
    (h₂ : sndT T p = sndT T q) (h₃ : thdT T p = thdT T q) : p = q :=
  (prodEquiv _ _).injective (Prod.ext h₁ ((prodEquiv _ _).injective (Prod.ext h₂ h₃)))

/-- The projection to the first component is in the model. -/
lemma isCodedHom_fstV : IsCodedHom (fstV T) :=
  .of_definable (.code_prodEquiv_fst (.code_ofCode (.var 0)))

/-- The projection to the second component is in the model. -/
lemma isCodedHom_sndT : IsCodedHom (sndT T) :=
  .of_definable (.code_prodEquiv_fst (.code_prodEquiv_snd (.code_ofCode (.var 0))))

/-- The projection to the third component is in the model. -/
lemma isCodedHom_thdT : IsCodedHom (thdT T) :=
  .of_definable (.code_prodEquiv_snd (.code_prodEquiv_snd (.code_ofCode (.var 0))))

/-- The subgroup `A` of `V × (T × T)`: the triples `(v, κ v, u)`, where `v` is in the domain `V'` of
`κ`. -/
def kappaSubgroup (f : 𝔐.N → 𝔐.N) (π : (ratSpace 𝔐).Elem →+ T.Elem) :
    AddSubgroup ((ratSpace 𝔐).prod (T.prod T)).Elem where
  carrier := {p | ∃ c, π c = sndT T p ∧ IsKappa f (fstV T p) c}
  zero_mem' := ⟨0, by simp, by
    simpa using IsKappa.of_mem_intVec (intVec 𝔐).zero_mem (intVec 𝔐).zero_mem⟩
  add_mem' := by
    rintro p q ⟨c, hc, h⟩ ⟨d, hd, h'⟩
    exact ⟨c + d, by rw [map_add, map_add, hc, hd], by rw [map_add]; exact h.add h'⟩
  neg_mem' := by
    rintro p ⟨c, hc, h⟩
    exact ⟨-c, by rw [map_neg, map_neg, hc], by rw [map_neg]; exact h.neg⟩

/-- `(v, t, u)` is in `A` iff `v` is in `V'` and `t = κ v`, that is, iff `IsKappa f v c` for some
vector `c` of the class `t`. -/
lemma mem_kappaSubgroup {p : ((ratSpace 𝔐).prod (T.prod T)).Elem} :
    p ∈ kappaSubgroup f π ↔ ∃ c, π c = sndT T p ∧ IsKappa f (fstV T p) c := Iff.rfl

/-- The group `A` is a set of the model. To decide whether `(v, t, u)` is in `A`, take a vector `c`
of the class `t` and decide `IsKappa f v c`.

The last two hypotheses say that `T` is the quotient of `V` by the integer vectors: the code of a
class `t` is also the code of a vector of this class, and `π v = 0` iff `v` is an integer vector. -/
lemma codeSet_kappaSubgroup_mem (hf' : f ∈ 𝔐.funs) (hf : Function.Injective f)
    (hπs : ∀ t, π ((ratSpace 𝔐).ofCode t.code) = t) (hπ0 : ∀ v, π v = 0 ↔ v ∈ intVec 𝔐) :
    codeSet (kappaSubgroup f π) ∈ 𝔐.sets := by
  have hint := codeSet_ratInt_mem (𝔐 := 𝔐)
  have h₁ := isCodedHom_fstV (T := T)
  have h₂ := isCodedHom_sndT (T := T)
  have h (p : ((ratSpace 𝔐).prod (T.prod T)).Elem) : p ∈ kappaSubgroup f π ↔
      IsKappa f (fstV T p) ((ratSpace 𝔐).ofCode (sndT T p).code) :=
    ⟨fun ⟨c, hc, h⟩ ↦ h.congr ((hπ0 _).1 (by rw [map_sub, hπs, hc, _root_.sub_self])),
      fun h ↦ ⟨_, hπs _, h⟩⟩
  refine codeSet_mem ?_ ?_ <;> simp only [h, isKappa_iff hf] <;> rm_definability

/-- The triple `(x_k, 0, 0)` is in `A`, because `κ x_k = 0`. -/
lemma triple_basisVec_mem (k : 𝔐.N) : triple (basisVec k) 0 0 ∈ kappaSubgroup f π :=
  ⟨0, by simp, by
    simpa using IsKappa.of_mem_intVec (basisVec_mem_intVec k) (intVec 𝔐).zero_mem⟩

/-- **The group `A` encodes the range of `f`**: the element `(x_k, 0, 0)` can be divided by `2` in
`A` iff `k` is in the range of `f`.

If `p` is in `A` and `p + p = (x_k, 0, 0)`, then the first component of `p` is `x_k / 2`. It is in
`V'`, and its coordinate at `k` is `1/2`, so `k` is a value of `f`. Conversely, if `k = f m`, then
`(x_k / 2, κ (x_k / 2), 0)` is in `A`. Its double is `(x_k, κ x_k, 0)`, and `κ x_k = 0`. -/
lemma exists_add_self_eq_iff (hf : Function.Injective f) (hπ0 : ∀ v, π v = 0 ↔ v ∈ intVec 𝔐)
    (k : 𝔐.N) :
    (∃ p ∈ kappaSubgroup f π, p + p = triple (basisVec k) 0 0) ↔ k ∈ Set.range f := by
  have htwo : (ratOf (2 : 𝔐.N))⁻¹ + (ratOf (2 : 𝔐.N))⁻¹ = 1 := by
    have h2 : ratOf (2 : 𝔐.N) ≠ 0 := by
      rw [← ratOf_zero, Ne, ratOf_inj]
      exact two_ne_zero
    have h : ratOf (2 : 𝔐.N) = 1 + 1 := by rw [← one_add_one_eq_two, ratOf_add, ratOf_one]
    linear_combination inv_mul_cancel₀ h2 - (ratOf (2 : 𝔐.N))⁻¹ * h
  have hhalf (n : 𝔐.N) : (ratOf (2 : 𝔐.N))⁻¹ • basisVec n + (ratOf (2 : 𝔐.N))⁻¹ • basisVec n =
      basisVec n := by rw [← add_smul, htwo, one_smul]
  constructor
  -- the coordinate at `k` of the first component of `p` is `1 / 2`, which is not an integer
  · rintro ⟨p, ⟨c, -, hc⟩, hp⟩
    refine (hc.2 k).resolve_left fun hk ↦ inv_two_notMem_ratInt (𝔐 := 𝔐) ?_
    have h : coord (fstV T p) k + coord (fstV T p) k = 1 := by
      rw [← coord_add, ← map_add, hp, fstV_triple, coord_basisVec_self]
    have : coord (fstV T p) k = (ratOf (2 : 𝔐.N))⁻¹ := by
      linear_combination (ratOf (2 : 𝔐.N))⁻¹ * h - coord (fstV T p) k * htwo
    rwa [← this]
  -- the half is `(x_k / 2, κ (x_k / 2), 0)`, where `κ (x_k / 2)` is the class of `x_m / 2`
  · rintro ⟨m, rfl⟩
    refine ⟨triple ((ratOf (2 : 𝔐.N))⁻¹ • basisVec (f m)) (π ((ratOf (2 : 𝔐.N))⁻¹ • basisVec m)) 0,
      ⟨(ratOf (2 : 𝔐.N))⁻¹ • basisVec m, by simp, by simpa using isKappa_half hf m⟩,
      triple_ext ?_ ?_ ?_⟩
    · rw [map_add, fstV_triple, fstV_triple, hhalf]
    · rw [map_add, sndT_triple, sndT_triple, ← map_add, hhalf, hπ0]
      exact basisVec_mem_intVec m
    · simp

/-- **Every injection `f` is encoded by a countable abelian group.** `RCA₀` constructs from `f` a
group `A` with elements `a₀, a₁, …` such that `aₖ` can be divided by `2` in `A` iff `k` is in the
range of `f`. The function that takes `k` to the code of `aₖ` has a `Σ⁰₁`-definable graph. -/
theorem exists_group (hf' : f ∈ 𝔐.funs) (hf : Function.Injective f) :
    ∃ (A : AbGroupCode 𝔐) (a : 𝔐.N → A.Elem), (Model.DefinableFn (k := 1) fun v ↦ (a (v 0)).code) ∧
      ∀ k, (∃ b, b + b = a k) ↔ k ∈ Set.range f := by
  obtain ⟨T, π, -, hπs, hπ0⟩ := exists_quotient (codeSet_intVec_mem (𝔐 := 𝔐))
  obtain ⟨A, ι, hι, hA⟩ := exists_subgroup (codeSet_kappaSubgroup_mem hf' hf hπs hπ0)
  have hιinj {a b : A.Elem} (h : ι a = ι b) : a = b := Elem.ext (by rw [← hι, h, hι])
  let a (k : 𝔐.N) : A.Elem := A.ofCode (triple (T := T) (basisVec k) 0 0).code
  have ha (k : 𝔐.N) : ι (a k) = triple (basisVec k) 0 0 := by
    obtain ⟨s, hs⟩ := (hA _).2 (triple_basisVec_mem k)
    change ι (A.ofCode _) = _
    rw [← hs, hι, ofCode_code]
  refine ⟨A, a, .code_ofCode (.code_prodEquiv_symm (by rm_definability) (.const _)), fun k ↦ ?_⟩
  rw [← exists_add_self_eq_iff hf hπ0 k]
  refine ⟨fun ⟨b, hb⟩ ↦ ⟨ι b, (hA _).1 ⟨b, rfl⟩, by rw [← map_add, hb, ha]⟩, fun ⟨p, hp, h2⟩ ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (hA p).2 hp
  exact ⟨b, hιinj (by rw [map_add, h2, ha])⟩

end InjectionGroup

end ReverseMath
