/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.FieldTheory.RealClosed.AlgebraicClosure
public import Mathlib.FieldTheory.Perfect

/-!
# The finite algebraic closure form of Artin–Schreier

A finite extension which is perfect forces the base field to be
perfect: the Frobenius field range of the base has the same extension
degree in the perfect upper field as the original base, by the actual
commuting Frobenius isomorphisms. The degree tower then gives equality
of the base and its Frobenius image. Thus finite algebraic closures
are separable, and the finite separable closure theorem applies.
-/

@[expose] public noncomputable section

open Polynomial IntermediateField

namespace TruthMines.Core.FieldTheory.RealClosed

set_option backward.isDefEq.respectTransparency false

universe u
variable (K L : Type u) [Field K] [Field L] [Algebra K L]

/-- The canonical Mathlib real closed predicate is exactly the
condition that an actual separable closure has degree two. -/
theorem isRealClosed_iff_sepClosure_finrank_eq_two [IsSepClosure K L] :
    IsRealClosed K ↔ Module.finrank K L = 2 := by
  constructor
  · intro h
    letI := h
    exact sepClosure_finrank_eq_two K L
  · intro h
    letI : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by rw [h]; decide)
    exact isRealClosed_of_finite_sepClosure K L (by rw [h]; decide)

variable [FiniteDimensional K L]

/-- Perfection descends along an arbitrary finite extension of fields.
The Frobenius range comparison is valid without separability of the
extension, so it covers the imperfect base case. -/
theorem perfectField_of_finite_extension [PerfectField L] : PerfectField K := by
  classical
  obtain ⟨p,hp⟩ := CharP.exists K
  letI := hp
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · letI : Fact p.Prime := ⟨hprime⟩
    letI : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    letI : ExpChar K p := .prime hprime
    letI : ExpChar L p := .prime hprime
    let F := (frobenius K p).fieldRange
    let f : K →+* F := (frobenius K p).codRestrict F.toSubring
      (fun x => (frobenius K p).mem_fieldRange_self x)
    have hf : Function.Bijective f := by
      refine ⟨f.injective,?_⟩
      intro x
      obtain ⟨a,ha⟩ := x.2
      exact ⟨a,Subtype.ext ha⟩
    let e := RingEquiv.ofBijective f hf
    have hfin : Module.finrank K L = Module.finrank F L :=
      Algebra.finrank_eq_of_equiv_equiv e (frobeniusEquiv L p) (by
        ext x
        change algebraMap K L (x^p) = (algebraMap K L x)^p
        exact map_pow _ _ _)
    letI : FiniteDimensional F L := FiniteDimensional.of_finrank_pos
      (hfin ▸ Module.finrank_pos (R := K) (M := L))
    letI : FiniteDimensional F K := FiniteDimensional.left F K L
    have hmul := Module.finrank_mul_finrank F K L
    rw [← hfin] at hmul
    have hone : Module.finrank F K = 1 := Nat.eq_of_mul_eq_mul_right
      (Module.finrank_pos (R := K) (M := L)) (hmul.trans (one_mul _).symm)
    have hsurj := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hone).2
    have hfrob : Function.Surjective (frobenius K p) := by
      intro x
      obtain ⟨a,ha⟩ := hsurj x
      obtain ⟨b,hb⟩ := a.prop
      exact ⟨b,hb.trans ha⟩
    letI : PerfectRing K p := PerfectRing.ofSurjective K p hfrob
    exact PerfectRing.toPerfectField K p
  · letI : CharZero K := CharP.charP_to_charZero K
    infer_instance

/-- The full Artin–Schreier theorem: an arbitrary finite algebraic
closure of degree greater than one must be quadratic, and the base
must be real closed. No separability or characteristic hypothesis is
made. -/
theorem isRealClosed_of_finite_algClosure [IsAlgClosure K L]
    (h : Module.finrank K L ≠ 1) : IsRealClosed K := by
  letI : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  letI : PerfectField K := perfectField_of_finite_extension K L
  letI : IsSepClosure K L := inferInstance
  exact isRealClosed_of_finite_sepClosure K L h

theorem finite_algClosure_degree_one_or_two [IsAlgClosure K L] :
    Module.finrank K L = 1 ∨ Module.finrank K L = 2 := by
  letI : IsAlgClosed L := IsAlgClosure.isAlgClosed K
  letI : PerfectField K := perfectField_of_finite_extension K L
  letI : IsSepClosure K L := inferInstance
  exact finite_sepClosure_degree_one_or_two K L

omit [FiniteDimensional K L] in
/-- Real closed fields are precisely the fields whose algebraic
closure has degree two, in the native Mathlib definitions. -/
theorem isRealClosed_iff_algClosure_finrank_eq_two [IsAlgClosure K L] :
    IsRealClosed K ↔ Module.finrank K L = 2 := by
  constructor
  · intro h
    letI := h
    letI : IsSepClosure K L := inferInstance
    exact sepClosure_finrank_eq_two K L
  · intro h
    letI : FiniteDimensional K L := FiniteDimensional.of_finrank_pos (by rw [h]; decide)
    exact isRealClosed_of_finite_algClosure K L (by rw [h]; decide)

end TruthMines.Core.FieldTheory.RealClosed
