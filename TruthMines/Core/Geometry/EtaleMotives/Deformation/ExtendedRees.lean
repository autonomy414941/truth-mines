/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.RingTheory.ReesAlgebra
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.Away.Basic

/-! # The extended Rees ring and its punctured localization

The exponent of the normal direction is positive; the time coordinate has exponent -1.
Ordinary Rees rings below are Mathlib’s `reesAlgebra`. -/

open LaurentPolynomial AddMonoidAlgebra
open scoped LaurentPolynomial Polynomial nonZeroDivisors
@[expose] public noncomputable section
namespace TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
universe u
variable {R : Type u} [CommRing R]

/-- Index n records T^{-n}; the deformation parameter itself is the
Laurent monomial of index -1. -/
def extendedRees (I : Ideal R) : Subalgebra R (LaurentPolynomial R) where
  carrier := {f | ∀ n : ℤ, f.coeff n ∈ I ^ n.toNat}
  mul_mem' {f g} hf hg n := by
    classical
    rw [AddMonoidAlgebra.coeff_mul]
    apply Ideal.sum_mem
    intro i hi
    apply Ideal.sum_mem
    intro j hj
    change (if i+j=n then f.coeff i * g.coeff j else 0) ∈ _
    split_ifs with h
    · subst n
      apply Ideal.pow_le_pow_right (show (i+j).toNat ≤ i.toNat + j.toNat by omega)
      rw [pow_add]
      exact Ideal.mul_mem_mul (hf i) (hg j)
    · exact Ideal.zero_mem _
  one_mem' n := by
    change (C (1:R)).coeff n ∈ _
    rw [C_apply]
    split_ifs with h
    · subst n; simp
    · exact Ideal.zero_mem _
  add_mem' hf hg n := Ideal.add_mem _ (hf n) (hg n)
  zero_mem' n := Ideal.zero_mem _
  algebraMap_mem' r n := by
    change (C r).coeff n ∈ _
    by_cases h : n = 0 <;> simp [h]

def parameter (I : Ideal R) : extendedRees I :=
  ⟨T (-1),fun n ↦ by
    by_cases h : -1 = n
    · subst n; simp
    · simp [T_apply,h]⟩

theorem coeff_mul_shift (f : LaurentPolynomial R) (h i : ℤ) :
    (f*T h).coeff i = f.coeff (i-h) := by
  change (f*single h 1).coeff i = _
  rw [AddMonoidAlgebra.coeff_mul_single_apply,mul_one]
  rfl

theorem exists_clear (I : Ideal R) (f : LaurentPolynomial R) :
    ∃ n : ℕ, f*(T (-1))^n ∈ extendedRees I := by
  classical
  let N := f.coeff.support.sup Int.toNat
  refine ⟨N,fun i ↦ ?_⟩
  rw [T_pow,coeff_mul_shift]
  by_cases hi : i ≤ 0
  · simp [Int.toNat_eq_zero.mpr hi]
  · have hn : i-(N:ℤ)*(-1) ∉ f.coeff.support := by
      intro h
      have hh := Finset.le_sup (f := Int.toNat) h
      change (i-(N:ℤ)*(-1)).toNat ≤ N at hh
      omega
    rw [Finsupp.notMem_support_iff.mp hn]
    exact Ideal.zero_mem _

theorem away_isLocalization (I : Ideal R) :
    IsLocalization.Away (parameter I) (LaurentPolynomial R) where
  map_units s := by
    obtain ⟨n,hn⟩ := s.property
    change IsUnit s.val.val
    rw [← hn]
    exact (isUnit_T (-1)).pow n
  surj f := by
    obtain ⟨n,hn⟩ := exists_clear I f
    exact ⟨(⟨f * (T (-1))^n,hn⟩,⟨(parameter I)^n,n,rfl⟩),rfl⟩
  exists_of_eq {x y} h := ⟨1,by rw [Subtype.ext h]⟩

end TruthMines.Core.Geometry.EtaleMotives.NormalDeformation
