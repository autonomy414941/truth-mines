module

public import TruthMines.Results.InseparableSlice.Parameters

/-! Clear a common denominator to transfer anisotropy to the fixed ground field. -/

@[expose] public section

namespace TruthMines.Results.InseparableSlice

open scoped nonZeroDivisors

theorem anisotropic {n : ℕ} (x : Word n → Ground) (hx : x ≠ 0) :
    ∑ a, (x a) ^ 2 * weight param a ≠ 0 := by
  intro h
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite Poly⁰ x
  have he (a : Word n) : ∃ p : Poly, algebraMap Poly Ground p =
      algebraMap Poly Ground d * x a := by
    obtain ⟨p, hp⟩ := hd a
    exact ⟨p, hp.trans (Algebra.smul_def _ _)⟩
  choose p hp using he
  have hi := IsFractionRing.injective Poly Ground
  have hw (a : Word n) :
      algebraMap Poly Ground (weight variableAt a) = weight param a := by
    unfold weight
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    unfold factor param
    split <;> simp
  have hz : p = 0 := by
    apply polynomial_anisotropic
    apply hi
    rw [map_sum, map_zero]
    simp_rw [map_mul, map_pow, hw, hp, mul_pow, mul_assoc]
    rw [← Finset.mul_sum, h, mul_zero]
  have hd0 : algebraMap Poly Ground d ≠ 0 :=
    (map_ne_zero_iff _ hi).mpr (nonZeroDivisors.ne_zero d.property)
  apply hx
  funext a
  have hh := hp a
  rw [hz, Pi.zero_apply, map_zero] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left hd0

end TruthMines.Results.InseparableSlice
