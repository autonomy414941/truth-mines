module

public import TruthMines.BiquadraticDicksonK3.Quotient
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two-parameter image

Every nonzero value of the first coefficient and every value of the second
arise from a pair of smooth cyclic covers.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3


variable {K : Type*} [Field K] [CharZero K] [IsAlgClosed K]

theorem prescribed_sum_product (s p : K) : ∃ a b : K, a + b = s ∧ a * b = p := by
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq (s^2 - 4*p) (show 0 < 2 by decide)
  refine ⟨(s+x)/2, (s-x)/2, by ring, ?_⟩
  linear_combination -hx / 4

/-- The two coefficients are independent. In particular the genus-two
formula is not confined to a curve in parameter space. -/
theorem Parameters.surjective (b c : K) (hb : b ≠ 0) :
    ∃ p : Parameters K, p.b = b ∧ p.c = c := by
  obtain ⟨l, l', he, h1⟩ := prescribed_sum_product ((2-c)/b) 1
  have hl : l ≠ 0 := left_ne_zero_of_mul (show l*l' ≠ 0 by rw [h1]; exact one_ne_zero)
  obtain ⟨t, u, hs, hp⟩ := prescribed_sum_product (1 + l^2 - 4*l/b) (l^2)
  have hp' : t * u ≠ 0 := by rw [hp]; exact pow_ne_zero _ hl
  have hden : (1-t) * (1-u) = 4*l/b := by linear_combination hp - hs
  have hden' : (1-t) * (1-u) ≠ 0 := by
    rw [hden]
    exact div_ne_zero (mul_ne_zero (by norm_num) hl) hb
  have hu := right_ne_zero_of_mul hp'
  have hnu := right_ne_zero_of_mul hden'
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (l/u) (show 0 < 8 by decide)
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq ((1-t)/(1-u)) (show 0 < 10 by decide)
  have han : a ≠ 0 := by
    intro h
    exact div_ne_zero hl hu (ha.symm.trans (by simp [h]))
  have hdn : d ≠ 0 := by
    intro h
    exact div_ne_zero (left_ne_zero_of_mul hden') hnu (hd.symm.trans (by simp [h]))
  have h16 : a^16 * u = t := by
    apply mul_right_cancel₀ hu
    rw [show a^16 = (a^8)^2 by ring, ha, hp]
    field_simp
  have hd' : d^10 * (1-u) = 1-t := by rw [hd, div_mul_cancel₀ _ hnu]
  refine ⟨⟨t, u, a, d, left_ne_zero_of_mul hp', hu, left_ne_zero_of_mul hden', hnu,
    han, hdn, h16, hd'⟩, ?_, ?_⟩
  · change 4 * (a^8*u) / ((1-t)*(1-u)) = b
    rw [ha, hden]
    field_simp
  · change -2 * (1+t) * (1+u) / ((1-t)*(1-u)) = c
    rw [div_eq_iff hden', hden]
    replace he := (eq_div_iff hb).mp he
    field_simp
    replace hs : (t+u)*b = (1+l^2)*b - 4*l := by rw [hs, sub_mul, div_mul_cancel₀ _ hb]
    linear_combination -2 * hs - 2 * b * hp + 4 * b * h1 - 4 * l * he

end TruthMines.BiquadraticDicksonK3
