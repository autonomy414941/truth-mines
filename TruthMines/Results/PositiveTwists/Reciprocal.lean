module

public import TruthMines.Results.PositiveTwists.Angles
public import Mathlib.Algebra.Polynomial.Splits

/-! # Degree and circle parametrization of the finite reciprocal polynomial -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex Polynomial
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

def poly (c : Box b) : ℂ[X] :=
  X^(2*b) + 1 - C (1 + x c : ℂ) * (X^(2*b-1) + X) +
    C ((x c:ℂ) - y c/2) * (X^(2*b-2) + X^2) + C (mid c : ℂ) * X^b

theorem top_coeff (hb : 7 ≤ b) (c : Box b) : (poly c).coeff (2*b) = 1 := by
  simp only [poly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X]
  split_ifs <;> first | contradiction | omega | ring

theorem deg (hb : 7 ≤ b) (c : Box b) : (poly c).natDegree = 2*b := by
  refine natDegree_eq_of_le_of_coeff_ne_zero (natDegree_le_iff_coeff_eq_zero.mpr ?_)
    (by rw [top_coeff hb]; exact one_ne_zero)
  intro n hn
  simp only [poly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X]
  split_ifs <;> first | omega | ring

theorem monic (hb : 7 ≤ b) (c : Box b) : (poly c).Monic := by
  rw [Monic, leadingCoeff, deg hb, top_coeff hb]

theorem bottom_coeff (hb : 7 ≤ b) (c : Box b) : (poly c).coeff 0 = 1 := by
  simp only [poly, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_one, coeff_X]
  split_ifs <;> first | contradiction | omega | ring

theorem value (c : Box b) (z : ℂ) :
    (poly c).eval z = z^(2*b) + 1 - (1 + x c) * (z^(2*b-1) + z) +
      ((x c:ℂ) - y c/2) * (z^(2*b-2) + z^2) + mid c * z^b := by
  simp [poly]

theorem value_conj (c : Box b) (z : ℂ) :
    (poly c).eval (conj z) = conj ((poly c).eval z) := by simp only [value, map_add, map_sub, map_mul, map_pow, map_div₀,
    conj_ofReal, map_one, map_ofNat]

private theorem phase_pow (a : ℝ) (n : ℕ) :
    phasePoint a ^ n = exp ((n:ℂ) * a * I) := by
  rw [phasePoint, ← exp_nat_mul, mul_assoc]

theorem profile_term {j : ℕ} (hj : j ≤ b) (a : ℝ) :
    phasePoint a ^ b * ↑(2 * Real.cos (((b:ℝ)-j)*a)) =
      phasePoint a ^ (2*b-j) + phasePoint a ^ j := by
  rw [ofReal_mul, ofReal_cos, ofReal_ofNat, two_cos, ofReal_mul, ofReal_sub,
    ofReal_natCast, ofReal_natCast, phase_pow, phase_pow, phase_pow, mul_add,
    ← exp_add, ← exp_add, Nat.cast_sub (by omega : j ≤ 2*b)]
  push_cast
  congr 2 <;> ring

theorem value_phase (hb : 7 ≤ b) (c : Box b) (a : ℝ) :
    (poly c).eval (phasePoint a) = phasePoint a ^ b * ↑(profile c a) := by
  have h0 := profile_term (show 0 ≤ b by omega) a
  have h1 := profile_term (show 1 ≤ b by omega) a
  have h2 := profile_term (show 2 ≤ b by omega) a
  norm_num at h0 h1 h2
  rw [value, profile]
  push_cast
  linear_combination -h0 + (1 + (x c:ℂ)) * h1 - ((x c:ℂ) - y c/2) * h2

theorem eval_entry (hb : 7 ≤ b) (c : Box b) (j : Fin (2*b)) :
    (poly c).eval (entry hb c j) = 0 := by
  have he : profile c (angle hb c j) = 0 := (angle_mem hb c j).2
  rw [entry, value_phase hb, he, ofReal_zero, mul_zero]

end Local

end TruthMines.Results.PositiveTwists
