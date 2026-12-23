module

public import TruthMines.ThermalPressure.Mass

/-!
# Thermal error for a bounded insertion between two local factors
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open scoped InnerProductSpace ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

variable (T : ThermalTransfer H) {p : ℕ}

/-- Uniform two-sided control suffices for both adjoint insertions. -/
def residual (b c d : ℝ) : ℝ := b^2 * (2*(b^2*d) + 2*c^2)

theorem sandwich_thermal (hp : 0 < p) {U V C : H →L[ℂ] H}
    {b c d : ℝ} (hu : ‖U‖ ≤ b) (hv : ‖V‖ ≤ b)
    (hc : ‖V*C-C*V‖ ≤ c) (hd : thermalSq T p (C-1) ≤ d) :
    thermalSq T p (U*(C-1)*V) ≤ residual b c d := by
  rw [mul_assoc]
  refine (thermalSq_product T hp _ _).trans (mul_le_mul
    (pow_le_pow_left₀ (norm_nonneg _) hu 2) ?_ (thermalSq_nonneg T hp _) (sq_nonneg _))
  rw [show (C-1)*V = V*(C-1) + (C*V-V*C) by
    rw [sub_mul, one_mul, mul_sub, mul_one]; abel]
  have hn : ‖C*V-V*C‖ ≤ c := by rw [norm_sub_rev]; exact hc
  apply (thermalSq_double T hp _ _).trans
  exact add_le_add (mul_le_mul_of_nonneg_left ((thermalSq_product T hp _ _).trans
    (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hv 2) hd
      (thermalSq_nonneg T hp _) (sq_nonneg _))) (by norm_num))
    (mul_le_mul_of_nonneg_left ((thermalSq_le T hp _).trans
      (pow_le_pow_left₀ (norm_nonneg _) hn 2)) (by norm_num))

theorem sandwich_star (hp : 0 < p) {U V C : H →L[ℂ] H}
    {b c d : ℝ} (hu : ‖U‖ ≤ b) (hv : ‖V‖ ≤ b)
    (hc : ‖U*C-C*U‖ ≤ c) (hd : thermalSq T p (star C - 1) ≤ d) :
    thermalSq T p (star (U*(C-1)*V)) ≤ residual b c d := by
  rw [star_mul (U*(C-1)) V, star_mul U (C-1), star_sub, star_one, ← mul_assoc]
  refine sandwich_thermal T hp (by rwa [norm_star]) (by rwa [norm_star]) ?_ hd
  rw [← star_mul C U, ← star_mul U C, ← star_sub, norm_star, norm_sub_rev]
  exact hc

end TruthMines.ThermalPressure
