module

public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A cutoff estimate for squared energy discrepancies

Below the cutoff the two energies are compared using the coupled
matrix error. Above it, exponential tails on both marginals suffice.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

private theorem tail_square {R K t : ℝ} (hR : 0 < R) (ht : 0 ≤ t) (hK : K ≤ t) :
    t ^ 2 ≤ 16 * R ^ 2 * Real.exp (-K / (2 * R)) * Real.exp (t / R) := by
  have hx : t ≤ 4 * R * Real.exp (t / (4 * R)) := by
    rw [mul_comm, ← div_le_iff₀ (by positivity)]
    linarith only [Real.add_one_le_exp (t / (4 * R))]
  refine (pow_le_pow_left₀ ht hx 2).trans ?_
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, mul_assoc (16 * _), ← Real.exp_add]
  have he : t / (4 * R) + t / (4 * R) ≤ -K / (2 * R) + t / R := by
    field_simp
    linarith only [hK]
  rw [show (4 * R) ^ 2 = 16 * R ^ 2 by ring]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)

theorem cut_square {R K x y e : ℝ} (hR : 1 ≤ R) (hK : 0 ≤ K) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (he : 0 ≤ e) (h : (x - y) ^ 2 ≤ 2 * max x y * e) :
    (x - y) ^ 2 ≤ 2 * K * e +
      16 * R ^ 2 * Real.exp (-K / (2 * R)) * (Real.exp x + Real.exp (y / R)) := by
  have hR' := zero_lt_one.trans_le hR
  rcases le_total (max x y) K with hk | hk
  · exact le_add_of_le_of_nonneg (h.trans (by gcongr)) (by positivity)
  apply le_add_of_nonneg_of_le (by positivity)
  have h0 := hx.trans (le_max_left x y)
  have hab : |x - y| ≤ max x y := by
    rw [abs_le]
    constructor <;> linarith only [hx, hy, le_max_left x y, le_max_right x y]
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) hab 2).trans ((tail_square hR' h0 hk).trans ?_)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy]
    exact le_add_of_nonneg_left (Real.exp_pos _).le
  · rw [max_eq_left hyx]
    exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (div_le_self hx hR)) (Real.exp_pos _).le

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
