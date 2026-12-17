import TruthMines.PlanarPhoton.FullTurn

/-!
# Sharpness on the round circle
-/
noncomputable section

namespace TruthMines.PlanarPhoton

open Set Filter MeasureTheory
open scoped Topology Real
open scoped InnerProductSpace

open Complex

def roundCircle (t : ℝ) : ℂ := exp (↑t * (2 * ↑π * I))

private theorem factor_ne : (2 * (π:ℂ) * I) ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero

private theorem round_deriv (t : ℝ) :
    deriv roundCircle t = roundCircle t * (2 * ↑π * I) := by
  simpa only [roundCircle, ofReal_one, one_mul] using!
    ((((hasDerivAt_id' t).ofReal_comp).mul_const (2 * (π:ℂ) * I)).cexp.deriv)

theorem round_curve : Curve roundCircle where
  smooth := Complex.contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const)
  regular t := by rw [round_deriv]; exact mul_ne_zero (exp_ne_zero _) factor_ne
  periodic t := by simp only [roundCircle, ofReal_add, ofReal_one, add_mul, one_mul]; exact exp_periodic _
  simple t s lt le he := by
    obtain ⟨k,hk⟩ := exp_eq_exp_iff_exists_int.mp he
    rw [← add_mul] at hk
    have e : t = s + k := ofReal_injective (by
      rw [ofReal_add, ofReal_intCast]
      exact mul_right_cancel₀ factor_ne hk)
    have h1 : k < 0 := by exact_mod_cast (show (k:ℝ) < 0 by linarith)
    have h2 : -1 < k := by exact_mod_cast (show (-1:ℝ) < k by linarith)
    omega

private theorem round_norm (t : ℝ) : ‖roundCircle t‖ = 1 := by
  rw [roundCircle, show (t:ℂ) * (2*↑π*I) = ↑(t*(2*π)) * I by push_cast; ring]
  exact norm_exp_ofReal_mul_I _

theorem circle_photon : photonNumber roundCircle = 2 * π^2 :=
  (round_curve.circular (o := 0) zero_lt_one (by simpa only [sub_zero] using round_norm)).1

/-- Ruijsenaars–Stodolsky's planar minimum conjecture. -/
theorem circle_minimizes : IsLeast (photonNumber '' {z | Curve z}) (2 * π^2) :=
  ⟨⟨roundCircle, round_curve, circle_photon⟩, by
    rintro _ ⟨z,hz,rfl⟩
    exact planar_photon_lower_bound hz⟩

end TruthMines.PlanarPhoton
