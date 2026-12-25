module

public import TruthMines.Results.Unlinking.Basic
public import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Gaussian densities and dilations -/

@[expose] public noncomputable section

open scoped Classical RealInnerProductSpace ENNReal NNReal
open Set Filter Topology MeasureTheory ProbabilityTheory WithLp
namespace TruthMines.Results.Unlinking


def c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹
def rho (x : ℝ) : ℝ := c * Real.exp (-(x^2) / 2)
def weight (x : V) : ℝ := c^3 * Real.exp (-(‖x‖^2) / 2)

theorem c_pos : 0 < c := by unfold c; positivity
theorem rho_pos (x : ℝ) : 0 < rho x := mul_pos c_pos (Real.exp_pos _)
theorem weight_pos (x : V) : 0 < weight x := mul_pos (pow_pos c_pos _) (Real.exp_pos _)
@[fun_prop] theorem continuous_rho : Continuous rho := by unfold rho; fun_prop
@[fun_prop] theorem continuous_weight : Continuous weight := by unfold weight; fun_prop

theorem gamma_density : γ = volume.withDensity (fun x => ENNReal.ofReal (rho x)) := by
  rw [γ, gaussianReal_of_var_ne_zero 0 one_ne_zero, gaussianPDF_def, gaussianPDFReal_def]
  simp [rho, c]

theorem mu_density : μ = volume.withDensity (fun x => ENNReal.ofReal (weight x)) := by
  have hm := continuous_rho.measurable.ennreal_ofReal
  have hp : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (rho z.1) * ENNReal.ofReal (rho z.2)) :=
    (hm.comp measurable_fst).mul (hm.comp measurable_snd)
  ext s hs
  rw [← vector_gaussian.map_eq, Measure.map_apply vector_gaussian.measurable hs, triple,
    gamma_density, prod_withDensity hm hm, prod_withDensity hm hp,
    withDensity_apply _ (vector_gaussian.measurable hs), withDensity_apply _ hs,
    ← vector_volume.map_eq, setLIntegral_map hs continuous_weight.measurable.ennreal_ofReal
      vector_volume.measurable]
  refine lintegral_congr fun p => ?_
  rw [← ENNReal.ofReal_mul (rho_pos p.2.1).le, ← ENNReal.ofReal_mul (rho_pos p.1).le]
  simp only [weight, vector_norm, rho]
  congr 1
  rw [show -(p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2) / 2 =
    -(p.1^2)/2 + (-(p.2.1^2)/2 + -(p.2.2^2)/2) by ring, Real.exp_add, Real.exp_add]
  ring

theorem integrable_mu (f : V → ℝ) :
    Integrable f μ ↔ Integrable (fun x => weight x * f x) := by
  rw [mu_density, integrable_withDensity_iff_integrable_smul'
    continuous_weight.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (weight_pos _).le]

theorem integral_mu (f : V → ℝ) :
    ∫ x, f x ∂μ = ∫ x, weight x * f x := by
  rw [mu_density, integral_withDensity_eq_integral_toReal_smul
    continuous_weight.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (weight_pos _).le]


theorem integrable_gamma (f : ℝ → ℝ) :
    Integrable f γ ↔ Integrable (fun x => rho x * f x) := by
  rw [gamma_density, integrable_withDensity_iff_integrable_smul'
    continuous_rho.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (rho_pos _).le]

theorem integral_gamma (f : ℝ → ℝ) :
    ∫ x, f x ∂γ = ∫ x, rho x * f x := by
  rw [gamma_density, integral_withDensity_eq_integral_toReal_smul
    continuous_rho.measurable.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simp [ENNReal.toReal_ofReal (rho_pos _).le]

theorem weight_mass : ∫ x, weight x = 1 := by
  simpa using (integral_mu (fun _ => 1)).symm

theorem dilate_mass {R : ℝ} (hR : 0 < R) :
    ∫ x : V, weight (R⁻¹ • x) = R^3 := by
  rw [Measure.integral_comp_smul_of_nonneg volume weight R⁻¹ (hR := by positivity),
    weight_mass, smul_eq_mul]
  simp [V]

theorem dilate_integrable {R : ℝ} (hR : 0 < R) :
    Integrable (fun x : V => weight (R⁻¹ • x)) := by
  by_contra hn
  exact (pow_pos hR 3).ne' ((dilate_mass hR).symm.trans (integral_undef hn))

end TruthMines.Results.Unlinking
