module

public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Mesoscopic.Momentum
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The continuum radial integral

The coordinate-space Lebesgue measure goes to Euclidean volume with
Jacobian one. The three-dimensional radial Jacobian then gives the Γ(4)
factor in the normalization.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic

open MeasureTheory Filter
open scoped Topology

open scoped Real
open Set

private abbrev Space := EuclideanSpace ℝ (Fin 3)

theorem radius_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun p => radius p * Real.exp (-(a * radius p))) := by
  let f : ℝ → ℝ := fun t => t * Real.exp (-(a * t))
  have h : Integrable (fun x : Space => f ‖x‖) := by
    rw [integrable_fun_norm_addHaar (volume : Measure Space) (f := f)]
    have hv := integrableOn_rpow_mul_exp_neg_mul_rpow (s := 3) (p := 1)
      (by norm_num) (by norm_num) ha
    have he : (fun y : ℝ => y ^ (Module.finrank ℝ Space - 1) • f y) =
        fun y : ℝ => y ^ (3 : ℝ) * Real.exp (-a * y ^ (1 : ℝ)) := by
      funext y
      simp only [f, Space, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
        Real.rpow_one, neg_mul, Real.rpow_ofNat]
      norm_num
      ring
    rw [he]
    exact hv
  exact (PiLp.volume_preserving_toLp (Fin 3)).integrable_comp_of_integrable h

theorem radius_integral :
    (∫ p, radius p * Real.exp (-radius p)) = 24 * π := by
  let f : ℝ → ℝ := fun t => t * Real.exp (-t)
  have h : (∫ p, radius p * Real.exp (-radius p)) = ∫ x : Space, f ‖x‖ :=
    (PiLp.volume_preserving_toLp (Fin 3)).integral_comp
      (MeasurableEquiv.toLp 2 _).measurableEmbedding (fun x => f ‖x‖)
  rw [h, integral_fun_norm_addHaar (volume : Measure Space) f]
  have hi : (∫ y in Ioi (0 : ℝ), y ^ (Module.finrank ℝ Space - 1) • f y) = 6 := by
    have he : (fun y : ℝ => y ^ (Module.finrank ℝ Space - 1) • f y) =
        fun y : ℝ => y ^ ((4 : ℝ) - 1) * Real.exp (-(1 * y)) := by
      funext y
      norm_num [Space, f]
      ring
    rw [he, Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by norm_num)]
    have hΓ : Real.Gamma 4 = 6 := by
      convert Real.Gamma_nat_eq_factorial 3 using 1 <;> norm_num [Nat.factorial]
    norm_num [hΓ]
  rw [hi]
  simp only [Space, finrank_euclideanSpace, Fintype.card_fin, Measure.real,
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ π * 4 / 3), nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring

end TruthMines.YangMills4DPlaquetteCorrelationLength.Mesoscopic
