module
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
# Gaussian envelopes for normalized observations

The observation parameter is extended to the ambient quaternion space.
Only the selected variables pay a volume ratio. Normalization is required
in the ambient space and thus also off the unit spheres.
-/

@[expose] public section
namespace PinEnvelope
open MeasureTheory Real Finset
open scoped RealInnerProductSpace
noncomputable section

abbrev Q := EuclideanSpace ℝ (Fin 4)

#check integral_rexp_neg_mul_sq_norm
#check GaussianFourier.integral_rexp_neg_mul_sq_norm
#check integral_add_left_eq_self
#check integral_sub_right_eq_self
#check integral_neg_eq_self
#check integral_fintype_prod_volume_eq_prod
#check integral_integral_swap
#check Integrable.integral_prod_left
#check Integrable.integral_prod_right
#check integrable_add_left_iff
#check integrable_add_right_iff
#check integrable_sub_left_iff
#check integrable_sub_right_iff
#check integral_mono_of_nonneg
#check integral_mono_of_nonneg_ae
#check Integrable.comp_sub_left
#check Integrable.comp_add_left
#check Integrable.comp_sub_right
#check Integrable.comp_add_right
#check Integrable.comp_neg
#check exp_sum
#check exp_nat_mul
#check exp_bound_div_one_sub_of_interval
#check Real.exp_le_one_iff
#check Real.exp_bound
#check real_inner_smul_left
#check norm_sub_sq_real
#check norm_add_sq_real
#check norm_smul
#check inner_self_eq_norm_sq_to_K
#check integral_mul_const
#check PiLp.volume_preserving_toLp
#check MeasureTheory.integral_prod_mul
#check Real.exp_le_iff_le_log
#check Finset.prod_div_distrib
#check MeasureTheory.integral_smul_measure
#check MeasureTheory.MeasurePreserving.integrable_comp
#check measurePreserving_sub_left
#check measurePreserving_add_right
#check MeasureTheory.measurePreserving_add_left
#check MeasureTheory.measurePreserving_add_right
#check MeasureTheory.measurePreserving_neg
#check MeasureTheory.measurePreserving_sub_left
#check Real.exp_half

