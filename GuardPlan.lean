module
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# Integrating good coordinates in a global supporting inequality

The integration domain is an iterated product of intervals. Integrating
a comparison against distant values of a remaining variable only requires
one derivative at the base point, as the path argument below shows.
-/

@[expose] public section
namespace GuardIntegral
open Set Filter MeasureTheory
open scoped Topology
noncomputable section
#check StrictMonoOn.orderIso
#check Homeomorph.homeomorphOfContinuousOpen
#check Continuous.homeoOfEquivCompactToT2
#check Continuous.homeoOfEquivCompactToT2_apply
#check IsCompact.continuousOn_invFunOn
#check isClosedMap_of_compactSpace
#check ContinuousOn.continuousAt
#check continuousOn_iff_continuous_restrict
#check IsCompact.isEmbedding_of_continuous_injOn
#check OrderIso.continuous
#check StrictMonoOn.continuousOn_of_surjOn
#check StrictMonoOn.mapsTo_Ioo
#check StrictMonoOn.image_Icc
#check ContinuousOn.image_Icc
#check Set.invOn_invFunOn
#check Set.InvOn.symm
#check Set.invFunOn_pos
#check Set.InvOn.leftInvOn
#check Set.BijOn.invOn_invFunOn
#check Set.BijOn.symm
#check Set.BijOn.homeomorph
#check Set.BijOn.exists_eq
#check Set.InvOn.continuousOn_symm
#check StrictMonoOn.image_Icc_of_continuousOn
#check MonotoneOn.image_Icc_of_continuousOn
#check intermediate_value_Icc
#check intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
#check Real.mul_rpow
#check intervalIntegral.integral_pos_of_continuousOn_of_exists_pos
#check HasDerivAt.comp
#check HasDerivAt.const_mul
#check HasDerivAt.mul_const
#check HasDerivAt.div_const
#check le_of_tendsto_of_tendsto
#check StrictMonoOn.le_iff_le
end
end GuardIntegral
