/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualNearAngularD
import Mathlib.Tactic

/-! # Regular axial logarithm on the actual quarter meridian

Subtract the logarithm of the actual angular distance, not an unrelated
constant. The resulting derivative moment is a genuine ordinary integral
on the same meridian as Theorem D. A local physical change of variables
will retain the radius factor; this is not a global unweighted bound.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped ENNReal ContDiff Topology
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def nearAngularQuarterRegularLog (S:Space)(i right north:Bool)(c d R:ℝ)(z:E₂):ℝ:=
  quarterAngularPull (nearAngularLog S i right north c d R) z-
    Real.log (nearAngularNormal north d (R/4) z)

def physicalAxisRegularLog (S:Space)(north:Bool)(x:E₂):ℝ:=
  Real.log (S.V (physicalTargetPoint S x))-
    Real.log (nearAngularInwardDistance north (physicalTargetPoint S x))

theorem nearAngularQuarterRegularLog_eq (S:Space)(i right north:Bool)(c d:ℝ){R:ℝ}
    (hr:0<R){z:E₂}(hz:z∈angularMeridianBall i 4):
    nearAngularQuarterRegularLog S i right north c d R z=
      physicalAxisRegularLog S north (nearAngularPhysicalMap S i right north c d (R/4) z):=by
  unfold nearAngularQuarterRegularLog physicalAxisRegularLog
  rw [nearAngularQuarter_log_actual S i right north c d hr hz,nearAngularOrbitMap_eq]
  rw [nearAngularInwardDistance,nearAngularOrbitMap_angular]
  cases north <;> simp

private theorem nearAngularNormal_log_bound {d r:ℝ}(hd:0<d)(hr:0<r)(hrd:r≤d/8)
    (north:Bool){z:E₂}(hz:z∈ball 0 1):
    ‖fderiv ℝ (fun x=>Real.log (nearAngularNormal north d r x)) z‖≤1:=by
  have hn:0<nearAngularNormal north d r z:=lt_of_lt_of_le (by positivity)
    (nearAngularNormal_bounds hd hr hrd north hz).1
  have H:‖fderiv ℝ (fun x=>Real.log (nearAngularNormal north d r x)) z‖≤
      r/nearAngularNormal north d r z:=by
    cases north
    · exact signed_coordinate_log_grad_le d true 1 hr hn
    · exact signed_coordinate_log_grad_le d false 1 hr hn
  exact H.trans ((div_le_iff₀ hn).2 (by linarith [(nearAngularNormal_bounds hd hr hrd north hz).1]))

private theorem nearAngularNormal_smooth (north:Bool)(d r:ℝ):
    ContDiff ℝ ∞ (nearAngularNormal north d r):=by
  have hs:ContDiff ℝ ∞ (fun z:E₂=>(r•z) 1):=
    (EuclideanSpace.proj (𝕜:=ℝ) (1:Fin 2)).contDiff.comp ((r • ContinuousLinearMap.id ℝ E₂).contDiff)
  cases north
  · exact contDiff_const.add hs.neg
  · exact contDiff_const.add hs

private theorem nearAngularLog_quarter_smooth (S:Space)(i right north:Bool)(c:ℝ){d R:ℝ}
    (_hd:0<d)(hd8:d≤1/8)(hR:0<R)(hRd:R≤d/8):
    ContDiff ℝ ∞ (quarterAngularPull (nearAngularLog S i right north c d R)):=by
  have h:2*R<nearAngularCenter north d ∧ nearAngularCenter north d+2*R<Real.pi:=by
    cases north <;> simp only [nearAngularCenter,Bool.false_eq_true,ite_false,ite_true] <;>
      constructor <;> linarith [Real.pi_gt_three]
  have H:ContDiff ℝ ∞ (nearAngularLog S i right north c d R):=
    (unitPhysicalAngularLog_smooth S i right c hR h.1 h.2).comp
      (euclideanPlane.contDiff.comp ((R • ContinuousLinearMap.id ℝ E₂).contDiff))
  exact H.comp (((1/4:ℝ) • ContinuousLinearMap.id ℝ E₂).contDiff)

private theorem fourth_add_one_le {x:ℝ}(hx:0≤x):(x+1)^4≤16*(x^4+1):=by
  by_cases h:x≤1
  · have J:(x+1)^4≤(2:ℝ)^4:=pow_le_pow_left₀ (by positivity) (by linarith) _
    nlinarith [sq_nonneg (x^2)]
  · have J:(x+1)^4≤(2*x)^4:=pow_le_pow_left₀ (by positivity) (by linarith) _
    nlinarith

/-- The actual distance correction costs at most one in the scaled
derivative. All fourth moments below use the very same meridian. -/
theorem nearAngularQuarter_regular_moment
    (S:Space)(T:GlobalTwist S)(i right north:Bool)(c:ℝ){d R K L4:ℝ}
    (hd:0<d)(hd8:d≤1/8)(hR:0<R)(hRd:R≤d/8)
    (H:NearAngularDLocal S T i right north c d R K L4):
    let D:=angularMeridianBall i (1/2)
    let v:=nearAngularQuarterRegularLog S i right north c d R
    IntegrableOn (fun z=>‖fderiv ℝ v z‖^4) D ∧
      (∫z in D,‖fderiv ℝ v z‖^4)≤16*(L4+surfaceMass):=by
  let D:=angularMeridianBall i (1/2)
  let w:=quarterAngularPull (nearAngularLog S i right north c d R)
  let v:=nearAngularQuarterRegularLog S i right north c d R
  let g:=fun z:E₂=>Real.log (nearAngularNormal north d (R/4) z)
  have hD:MeasurableSet D:=angularMeridianBall_measurable _ _
  have hvD:volume D≤ENNReal.ofReal surfaceMass:=angularMeridianBall_half_volume i
  have hf:volume D≠⊤:=ne_top_of_le_ne_top ENNReal.ofReal_ne_top hvD
  have hS:0<surfaceMass:=surfaceMass_pos
  have hm:volume.real D≤surfaceMass:=by
    change (volume D).toReal≤surfaceMass
    rw [←ENNReal.ofReal_le_ofReal_iff hS.le,ENNReal.ofReal_toReal hf];exact hvD
  have hws:ContDiff ℝ ∞ w:=nearAngularLog_quarter_smooth S i right north c hd hd8 hR hRd
  have hg(z:E₂)(hz:z∈D):DifferentiableAt ℝ g z:=by
    have hh:0<nearAngularNormal north d (R/4) z:=lt_of_lt_of_le (by positivity)
      (nearAngularNormal_bounds hd (by positivity) (by linarith) north
        (ball_subset_ball (by norm_num) hz.1)).1
    exact ((nearAngularNormal_smooth north d (R/4)).contDiffAt.log hh.ne').differentiableAt (by simp)
  have hp:∀z∈D,‖fderiv ℝ v z‖^4≤16*(‖fderiv ℝ w z‖^4+1):=by
    intro z hz
    have hE:fderiv ℝ v z=fderiv ℝ w z-fderiv ℝ g z:=
      ((hws.differentiable (by simp) z).hasFDerivAt.sub (hg z hz).hasFDerivAt).fderiv
    have hg1:‖fderiv ℝ g z‖≤1:=nearAngularNormal_log_bound hd (by positivity)
      (by linarith) north (ball_subset_ball (by norm_num) hz.1)
    have hL:‖fderiv ℝ v z‖≤‖fderiv ℝ w z‖+1:=by
      rw [hE];exact (norm_sub_le _ _).trans (add_le_add_right hg1 _)
    exact (pow_le_pow_left₀ (norm_nonneg _) hL 4).trans (fourth_add_one_le (norm_nonneg _))
  have hI:IntegrableOn (fun z=>‖fderiv ℝ w z‖^4) D:=H.2.1
  have hOne:IntegrableOn (fun _:E₂=>(1:ℝ)) D:=integrableOn_const hf
  have hU:IntegrableOn (fun z=>16*(‖fderiv ℝ w z‖^4+1)) D:=(hI.add hOne).const_mul _
  have hM:Measurable (fun z=>‖fderiv ℝ v z‖^4):=
    (measurable_fderiv ℝ v).norm.pow_const _
  have hV:IntegrableOn (fun z=>‖fderiv ℝ v z‖^4) D:=hU.mono' hM.aestronglyMeasurable
    (by filter_upwards [ae_restrict_mem hD] with z hz using by rw [Real.norm_of_nonneg (by positivity)];exact hp z hz)
  refine ⟨hV,?_⟩
  calc
    _≤∫z in D,16*(‖fderiv ℝ w z‖^4+1):=setIntegral_mono_on hV hU hD hp
    _=16*((∫z in D,‖fderiv ℝ w z‖^4)+volume.real D):=by
      rw [integral_const_mul,integral_add hI hOne,setIntegral_const,smul_eq_mul,mul_one]
    _≤16*(L4+surfaceMass):=mul_le_mul_of_nonneg_left (add_le_add H.2.2 hm) (by norm_num)

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
