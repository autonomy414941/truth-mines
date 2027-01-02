/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSixNormalTwistC1Holder
public import TruthMines.Results.KerrDeSitterUniqueness.NativeActualFourthTwistLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean26
import all TruthMines.Results.KerrDeSitterUniqueness.NativeSingleRadialEuclidean61
import all TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialDriftAlgebra
import Mathlib.Tactic

/-! # Actual conditional corner and ordinary-axis fourth-twist lifts

The two plus six and six plus one radial projections are the true
physical meridians. The normal six-block is placed first in the
Hardy integral, with the actual product Haar measure. The genuine
regular fourth-twist source and quotient identities then discharge
the equation inputs of the L12 estimate. No uniform lower-field
estimate or conformal ceiling is deduced in this chapter.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped ENNReal NNReal ContDiff Topology Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

local notation "E₈" => Euclidean 8
local notation "E₇" => Euclidean 7

def fourthTwistProjection26 (w:E₈):E₂:=microscopicEuclidean (radialPoint26 w)
def fourthTwistProjection61 (w:E₇):E₂:=microscopicEuclidean (radialPoint61 w)

theorem fourthTwistProjection26_norm (w:E₈):‖fourthTwistProjection26 w‖=‖w‖:=by
  have H:‖fourthTwistProjection26 w‖^2=‖w‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,EuclideanSpace.norm_sq_eq,sum_fin_eight]
    simp only [Real.norm_eq_abs,sq_abs]
    change ‖radialProj26Left w‖^2+‖radialProj26Right w‖^2=_
    rw [radialProj26Left_norm_sq,radialProj26Right_norm_sq]
    ring
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H

theorem fourthTwistProjection61_norm (w:E₇):‖fourthTwistProjection61 w‖=‖w‖:=by
  have H:‖fourthTwistProjection61 w‖^2=‖w‖^2:=by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two,EuclideanSpace.norm_sq_eq,sum_fin_seven]
    simp only [Real.norm_eq_abs,sq_abs]
    change ‖radialProj61 w‖^2+w 6^2=_
    rw [radialProj61_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H

private theorem fourthTwistProj26_right (w:E₈):
    (euclideanTwoBlockSplit 2 6 w).2=radialProj26Right w:=by
  ext i
  rw [euclideanTwoBlockSplit_snd_apply,radialProj26Right_apply]

private theorem fourthTwistProj61_left (w:E₇):
    (euclideanTwoBlockSplit 6 1 w).1=radialProj61 w:=by
  ext i
  rw [euclideanTwoBlockSplit_fst_apply,radialProj61_apply]

private theorem lift26_dot_eq {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:DoublyEven f)
    (gs:ContDiff ℝ ∞ g)(ge:DoublyEven g)(w:E₈):
    angularEuclideanDot (lift26 f) (lift26 g) w=conformalDot 1 f g (radialPoint26 w):=by
  rw [angularEuclideanDot,lift26_gradientDot fs fe gs ge,flatDot1]

private theorem lift61_dot_eq {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (fe:∀x y,f (-x,y)=f (x,y))(gs:ContDiff ℝ ∞ g)
    (ge:∀x y,g (-x,y)=g (x,y))(w:E₇):
    angularEuclideanDot (lift61 f) (lift61 g) w=conformalDot 1 f g (radialPoint61 w):=by
  rw [angularEuclideanDot,lift61_gradientDot_regular fs fe gs ge,flatDot1]

private theorem packed_dot_eq {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g)(p:OrbitPlane):
    angularEuclideanDot (f∘euclideanPlane) (g∘euclideanPlane) (microscopicEuclidean p)=
      conformalDot 1 f g p:=by
  simp only [angularEuclideanDot,Fin.sum_univ_two,plane_partial (fs.differentiable (by simp) _),
    plane_partial (gs.differentiable (by simp) _),microscopicEuclidean_plane,flatDot1]

theorem lift26_packed_gradient_norm {q:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)(qe:DoublyEven q)(w:E₈):
    ‖fderiv ℝ (lift26 q) w‖=‖fderiv ℝ (q∘euclideanPlane) (fourthTwistProjection26 w)‖:=by
  have H:angularEuclideanDot (lift26 q) (lift26 q) w=
      angularEuclideanDot (q∘euclideanPlane) (q∘euclideanPlane) (fourthTwistProjection26 w):=
    (lift26_dot_eq qs qe qs qe w).trans (packed_dot_eq qs qs _).symm
  rw [angularEuclideanDot_sq,angularEuclideanDot_sq] at H
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H

theorem lift61_packed_gradient_norm {q:OrbitPlane→ℝ}(qs:ContDiff ℝ ∞ q)
    (qe:∀x y,q (-x,y)=q (x,y))(w:E₇):
    ‖fderiv ℝ (lift61 q) w‖=‖fderiv ℝ (q∘euclideanPlane) (fourthTwistProjection61 w)‖:=by
  have H:angularEuclideanDot (lift61 q) (lift61 q) w=
      angularEuclideanDot (q∘euclideanPlane) (q∘euclideanPlane) (fourthTwistProjection61 w):=
    (lift61_dot_eq qs qe qs qe w).trans (packed_dot_eq qs qs _).symm
  rw [angularEuclideanDot_sq,angularEuclideanDot_sq] at H
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp H

private theorem packed_quotient_eq {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (i:Fin 2)(p:OrbitPlane)(h:orbD i f p=(microscopicEuclidean p) i*g p)
    (hp:(microscopicEuclidean p) i≠0):
    g p=partialDeriv i (f∘euclideanPlane) (microscopicEuclidean p)/(microscopicEuclidean p) i:=by
  rw [plane_partial (fs.differentiable (by simp) _),microscopicEuclidean_plane,h]
  field_simp

private theorem packed_log_quotient_eq {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (i:Fin 2)(p:OrbitPlane)(h:orbD i f p=(microscopicEuclidean p) i*g p)
    (hf:0<f p)(hp:(microscopicEuclidean p) i≠0):
    g p/f p=partialDeriv i (fun y:E₂=>Real.log (f (euclideanPlane y)))
      (microscopicEuclidean p)/(microscopicEuclidean p) i:=by
  have H:0<(f∘euclideanPlane) (microscopicEuclidean p):=by
    simpa [Function.comp_def,microscopicEuclidean_plane] using hf
  rw [show partialDeriv i (fun y:E₂=>Real.log (f (euclideanPlane y)))
      (microscopicEuclidean p)=
      ((f∘euclideanPlane) (microscopicEuclidean p))⁻¹*
        partialDeriv i (f∘euclideanPlane) (microscopicEuclidean p) from by
      have Dlog:HasFDerivAt (fun y:E₂=>Real.log (f (euclideanPlane y)))
          (((f∘euclideanPlane) (microscopicEuclidean p))⁻¹ •
            fderiv ℝ (f∘euclideanPlane) (microscopicEuclidean p)) (microscopicEuclidean p):=
        ((fs.comp euclideanPlane.contDiff).differentiable (by simp) _).hasFDerivAt.log H.ne'
      unfold partialDeriv
      rw [Dlog.fderiv]
      rfl,
    plane_partial (fs.differentiable (by simp) _),microscopicEuclidean_plane,h]
  simp only [Function.comp_apply,microscopicEuclidean_plane]
  field_simp [hf.ne']

/-- Actual corner fourth-twist lift, conditional on the stated
lower-field bounds and the actual regular twist value ceiling. -/
theorem cornerPhysical_fourthTwist_C1_of_meridional_data {R M W:ℝ}{H:ℝ≥0}
    (hR:0<R)(hR4:R≤1/4)(hM:0≤M)(hW:0≤W):
    ∃C:ℝ≥0,∀(S:Space)(T:GlobalTwist S)(right north:Bool),R<S.μ*Real.pi→
      let q:=cornerPhysicalDensityProfile S right north
      let v:=cornerPhysicalVLog S right north
      let z:=cornerPhysicalTwistZ S T right north
      SixNormalMeridianData 1 (q∘euclideanPlane) (v∘euclideanPlane) R W H→
      (∀x∈closedBall (0:E₂) R,|z (euclideanPlane x)|≤M)→
      SixNormalTwistC1Data (lift26 z) (R/32) C:=by
  let split:E₈→Euclidean 6×Euclidean 2:=Prod.swap∘euclideanTwoBlockSplit 2 6
  have hm:MeasurePreserving split volume ((volume:Measure (Euclidean 6)).prod volume):=
    Measure.measurePreserving_swap.comp (euclideanTwoBlockSplit_measurePreserving 2 6)
  have hNorm:∀w,‖(split w).1‖≤‖w‖∧‖(split w).2‖≤‖w‖:=
    fun w=>⟨(euclideanTwoBlockSplit_norm_le 2 6 w).2,(euclideanTwoBlockSplit_norm_le 2 6 w).1⟩
  have hπ:∀w∈ball (0:E₈) R,fourthTwistProjection26 w∈closedBall 0 R∧
      fourthTwistProjection26 w 1=‖(split w).1‖:=by
    intro w hw
    refine ⟨?_,?_⟩
    · rw [mem_closedBall_zero_iff,fourthTwistProjection26_norm]
      exact (mem_ball_zero_iff.mp hw).le
    · change ‖radialProj26Right w‖=‖(euclideanTwoBlockSplit 2 6 w).2‖
      rw [fourthTwistProj26_right]
  obtain ⟨C,HC⟩:=sixNormalTwist_C1_of_quotient_data (n:=8) (by norm_num) (by norm_num)
    hR (by linarith) hM hW split hm hNorm 1 fourthTwistProjection26 hπ (H:=H)
  refine ⟨C,?_⟩
  intro S T right north hRx q v z hd hZ
  obtain ⟨hq,hv,hqs,_,hqY,hvs,_,hvY,hEq⟩:=cornerPhysical_fourthTwist_lift26 S T right north
  have qs:=cornerPhysicalDensityProfile_smooth S right north
  have qe:=cornerPhysicalDensityProfile_even S right north
  have vs:=cornerPhysicalVLog_smooth S right north
  have ve:=cornerPhysicalVLog_even S right north
  have zs:=cornerPhysicalTwistZ_smooth S T right north
  have ze:=cornerPhysicalTwistZ_even S T right north
  let Gq:=fun w=>hq (radialPoint26 w)/q (radialPoint26 w)
  let Gv:=fun w=>hv (radialPoint26 w)
  have hmQ:Measurable Gq:=
    (hqs.continuous.comp radialPoint26_continuous).measurable.div
      (qs.continuous.comp radialPoint26_continuous).measurable
  have hmV:Measurable Gv:=(hvs.continuous.comp radialPoint26_continuous).measurable
  have HL(w:E₈):euclideanPlane (fourthTwistProjection26 w)=radialPoint26 w:=
    microscopicEuclidean_plane _
  have hZ':∀w∈closedBall (0:E₈) R,|lift26 z w|≤M:=by
    intro w hw
    have H:fourthTwistProjection26 w∈closedBall 0 R:=by
      rw [mem_closedBall_zero_iff,fourthTwistProjection26_norm];exact mem_closedBall_zero_iff.mp hw
    change |z (radialPoint26 w)|≤M
    simpa only [HL] using hZ _ H
  refine HC (q∘euclideanPlane) (v∘euclideanPlane) (lift26 q) (lift26 v) (lift26 z) Gq Gv hd
    (lift26_smooth qs qe) (lift26_smooth vs ve) (lift26_smooth zs ze) hZ' ?_
    hmQ.aestronglyMeasurable hmV.aestronglyMeasurable ?_ ?_
  · intro w hw
    exact ⟨congrArg q (HL w).symm,congrArg v (HL w).symm,
      lift26_packed_gradient_norm qs qe w,lift26_packed_gradient_norm vs ve w⟩
  · intro w hw hnz
    have H:=hπ w hw
    have hp:0<q (radialPoint26 w):=by
      have J:=hd.q_positive _ (closedBall_subset_ball (by linarith) H.1)
      simpa only [Function.comp_apply,HL] using J
    have hn:fourthTwistProjection26 w 1≠0:=by rw [H.2];exact norm_ne_zero_iff.mpr hnz
    exact ⟨packed_log_quotient_eq qs 1 _ (hqY _) hp hn,packed_quotient_eq vs 1 _ (hvY _) hn⟩
  · intro w hw
    have H:=hπ w hw
    have HX:‖fourthTwistProjection26 w‖≤R:=mem_closedBall_zero_iff.mp H.1
    have hx:(radialPoint26 w).1≤R:=
      (le_abs_self _).trans ((microscopic_coordinate_abs_le (fourthTwistProjection26 w) 0).trans HX)
    have hy:(radialPoint26 w).2≤R:=
      (le_abs_self _).trans ((microscopic_coordinate_abs_le (fourthTwistProjection26 w) 1).trans HX)
    rw [hEq w (hx.trans_lt hRx) (hy.trans hR4),regularFourthTwistSource,
      lift26_dot_eq qs qe zs ze,lift26_dot_eq vs ve zs ze]
    rfl

/-- Actual ordinary-axis fourth-twist lift, with the true
longitudinal margins preserved. -/
theorem axisPhysical_fourthTwist_C1_of_meridional_data {R M W:ℝ}{H:ℝ≥0}
    (hR:0<R)(hR4:R≤1/4)(hM:0≤M)(hW:0≤W):
    ∃C:ℝ≥0,∀(S:Space)(T:GlobalTwist S)(north:Bool)(c:ℝ),R≤c→c+R≤S.μ*Real.pi→
      let q:=axisPhysicalDensityProfile S north c
      let v:=axisPhysicalVLog S north c
      let z:=axisPhysicalTwistZ S T north c
      SixNormalMeridianData 0 (q∘euclideanPlane) (v∘euclideanPlane) R W H→
      (∀x∈closedBall (0:E₂) R,|z (euclideanPlane x)|≤M)→
      SixNormalTwistC1Data (lift61 z) (R/32) C:=by
  let split:=euclideanTwoBlockSplit 6 1
  have hm:MeasurePreserving split volume ((volume:Measure (Euclidean 6)).prod volume):=
    euclideanTwoBlockSplit_measurePreserving 6 1
  have hNorm:∀w,‖(split w).1‖≤‖w‖∧‖(split w).2‖≤‖w‖:=euclideanTwoBlockSplit_norm_le 6 1
  have hπ:∀w∈ball (0:E₇) R,fourthTwistProjection61 w∈closedBall 0 R∧
      fourthTwistProjection61 w 0=‖(split w).1‖:=by
    intro w hw
    refine ⟨?_,?_⟩
    · rw [mem_closedBall_zero_iff,fourthTwistProjection61_norm]
      exact (mem_ball_zero_iff.mp hw).le
    · change ‖radialProj61 w‖=‖(euclideanTwoBlockSplit 6 1 w).1‖
      rw [fourthTwistProj61_left]
  obtain ⟨C,HC⟩:=sixNormalTwist_C1_of_quotient_data (n:=7) (by norm_num) (by norm_num)
    hR (by linarith) hM hW split hm hNorm 0 fourthTwistProjection61 hπ (H:=H)
  refine ⟨C,?_⟩
  intro S T north c hc hc' q v z hd hZ
  obtain ⟨hq,hv,hqs,_,hqX,hvs,_,hvX,hEq⟩:=axisPhysical_fourthTwist_lift61 S T north c
  have qs:=axisPhysicalDensityProfile_smooth S north c
  have qe:=axisPhysicalDensityProfile_even S north c
  have vs:=axisPhysicalVLog_smooth S north c
  have ve:=axisPhysicalVLog_even S north c
  have zs:=axisPhysicalTwistZ_smooth S T north c
  have ze:=axisPhysicalTwistZ_even S T north c
  let Gq:=fun w=>hq (radialPoint61 w)/q (radialPoint61 w)
  let Gv:=fun w=>hv (radialPoint61 w)
  have hmQ:Measurable Gq:=
    (hqs.continuous.comp radialPoint61_continuous).measurable.div
      (qs.continuous.comp radialPoint61_continuous).measurable
  have hmV:Measurable Gv:=(hvs.continuous.comp radialPoint61_continuous).measurable
  have HL(w:E₇):euclideanPlane (fourthTwistProjection61 w)=radialPoint61 w:=
    microscopicEuclidean_plane _
  have hZ':∀w∈closedBall (0:E₇) R,|lift61 z w|≤M:=by
    intro w hw
    have H:fourthTwistProjection61 w∈closedBall 0 R:=by
      rw [mem_closedBall_zero_iff,fourthTwistProjection61_norm];exact mem_closedBall_zero_iff.mp hw
    change |z (radialPoint61 w)|≤M
    simpa only [HL] using hZ _ H
  refine HC (q∘euclideanPlane) (v∘euclideanPlane) (lift61 q) (lift61 v) (lift61 z) Gq Gv hd
    (lift61_smooth qs qe) (lift61_smooth vs ve) (lift61_smooth zs ze) hZ' ?_
    hmQ.aestronglyMeasurable hmV.aestronglyMeasurable ?_ ?_
  · intro w hw
    exact ⟨congrArg q (HL w).symm,congrArg v (HL w).symm,
      lift61_packed_gradient_norm qs qe w,lift61_packed_gradient_norm vs ve w⟩
  · intro w hw hnz
    have H:=hπ w hw
    have hp:0<q (radialPoint61 w):=by
      have J:=hd.q_positive _ (closedBall_subset_ball (by linarith) H.1)
      simpa only [Function.comp_apply,HL] using J
    have hn:fourthTwistProjection61 w 0≠0:=by rw [H.2];exact norm_ne_zero_iff.mpr hnz
    exact ⟨packed_log_quotient_eq qs 0 _ (hqX _) hp hn,packed_quotient_eq vs 0 _ (hvX _) hn⟩
  · intro w hw
    have HX:‖fourthTwistProjection61 w‖<R:=by
      rw [fourthTwistProjection61_norm];exact mem_ball_zero_iff.mp hw
    have hx:(radialPoint61 w).1≤R:=
      (le_abs_self _).trans ((microscopic_coordinate_abs_le (fourthTwistProjection61 w) 0).trans HX.le)
    have hy:|(radialPoint61 w).2|<R:=
      (microscopic_coordinate_abs_le (fourthTwistProjection61 w) 1).trans_lt HX
    have hy':(radialPoint61 w).2∈Ioo (-c) (S.μ*Real.pi-c):=by
      obtain ⟨l,h⟩:=abs_lt.mp hy
      exact ⟨by linarith,by linarith⟩
    rw [hEq w (hx.trans hR4) hy',regularFourthTwistSource,
      lift61_dot_eq qs qe zs ze,lift61_dot_eq vs ve zs ze]
    rfl

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
