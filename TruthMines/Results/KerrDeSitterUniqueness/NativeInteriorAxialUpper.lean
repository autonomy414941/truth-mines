/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorDensityBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBusemannAxialGradient
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
import Mathlib.Tactic

/-! In a physical interior disk sigma already has a pointwise upper
bound. The exact Busemann gradient bound makes the axial radius
Lipschitz on this disk. Its value at one point is controlled by the
absolute integral of its logarithm. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

/-- An actual pointwise upper bound for the physical axial radius
at every center a fixed positive distance from all four edges. -/
theorem nativeInterior_axial_upper {Λ J δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C>0,∀ (S:Space)(T:GlobalTwist S)(c:E₂),S.Λ=Λ→T.J=J→
      c 0∈Icc δ (S.μ*Real.pi-δ)→c 1∈Icc δ (Real.pi-δ)→
      physicalTargetScalar S S.V c≤C:=by
  obtain ⟨R,hR,M,hM,hrδ,H⟩:=nativeInterior_p_disk_bounds hΛ hJ hδ hδ'
  obtain ⟨K,HK⟩:=fixedSpin_interior_sigma_upper_physical hΛ hJ
    (by linarith:0<δ/2) (by linarith:δ/2<Real.pi/2)
  let m:=Real.pi*R^2
  have hm:0<m:=by dsimp [m];positivity
  let B:=M/m+1
  let C:=Real.exp B+4*Real.exp K*R
  refine ⟨C,by dsimp [C];positivity,?_⟩
  intro S T c hS hT hc0 hc1
  obtain ⟨hU,hs,hi,hig,hM0,hM1⟩:=H S T c hS hT hc0 hc1
  let p:=physicalCoord S T 1
  let v:=physicalTargetScalar S S.V
  have hv_s:ContDiff ℝ ∞ v:=(V_smooth S).comp (physicalTargetPoint_smooth S)
  have hJ':actualSpin S=T.J:=T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have hsub:ball c R⊆ball c (3*R):=ball_subset_ball (by linarith)
  have hI:IntegrableOn (fun z=>|p z|) (ball c R):=hi.mono_set hsub
  have hmass:(∫z in ball c R,|p z|)≤M:=
    (setIntegral_mono_set hi (Eventually.of_forall fun z=>abs_nonneg (p z)) hsub.eventuallySubset).trans hM0
  have hsmall:∃ z∈ball c R,p z≤B:=by
    by_contra! hn
    have hIc:IntegrableOn (fun _ :E₂=>B) (ball c R):=integrableOn_const measure_ball_lt_top.ne
    have he:(∫ _ in ball c R,B)=m*B:=by
      rw [setIntegral_const,smul_eq_mul,plane_ball_real_volume c hR.le]
    have hle: m*B≤M:=by
      rw [←he]
      exact (setIntegral_mono_on hIc hI measurableSet_ball
        (fun z hz=>(hn z hz).le.trans (le_abs_self _))).trans hmass
    have H0:m*B=M+m:=by
      dsimp [B]
      field_simp [hm.ne']
    linarith
  obtain ⟨z,hz,hzp⟩:=hsmall
  have hInt(w:E₂)(hw:w∈ball c R):w∈interiorDomain2 S:=
    hU (ball_subset_ball (by linarith) hw)
  have hVpos:0<v z:=V_pos S (physicalTargetPoint_mem_exterior S (hInt z hz))
  have he:p z=Real.log (v z):=by
    change (actualTargetBackground S T).p _=_
    rw [nativeOpenHorizon_target_p_eq]
    rfl
  have hvB:v z≤Real.exp B:=by
    rw [←Real.exp_log hVpos,←he]
    exact Real.exp_le_exp.mpr hzp
  have hGrad(w:E₂)(hw:w∈ball c R):‖fderiv ℝ v w‖≤4*Real.exp K:=by
    have hdist:‖w-c‖<R:=mem_ball.mp hw
    have h0:|w 0-c 0|<R:=(microscopic_coordinate_abs_le (w-c) 0).trans_lt hdist
    have h1:|w 1-c 1|<R:=(microscopic_coordinate_abs_le (w-c) 1).trans_lt hdist
    rw [abs_lt] at h0 h1
    have hσ:=HK S hS (hJ'.trans hT) w
      ⟨by linarith [hc0.1],by linarith [hc0.2]⟩
      ⟨by linarith [hc1.1],by linarith [hc1.2]⟩
    have hg:=physicalAxialRadius_gradient_le S T (hT.trans_ne hJ) (hInt w hw)
    rw [←gradientMagnitude_sq_eq_gradSq] at hg
    have hg':‖fderiv ℝ v w‖^2≤16*Real.exp (2*K):=
      hg.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by norm_num))
    rw [show 2*K=K+K by ring,Real.exp_add] at hg'
    nlinarith [norm_nonneg (fderiv ℝ v w),Real.exp_pos K]
  have H0:‖v c-v z‖≤4*Real.exp K*‖c-z‖:=
    (convex_ball c R).norm_image_sub_le_of_norm_fderiv_le
      (fun w _=>hv_s.differentiable (by simp) w)
      (fun w hw=>hGrad w hw) hz (mem_ball_self hR)
  have hdist:‖c-z‖≤R:=by rw [norm_sub_rev];exact (mem_ball.mp hz).le
  have H1:v c-v z≤4*Real.exp K*R:=by
    have h: v c-v z≤‖v c-v z‖:=by rw [Real.norm_eq_abs]; exact le_abs_self _
    exact h.trans (H0.trans (mul_le_mul_of_nonneg_left hdist (by positivity)))
  change v c≤C
  dsimp [C]
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
