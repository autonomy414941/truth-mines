/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeRadialWeak
public import TruthMines.Results.KerrDeSitterUniqueness.NativeNewtonScalarGradientSource3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeScalarWeakSchauderThree
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEdgeRadialWeak
import Mathlib.Tactic

/-! # Classical representative of the genuine regular-field radial weak solution

The actual scalar forcing on the radial cylinder belongs to L^{9/2}.
The Newton gradient converts it into the flux of the weak divergence
equation with the correct sign. The scalar weak Schauder theorem
then gives a C^{1,1/3} representative on a smaller true Euclidean
ball. Its equality with the original smooth field is pointwise
*off* the radial axis, by full support of Euclidean volume.
No value of the original field on the null axis is prescribed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal NNReal BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Analysis.EllipticRegularity.DivergenceEllipticOp
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.Campanato
open TruthMines.Results.KerrDeSitterUniqueness.FrozenComparison
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem staticEdge_ball_in_cylinder {r:ℝ}(hr:0<r):
    ball (0:E₃) (r/2)⊆radialOpenCylinder r (-r) r:=by
  intro z hz
  have h:=mem_ball_zero_iff.mp hz
  have J:=radialSplit3_norm_sq z
  have hrad:‖radialProj z‖≤‖z‖:=by nlinarith [norm_nonneg z,norm_nonneg (radialProj z),sq_nonneg (z 2)]
  have hz2:|z 2|≤‖z‖:=by nlinarith [norm_nonneg z,sq_nonneg ‖radialProj z‖,sq_abs (z 2),abs_nonneg (z 2)]
  exact ⟨by linarith,⟨by linarith [(abs_le.mp hz2).1],by linarith [(abs_le.mp hz2).2]⟩⟩

private theorem staticEdge_test_gradient_integral_global {S V:Set E₃}{φ:E₃→ℝ}
    (hV:V⊆S)(hφ:IsSmoothTestOn V φ)(g:Fin 3→E₃→ℝ):
    (∫z in S,∑i:Fin 3,g i z*partialDeriv i φ z)=
      ∫z,∑i:Fin 3,g i z*partialDeriv i φ z:=by
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro z hz
  apply Finset.sum_eq_zero
  intro i _
  rw [(hφ.partialDeriv_test i).eq_zero_of_notMem (fun h=>hz (hV h)),mul_zero]

private theorem staticEdge_regular_smooth_off_axis {r:ℝ}(hr:0<r)(hrπ:r≤Real.pi/8)
    (v p:E₂→ℝ)(t0:ℝ)(upper:Bool)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z):
    ContDiffOn ℝ ∞ (lift3 (cornerStaticRegularField v p upper∘staticEdgeOrbitChart t0 upper))
      (radialOpenCylinderOffAxis r (-r) r):=by
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let V:=Ioo 0 r×ˢIoo (-r) r
  let E:=staticEdgeOrbitChart t0 upper
  have hEsub:MapsTo E V U:=by
    intro w hw
    rw [show E w=staticEdgeOrbitChart t0 upper w from rfl,staticEdgeOrbitChart_coords]
    change 0<(if upper then Real.pi/2-w.1 else w.1)∧(if upper then Real.pi/2-w.1 else w.1)<Real.pi/2
    change w.1∈Ioo 0 r ∧ w.2∈Ioo (-r) r at hw
    cases upper
    · change 0<w.1∧w.1<Real.pi/2
      exact ⟨hw.1.1,by linarith [hw.1.2,Real.pi_pos]⟩
    · change 0<Real.pi/2-w.1∧Real.pi/2-w.1<Real.pi/2
      exact ⟨by linarith [hw.1.2,Real.pi_pos],by linarith [hw.1.1]⟩
  have hReg:ContDiffOn ℝ ∞ (cornerStaticRegularField v p upper) U:=by
    cases upper
    · simpa [cornerStaticRegularField] using (hv.log (fun z hz=>(hpos z hz).ne')).sub hp
    · exact hp
  have hs:ContDiffOn ℝ ∞ (cornerStaticRegularField v p upper∘E) V:=
    hReg.comp (staticEdgeOrbitChart_smooth t0 upper).contDiffOn hEsub
  have hV:IsOpen V:=isOpen_Ioo.prod isOpen_Ioo
  intro z hz
  have hrad:radialPoint z∈V:=⟨⟨norm_pos_iff.mpr hz.2,hz.1.1⟩,hz.1.2⟩
  exact ((hs.contDiffAt (hV.mem_nhds hrad)).comp z (staticRadialPoint_smoothAt hz.2)).contDiffWithinAt

theorem cornerStatic_regular_radial_C1_rep_at_radius
    {r c C Λ Dstar:ℝ}(hr:0<r)(hrπ:r≤Real.pi/8)(hc:0<c)(hC:0≤C)
    (v p σ:E₂→ℝ)(t0:ℝ)(upper:Bool)(H:ℝ≥0)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z):
    let E:=staticEdgeOrbitChart t0 upper
    let h:=cornerStaticRegularField v p upper∘E
    let gp:=staticEdgeCoefficient v t0 upper
    let Qe:=cornerStaticPotential Λ Dstar σ∘E
    let Z:=radialOpenCylinder r (-r) r
    let u:=lift3 h
    let coeff:=lift3 gp
    let F3:=lift3 (fun w=>gp w*Qe w/2)
    (∀z∈Z,4*c/Real.pi≤coeff z∧coeff z≤2*C)→
    HolderOnWith H (1/3:ℝ≥0) coeff Z→IntegrableOn F3 Z→
    HasH1GradOn Z u (fun i=>partialDeriv i u)→
    (scalarConductivityOperator coeff).IsWeakSolutionWithGradOn Z F3 u (fun i=>partialDeriv i u)→
    MemLp F3 (ENNReal.ofReal (9/2:ℝ)) (volume.restrict Z)→
    ∃ρ∈Ioo (0:ℝ) (r/2),∃(w:E₃→ℝ)(K:ℝ≥0),
      w=ᵐ[volume.restrict (closedBall (0:E₃) ρ)]u ∧
      ContDiffOn ℝ 1 w (ball (0:E₃) ρ) ∧
      HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ w) (ball (0:E₃) ρ) ∧
      EqOn w u (ball (0:E₃) ρ∩{z|radialProj z≠0}) ∧
      (∀z∈ball (0:E₃) ρ,∀z'∈ball (0:E₃) ρ,radialPoint z=radialPoint z'→w z=w z'):=by
  intro E h gp Qe Z u coeff F3 hb hH hFI hH1 hweak hF3
  let U:=ball (0:E₃) (r/2)
  have hUsub:U⊆Z:=staticEdge_ball_in_cylinder hr
  have hU:IsOpen U:=isOpen_ball
  have hR:0<r/2:=by positivity
  obtain ⟨N,_,hN2,⟨L,hNL⟩,hNweak⟩:=scalarSource_gradient3 hR (0:E₃) F3
    (hFI.mono_set hUsub) (hF3.mono_measure (Measure.restrict_mono hUsub le_rfl))
  have hα:0<(1/3:ℝ):=by norm_num
  have hα1:(1/3:ℝ)<1:=by norm_num
  have hlam:0<4*c/Real.pi:=by positivity
  have hM:0≤2*C:=by positivity
  have hH' : HolderOnWith H ⟨1/3,hα.le⟩ coeff U:=by
    have J:=hH.mono hUsub
    have E0:(⟨1/3,hα.le⟩:ℝ≥0)=(1/3:ℝ≥0):=by ext;norm_num
    rw [E0];exact J
  have hL' : HolderOnWith L ⟨1/3,hα.le⟩
      (weakGradientVector3 (fun i=>partialDeriv i N)) U:=by
    have J:=hNL.mono (ball_subset_closedBall : U⊆closedBall (0:E₃) (r/2))
    have E0:(⟨1/3,hα.le⟩:ℝ≥0)=(1/3:ℝ≥0):=by ext;norm_num
    rw [E0];exact J
  have haM:∀z∈U,|coeff z|≤2*C:=fun z hz=>by
    rw [abs_of_nonneg (hlam.le.trans (hb z (hUsub hz)).1)]
    exact (hb z (hUsub hz)).2
  have ha0:∀z∈U,4*c/Real.pi≤coeff z:=fun z hz=>(hb z (hUsub hz)).1
  have hameas:AEStronglyMeasurable coeff (volume.restrict U):=
    (hH'.continuousOn (show 0<(⟨1/3,hα.le⟩:ℝ≥0) from hα)).aestronglyMeasurable hU.measurableSet
  have hEq(φ:E₃→ℝ)(hφ:IsSmoothTestOn U φ):
      (∫z in U,∑i:Fin 3,coeff z*partialDeriv i u z*partialDeriv i φ z)=
      ∫z in U,∑i:Fin 3,partialDeriv i N z*partialDeriv i φ z:=by
    have J:=(hweak.2 φ (hφ.mono hUsub)).2.2
    change (∫z in Z,(scalarConductivityOperator coeff).bilinearIntegrand u
      (fun i=>partialDeriv i u) φ (fun j=>partialDeriv j φ) z)=∫z in Z,F3 z*φ z at J
    simp_rw [scalarConductivity_bilinearIntegrand] at J
    rw [staticEdge_test_gradient_integral_global hUsub hφ (fun i z=>coeff z*partialDeriv i u z),
      (hφ.mono hUsub).integral_restrict_eq F3] at J
    rw [staticEdge_test_gradient_integral_global (Subset.refl U) hφ (fun i z=>coeff z*partialDeriv i u z),
      hNweak φ hφ,hφ.integral_restrict_eq F3]
    exact J
  obtain ⟨ρ,hρ,Main⟩:=scalar_divergence_C1_holder_local_three hR hα hα1 hlam hM (0:E₃) H L
  obtain ⟨w,K,hw,hwc,hwH,_⟩:=Main coeff u (fun i=>partialDeriv i u) (fun i=>partialDeriv i N)
    hameas haM ha0 hH' hL' (hH1.mono hUsub) hN2 hEq
  let W:=ball (0:E₃) ρ∩{z:E₃|radialProj z≠0}
  have hW:IsOpen W:=isOpen_ball.inter (isClosed_singleton.preimage radialProj.continuous).isOpen_compl
  have hWsub:W⊆radialOpenCylinderOffAxis r (-r) r:=fun z hz=>
    ⟨hUsub (ball_subset_ball hρ.2.le hz.1),hz.2⟩
  have hWa: w=ᵐ[volume.restrict W]u:=
    hw.filter_mono (ae_mono (Measure.restrict_mono (inter_subset_left.trans ball_subset_closedBall) le_rfl))
  have huc:ContinuousOn u W:=
    (staticEdge_regular_smooth_off_axis hr hrπ v p t0 upper hv hp hpos).continuousOn.mono hWsub
  have heq:EqOn w u W:=Measure.eqOn_open_of_ae_eq hWa hW (hwc.continuousOn.mono inter_subset_left) huc
  have hHw:HolderOnWith K (1/3:ℝ≥0) (fderiv ℝ w) (ball (0:E₃) ρ):=by
    have E0:(⟨1/3,hα.le⟩:ℝ≥0)=(1/3:ℝ≥0):=by ext;norm_num
    rw [←E0];exact hwH
  refine ⟨ρ,hρ,w,K,hw,hwc,hHw,heq,?_⟩
  intro z hz z' hz' hpz
  by_cases hn:radialProj z≠0
  · have hn':radialProj z'≠0:=by
      intro hzero
      have J:=congrArg Prod.fst hpz
      change ‖radialProj z‖=‖radialProj z'‖ at J
      rw [hzero,norm_zero] at J
      exact hn (norm_eq_zero.mp J)
    rw [heq ⟨hz,hn⟩,heq ⟨hz',hn'⟩]
    change h (radialPoint z)=h (radialPoint z')
    rw [hpz]
  · have hzero:radialProj z=0:=not_not.mp hn
    have J:=congrArg Prod.fst hpz
    change ‖radialProj z‖=‖radialProj z'‖ at J
    have hzero':radialProj z'=0:=norm_eq_zero.mp (by rw [←J,hzero,norm_zero])
    have h2:=congrArg Prod.snd hpz
    have E0:z=z':=by
      ext i
      fin_cases i
      · have A:=congrArg (fun w:E₂=>w 0) hzero
        have B:=congrArg (fun w:E₂=>w 0) hzero'
        simpa [radialProj_zero] using A.trans B.symm
      · have A:=congrArg (fun w:E₂=>w 1) hzero
        have B:=congrArg (fun w:E₂=>w 1) hzero'
        simpa [radialProj_one] using A.trans B.symm
      · exact h2
    rw [E0]

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
