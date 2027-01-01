/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorLogAxial3
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialMeasure3
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskAbsoluteL2
public import TruthMines.Results.KerrDeSitterUniqueness.NativeMoserLogisticLowerBound3
import Mathlib.Tactic

/-! The planar logarithmic axial radius transfers its actual local
square integral to the flat three-dimensional lift. The normalized
density comparison and its actual conductivity inequality then
give a uniform interior lower bound by the proved Moser theorem. -/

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
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.MoserLocal

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem flatPull_square_integral_bound (p:E₂→ℝ)(c:E₂){R:ℝ}(hR:0<R)
    (hi:IntegrableOn (fun z=>p z^2) (ball c R)):
    IntegrableOn (fun z=>(p (radialProj z))^2) (ball (interiorFlatCenter3 c) R) ∧
    (∫z in ball (interiorFlatCenter3 c) R,(p (radialProj z))^2)≤
      (2*R)*(∫z in ball c R,p z^2):=by
  let B:=ball c R
  let I:=Icc (-R) R
  let D:=ball (interiorFlatCenter3 c) R
  let g₀:=B.indicator (fun z=>p z^2)
  let g₁:=I.indicator (fun _ :ℝ=>(1:ℝ))
  let G:=fun z:E₂×ℝ=>g₀ z.1*g₁ z.2
  have i₀:Integrable g₀ volume:=(integrable_indicator_iff measurableSet_ball).2 hi
  have i₁:Integrable g₁ volume:=(integrable_indicator_iff measurableSet_Icc).2
    (show IntegrableOn (fun _ :ℝ=>(1:ℝ)) I volume from integrableOn_const measure_Icc_lt_top.ne)
  have iG:Integrable G ((volume:Measure E₂).prod (volume:Measure ℝ)):=i₀.mul_prod i₁
  have iC:Integrable (G∘radialSplit) volume:=radialSplit_measurePreserving.integrable_comp_of_integrable iG
  have hmap(z:E₃)(hz:z∈D):radialProj z∈B ∧ z 2∈I:=by
    have h0:dist (radialProj z) c<R:=(radialProj_dist_center_le z c).trans_lt hz
    have h1:|z 2|≤dist z (interiorFlatCenter3 c):=by
      rw [dist_eq_norm]
      have H:=radialSplit3_norm_sq (z-interiorFlatCenter3 c)
      change ‖z-interiorFlatCenter3 c‖^2=‖radialProj (z-interiorFlatCenter3 c)‖^2+(z 2-0)^2 at H
      nlinarith [norm_nonneg (radialProj (z-interiorFlatCenter3 c)),
        norm_nonneg (z-interiorFlatCenter3 c),abs_nonneg (z 2),sq_abs (z 2)]
    have h2:|z 2|<R:=h1.trans_lt hz
    exact ⟨h0,⟨(abs_lt.mp h2).1.le,(abs_lt.mp h2).2.le⟩⟩
  have hEq:EqOn (G∘radialSplit) (fun z=>p (radialProj z)^2) D:=by
    intro z hz
    change g₀ (radialProj z)*g₁ (z 2)=_
    rw [show g₀ (radialProj z)=p (radialProj z)^2 from indicator_of_mem (hmap z hz).1 _,
      show g₁ (z 2)=1 from indicator_of_mem (hmap z hz).2 _,mul_one]
  have hnn(z:E₃):0≤(G∘radialSplit) z:=by
    unfold G g₀ g₁
    exact mul_nonneg (indicator_nonneg (fun _ _=>sq_nonneg _) _) (indicator_nonneg (fun _ _=>zero_le_one) _)
  have HInt:IntegrableOn (G∘radialSplit) D:=iC.integrableOn
  have hInt:IntegrableOn (fun z=>(p (radialProj z))^2) D:=HInt.congr_fun hEq measurableSet_ball
  have hI: (∫ z,g₀ z ∂(volume:Measure E₂))=∫z in B,p z^2:=integral_indicator measurableSet_ball
  have hI':(∫ z,g₁ z ∂(volume:Measure ℝ))=2*R:=by
    change (∫ z,I.indicator (fun _ :ℝ=>(1:ℝ)) z)=_
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one,
      measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (by linarith : 0≤R-(-R))]
    ring
  have hG:(∫ z,G z ∂(volume:Measure E₂).prod (volume:Measure ℝ))=
      (2*R)*(∫z in B,p z^2):=by
    rw [show G=(fun z:E₂×ℝ=>g₀ z.1*g₁ z.2) from rfl,integral_prod_mul,hI,hI']
    ring
  have hm:∫ z,G z ∂Measure.map radialSplit volume=∫ z,G z ∂(volume:Measure E₂).prod (volume:Measure ℝ):=by
    rw [radialSplit_measurePreserving.map_eq]
  have hm':AEStronglyMeasurable G (Measure.map radialSplit volume):=by
    rw [radialSplit_measurePreserving.map_eq]
    exact iG.aestronglyMeasurable
  have hComp:∫z,(G∘radialSplit) z=∫z,G z ∂(volume:Measure E₂).prod (volume:Measure ℝ):=
    (integral_map radialSplit_measurePreserving.measurable.aemeasurable hm').symm.trans hm
  refine ⟨hInt,?_⟩
  calc (∫z in D,p (radialProj z)^2)=∫z in D,(G∘radialSplit) z:=
        setIntegral_congr_fun measurableSet_ball hEq.symm
    _≤∫ z,(G∘radialSplit) z:=by
      simpa only [setIntegral_univ] using setIntegral_mono_set iC.integrableOn (Eventually.of_forall hnn)
        (Set.subset_univ D).eventuallySubset
    _=_:=hComp.trans hG

theorem nativeInterior_logAxial_lower {Λ J δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ C≥0,∀ (S:Space)(T:GlobalTwist S)(c:E₂),S.Λ=Λ→T.J=J→
      c 0∈Icc δ (S.μ*Real.pi-δ)→c 1∈Icc δ (Real.pi-δ)→
      -C≤physicalCoord S T 1 c:=by
  obtain ⟨R,hR,M,hM,hrδ,H⟩:=nativeInterior_p_disk_bounds hΛ hJ hδ hδ'
  let r:=R/2
  have hr:0<r:=by dsimp [r];positivity
  have he:2*r=R:=by dsimp [r];ring
  obtain ⟨κ,hκ,Hκ⟩:=nativeInterior_density_harnack hΛ hJ hδ hδ' hr
    (by dsimp [r];linarith)
  let N:=2*R*diskAbsoluteL2Constant (0:E₂) R M
  have hN:0≤N:=mul_nonneg (by positivity) (diskAbsoluteL2Constant_nonneg _ _ _)
  obtain ⟨C,hC,HC⟩:=weighted_superharmonic_local_lower_bound hr hκ hN
  refine ⟨C,hC,?_⟩
  intro S T c hS hT hc0 hc1
  obtain ⟨hU,hp,hi,hig,hm,hg⟩:=H S T c hS hT hc0 hc1
  obtain ⟨_,hcomp⟩:=Hκ S T c hS hT hc0 hc1
  obtain ⟨hI,hL2⟩:=disk_absolute_L2_bound c hR hM hp hi hm hg
  rw [diskAbsoluteL2Constant_eq_zero_center c hR.le] at hL2
  obtain ⟨h3I,h3L2⟩:=flatPull_square_integral_bound (physicalCoord S T 1) c hR hI
  let a:=interiorFlatDensity3 S T c
  let p:=interiorFlatP3 S T
  let c₃:=interiorFlatCenter3 c
  have hd:ball c₃ (2*r)⊆interiorFlatDomain3 S:=by
    apply interiorFlat_ball_subset
    exact (ball_subset_ball (by rw [he];linarith)).trans hU
  have hcp:c∈interiorDomain2 S:=hU (mem_ball_self (by positivity))
  have hpI:IntegrableOn (fun z=>p z^2) (ball c₃ (2*r)):=by
    rw [he]
    exact h3I
  have hpB:(∫z in ball c₃ (2*r),p z^2)≤N:=by
    rw [he]
    exact h3L2.trans (mul_le_mul_of_nonneg_left hL2 (by positivity))
  have hrho(z:E₃)(hz:z∈ball c₃ (2*r)):
      1/κ≤a z ∧ a z≤κ ∧ conductivityDiv a p z≤0:=by
    have hr:=interiorFlatDensity3_ratio S T c hcomp z (ball_subset_closedBall hz)
    exact ⟨hr.1,hr.2,interiorFlatP3_superharmonic S T hcp (hd hz)⟩
  have hc3:c₃∈closedBall c₃ r:=mem_closedBall_self hr.le
  have HH:=HC c₃ a p ((interiorFlatDensity3_smoothOn S T c).mono hd)
    ((interiorFlatP3_smoothOn S T).mono hd) hpI hpB hrho c₃ hc3
  change -C≤physicalCoord S T 1 (radialProj (interiorFlatCenter3 c)) at HH
  rw [radialProj_interiorFlatCenter3] at HH
  exact HH

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
