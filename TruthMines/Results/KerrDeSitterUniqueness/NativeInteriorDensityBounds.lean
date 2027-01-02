/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeInteriorSigmaUpperBound
public import TruthMines.Results.KerrDeSitterUniqueness.NativeBlowupEnergyIntegrable
import Mathlib.Tactic

/-! # Actual interior logarithmic axial and density bounds

Only a fixed physical neighborhood of the center is integrated.
The global conformal modulus need not be bounded above. The genuine
positive lapse solves the signed planar equation with bounded
nonnegative potential and its normalized density satisfies Harnack. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

private theorem physicalP_mass_le_density (S:Space)(T:GlobalTwist S){z:E₂}
    (hz:z∈interiorDomain2 S):
    |physicalCoord S T 1 z|+gradSq (physicalCoord S T 1) z≤
      compactnessInteriorDensity S T (physicalTargetPoint S z):=by
  let A:=actualTargetBackground S T
  let w:=physicalTargetPoint S z
  have hG:gradSq (physicalCoord S T 1) z=conformalDot S.μ A.p A.p w:=by
    rw [show gradSq (physicalCoord S T 1) z=
        physicalGradientDot (physicalCoord S T 1) (physicalCoord S T 1) z by
      simp only [gradSq,physicalGradientDot,pow_two],physicalGradientDot_eq S T hz 1 1]
    change targetGradientDot S.μ A.p A.p w=_
    unfold targetGradientDot conformalDot
    simp only [Fin.sum_univ_two,d0,d1,show dxConformal=orbD 0 from rfl,show dyConformal=orbD 1 from rfl]
    ring
  change |A.p w|+gradSq (physicalCoord S T 1) z≤_
  rw [hG]
  unfold compactnessInteriorDensity
  have hV:0≤targetPotential A w:=mul_nonneg S.Λ_pos.le (Real.exp_pos _).le
  have hB:0≤∑ i:Fin 2,(targetB S.μ A i w)^2:=Finset.sum_nonneg fun _ _=>sq_nonneg _
  linarith [abs_nonneg (A.q w)]

/-- Uniform mass of the actual full interior density on a local
physical disk, independently of the total modulus. -/
theorem nativeInterior_density_disk_bounds {Λ J δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ R>0,∃ M≥0, R≤δ/8 ∧
      ∀ (S:Space)(T:GlobalTwist S)(c:E₂),S.Λ=Λ→T.J=J→
        c 0∈Icc δ (S.μ*Real.pi-δ)→c 1∈Icc δ (Real.pi-δ)→
        ball c (4*R)⊆interiorDomain2 S ∧
        IntegrableOn (fun z=>compactnessInteriorDensity S T (physicalTargetPoint S z)) (ball c (3*R)) ∧
        (∫ z in ball c (3*R),compactnessInteriorDensity S T (physicalTargetPoint S z))≤M:=by
  let R:=δ/8
  have hR:0<R:=by dsimp [R];positivity
  obtain ⟨C,hC,H⟩:=compactness_interior_unit_window hΛ hJ
    (by linarith:0<δ/2) (by linarith:δ/2≤Real.pi-δ/2) (by linarith:Real.pi-δ/2<Real.pi)
  let M:=C*(1+8*R)
  refine ⟨R,hR,M,by dsimp [M];positivity,le_rfl,?_⟩
  intro S T c hS hT hc0 hc1
  obtain ⟨a,b,ha,hab,hb,hwidth,hint,hBand⟩:=nativeInterior_physical_window S hδ
    (show 0<2*R by positivity) (show 2*(2*R)≤δ/2 by dsimp [R];linarith) hc0 hc1
  have hU:ball c (4*R)⊆interiorDomain2 S:=by simpa only [show 2*(2*R)=4*R by ring] using hint
  let B:=ball c (3*R)
  let D:=Icc a b ×ˢ Icc (δ/2) (Real.pi-δ/2)
  let E:=fun z:E₂=>compactnessInteriorDensity S T (physicalTargetPoint S z)
  have hsub:B⊆physicalTargetPoint S ⁻¹' D:=by
    apply Set.Subset.trans _ hBand
    apply ball_subset_ball
    linarith
  have hE:IntegrableOn E (physicalTargetPoint S ⁻¹' D):=
    physicalTargetPoint_integrableOn S ((compactnessInterior_strip_integrable S T
      (by linarith:0<δ/2) (by linarith:Real.pi-δ/2<Real.pi)).mono_set
        (fun z hz=>⟨⟨ha.trans hz.1.1,hz.1.2.trans hb⟩,hz.2⟩))
  have hEbound:(∫ z in physicalTargetPoint S ⁻¹' D,E z)≤M:=by
    rw [physicalTargetPoint_integral S (compactnessInteriorDensity S T) D]
    exact (H S T hS hT a b ha hab hb).trans
      (mul_le_mul_of_nonneg_left (by linarith : 1+S.μ*(b-a)≤1+8*R) hC.le)
  have hEB:(∫ z in B,E z)≤M:=
    (setIntegral_mono_set hE (Eventually.of_forall fun z=>compactnessInteriorDensity_nonneg S T _)
      hsub.eventuallySubset).trans hEbound
  exact ⟨hU,hE.mono_set hsub,hEB⟩

/-- The true physical p has uniformly bounded absolute mass and
Dirichlet energy on an interior disk of fixed radius. -/
theorem nativeInterior_p_disk_bounds {Λ J δ:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2):
    ∃ R>0,∃ M≥0, R≤δ/8 ∧
      ∀ (S:Space)(T:GlobalTwist S)(c:E₂),S.Λ=Λ→T.J=J→
        c 0∈Icc δ (S.μ*Real.pi-δ)→c 1∈Icc δ (Real.pi-δ)→
        ball c (4*R)⊆interiorDomain2 S ∧
        let p:=physicalCoord S T 1
        ContDiffOn ℝ ∞ p (ball c (4*R)) ∧
        IntegrableOn (fun z=>|p z|) (ball c (3*R)) ∧
        IntegrableOn (gradSq p) (ball c (3*R)) ∧
        (∫ z in ball c (3*R),|p z|)≤M ∧
        (∫ z in ball c (3*R),gradSq p z)≤M:=by
  obtain ⟨R,hR,M,hM,hrδ,H⟩:=nativeInterior_density_disk_bounds hΛ hJ hδ hδ'
  refine ⟨R,hR,M,hM,hrδ,?_⟩
  intro S T c hS hT hc0 hc1
  obtain ⟨hU,hE,hEB⟩:=H S T c hS hT hc0 hc1
  let p:=physicalCoord S T 1
  let U:=ball c (4*R)
  let B:=ball c (3*R)
  have hps:ContDiffOn ℝ ∞ p U:=(physicalCoord_smoothOn S T 1).mono hU
  have hg:ContinuousOn (gradSq p) U:=by
    unfold gradSq
    apply continuousOn_finsetSum
    intro i _
    exact (((hps.fderiv_of_isOpen isOpen_ball (m:=∞) (by simp)).clm_apply contDiffOn_const).continuousOn).pow 2
  have hclosed:closedBall c (3*R)⊆U:=closedBall_subset_ball (by linarith)
  have hIp:IntegrableOn (fun z=>|p z|) B:=
    ((hps.continuousOn.abs.mono hclosed).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hIg:IntegrableOn (gradSq p) B:=
    ((hg.mono hclosed).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hbg:B⊆U:=ball_subset_ball (by linarith)
  have hP:(∫ z in B,|p z|)≤M:=(setIntegral_mono_on hIp hE
      measurableSet_ball (fun z hz=>by
        have he:=physicalP_mass_le_density S T (hU (hbg hz))
        have hn:0≤gradSq p z:=Finset.sum_nonneg fun _ _=>sq_nonneg _
        exact (le_add_of_nonneg_right hn).trans he)).trans hEB
  have hGrad:(∫ z in B,gradSq p z)≤M:=(setIntegral_mono_on hIg hE
      measurableSet_ball (fun z hz=>by
        have he:=physicalP_mass_le_density S T (hU (hbg hz))
        exact (le_add_of_nonneg_left (abs_nonneg (p z))).trans he)).trans hEB
  exact ⟨hU,hps,hIp,hIg,hP,hGrad⟩

/-- A uniform density comparison and true logarithmic first-derivative
bound on a fixed-radius physical interior disk centered a positive
distance from all four edges. -/
theorem nativeInterior_density_harnack_gradient {Λ J δ R:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2)(hR:0<R)(hsmall:4*R≤δ/2):
    ∃ C≥1,∀ (S:Space)(T:GlobalTwist S)(c:E₂),S.Λ=Λ→T.J=J→
      c 0∈Icc δ (S.μ*Real.pi-δ)→c 1∈Icc δ (Real.pi-δ)→
      ball c (4*R)⊆interiorDomain2 S ∧
      let ρ:=physicalCoord S T 0
      ∀ z∈closedBall c (2*R),1/C≤ρ z/ρ c ∧ ρ z/ρ c≤C ∧
        ‖fderiv ℝ (fun x=>Real.log (ρ x)) z‖≤C:=by
  obtain ⟨K,HK⟩:=fixedSpin_interior_sigma_upper_physical hΛ hJ
    (by linarith:0<δ/2) (by linarith:δ/2<Real.pi/2)
  obtain ⟨C,hC,HC⟩:=positive_potential_harnack_gradient
    (show 0<2*R by positivity) (show 0≤2*Λ*Real.exp (2*K) by positivity)
  refine ⟨C,hC,?_⟩
  intro S T c hS hT hc0 hc1
  obtain ⟨a,b,ha,hab,hb,hw,hInt,_⟩:=nativeInterior_physical_window S hδ
    (show 0<2*R by positivity) (show 2*(2*R)≤δ/2 by linarith) hc0 hc1
  have hU:ball c (4*R)⊆interiorDomain2 S:=by simpa only [show 2*(2*R)=4*R by ring] using hInt
  let ρ:=physicalCoord S T 0
  let V:=fun w:E₂=>2*S.Λ*Real.exp (2*physicalTargetScalar S S.a w)
  have hs:ContDiffOn ℝ ∞ ρ (ball c (4*R)):=(physicalCoord_smoothOn S T 0).mono hU
  have hV:ContDiffOn ℝ ∞ V (ball c (4*R)):=
    contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul ((physicalTargetScalar_smoothOn S S.a S.a_smooth.contDiffOn).mono hU)))
  have hJ':actualSpin S=T.J:=T.komar _ ⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have h0:0<ρ c:=physicalCoord_rho_pos S T (hU (mem_ball_self (by positivity)))
  have hpw (z:E₂)(hz:z∈ball c (4*R)):
      0<ρ z ∧ 0≤V z ∧ V z≤2*Λ*Real.exp (2*K) ∧ Δ ρ z=-(V z*ρ z):=by
    have H0:=physicalCoord_equations S T (hU hz)
    have hdist:‖z-c‖<4*R:=mem_ball.mp hz
    have h0':|z 0-c 0|<4*R:=(microscopic_coordinate_abs_le (z-c) 0).trans_lt hdist
    have h1':|z 1-c 1|<4*R:=(microscopic_coordinate_abs_le (z-c) 1).trans_lt hdist
    rw [abs_lt] at h0' h1'
    have hσ:=HK S hS (hJ'.trans hT) z
      ⟨by linarith [hc0.1],by linarith [hc0.2]⟩
      ⟨by linarith [hc1.1],by linarith [hc1.2]⟩
    refine ⟨physicalCoord_rho_pos S T (hU hz),by dsimp [V];exact mul_nonneg (mul_nonneg (by norm_num) S.Λ_pos.le) (Real.exp_pos _).le,?_,?_⟩
    · dsimp [V]
      rw [hS]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)
    · have H:=H0.1
      rw [physicalCoord_sigma] at H
      change Δ ρ z=_
      dsimp [V]
      linarith only [H]
  have Ueq:ball c (2*(2*R))=ball c (4*R):=by congr 1;ring
  refine ⟨hU,?_⟩
  dsimp only
  intro z hz
  have H:=HC c ρ V (Ueq.symm ▸ hs) (Ueq.symm ▸ hV)
    (by rw [Ueq];exact hpw) z hz
  have hCp:0<C:=by linarith
  refine ⟨(le_div_iff₀ h0).2 ?_,(div_le_iff₀ h0).2 H.2.1,H.2.2.2⟩
  convert H.1 using 1
  ring

/-- A uniform density comparison on any fixed-radius physical
interior disk centered a positive distance from all four edges. -/
theorem nativeInterior_density_harnack {Λ J δ R:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδ':δ<Real.pi/2)(hR:0<R)(hsmall:4*R≤δ/2):
    ∃ C≥1,∀ (S:Space)(T:GlobalTwist S)(c:E₂),S.Λ=Λ→T.J=J→
      c 0∈Icc δ (S.μ*Real.pi-δ)→c 1∈Icc δ (Real.pi-δ)→
      ball c (4*R)⊆interiorDomain2 S ∧
      let ρ:=physicalCoord S T 0
      ∀ z∈closedBall c (2*R),1/C≤ρ z/ρ c ∧ ρ z/ρ c≤C:=by
  obtain ⟨C,hC,H⟩:=nativeInterior_density_harnack_gradient hΛ hJ hδ hδ' hR hsmall
  refine ⟨C,hC,?_⟩
  intro S T c hS hT hc0 hc1
  obtain ⟨hU,h⟩:=H S T c hS hT hc0 hc1
  exact ⟨hU,fun z hz=>⟨(h z hz).1,(h z hz).2.1⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
