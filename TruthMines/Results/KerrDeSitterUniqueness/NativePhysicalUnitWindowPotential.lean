/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerUnconditionalPolarIntegrability
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarProductGeometry
import all TruthMines.Results.KerrDeSitterUniqueness.NativeOpenAxisPhysicalExpThree
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerScalarLimit
import Mathlib.Tactic

/-! The actual polar integrability theorem yields length-independent
flat physical potential moments on every clipped unit window, using
the already proved bound on the angular band. No bound on total
modulus or global potential integral is used. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The actual physical potential, including its exact scaling. -/
def physicalUnitPotential (S:Space)(z:E₂):ℝ :=
  2*S.Λ*Real.exp (2*S.a (physicalTargetPoint S z))

/-- The clipped physical unit window across the full angular sector. -/
def physicalFullUnitWindow (S:Space)(x0:ℝ):Set E₂ :=
  cornerPackedRect (max x0 0) (min (x0+1) (S.μ*Real.pi)) 0 Real.pi

private theorem fullWindow_axisRect (a b:ℝ):
    cornerPackedRect a b 0 Real.pi =
      nativeOpenAxisPhysicalPackedRect true Real.pi a b:=by
  ext z
  rfl

/-- Direct physical unit-window L^(3/2) potential ceiling, uniform
over the actual fixed-spin class without an upper modulus premise. -/
theorem fixedSpin_physical_full_unit_potential_moment
    {Λ J A:ℝ}(hΛ:0<Λ)(hJ:J≠0):
    ∃C≥0,∀(S:Space)(T:GlobalTwist S),S.Λ=Λ→T.J=J→
      S.horizonAreaLeft≤A→S.horizonAreaRight≤A→∀x0:ℝ,
      let W:=physicalFullUnitWindow S x0
      IntegrableOn (fun z=>|physicalUnitPotential S z|^(3/2:ℝ)) W volume ∧
      (∫z in W,|physicalUnitPotential S z|^(3/2:ℝ))≤C ∧
      MemLp (physicalUnitPotential S) (ENNReal.ofReal (3/2:ℝ)) (volume.restrict W):=by
  obtain ⟨e,he,heδ,CP,hCP,HP⟩:=
    fixedSpin_full_physical_clipped_unit_expThree_uniform (A:=A) hΛ hJ
      (show 0<Real.pi/4 by positivity) (by linarith [Real.pi_pos])
  obtain ⟨M,hM,HM⟩:=fixedSpin_awayAxis_sigma_bounds (A:=A) hΛ hJ he
    (show e<Real.pi/2 by linarith [Real.pi_pos])
  let K:ℝ:=(2*Λ)^(3/2:ℝ)
  have hK:0≤K:=Real.rpow_nonneg (by positivity) _
  refine ⟨K*(CP+Real.pi*Real.exp (3*M)),by positivity,?_⟩
  intro S T hS hT hAl hAr x0 W
  let a:=max x0 0
  let b:=min (x0+1) (S.μ*Real.pi)
  let F:=fun z:E₂=>Real.exp (3*S.a (physicalTargetPoint S z))
  let B:=cornerPackedRect a b e (Real.pi-e)
  let P:=fun north:Bool=>nativeOpenAxisPhysicalPackedRect north e a b
  have hWK:W=cornerPackedRect a b 0 Real.pi:=rfl
  have hW:MeasurableSet W:=by rw [hWK];exact (cornerPackedRect_compact _ _ _ _).measurableSet
  have hWc:IsCompact W:=by rw [hWK];exact cornerPackedRect_compact _ _ _ _
  have hF:Continuous F:=(Real.continuous_exp.comp
    (continuous_const.mul (S.a_smooth.continuous.comp (physicalTargetPoint_smooth S).continuous)))
  have hB:IsCompact B:=cornerPackedRect_compact _ _ _ _
  have hPc:IsCompact (P false∪P true):=(axisPackedRect_compact _ _ _ _).union
    (axisPackedRect_compact _ _ _ _)
  have hBsub:B⊆W:=by
    intro z hz
    change z 0∈Icc a b ∧ z 1∈Icc e (Real.pi-e) at hz
    change z 0∈Icc a b ∧ z 1∈Icc 0 Real.pi
    exact ⟨hz.1,⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩
  have hcover:W⊆(P false∪P true)∪B:=by
    intro z hz
    change z 0∈Icc a b ∧ z 1∈Icc 0 Real.pi at hz
    by_cases h1:z 1≤e
    · exact Or.inl (Or.inr (show z∈P true from ⟨hz.1,⟨hz.2.1,h1⟩⟩))
    by_cases h2:Real.pi-e≤z 1
    · exact Or.inl (Or.inl (show z∈P false from ⟨hz.1,⟨h2,hz.2.2⟩⟩))
    · exact Or.inr ⟨hz.1,⟨le_of_lt (lt_of_not_ge h1),le_of_lt (lt_of_not_ge h2)⟩⟩
  have hP:= (HP S T hS hT hAl hAr x0).2
  have hFI:IntegrableOn F B volume:=hF.continuousOn.integrableOn_compact hB
  have hEpt(z:E₂)(hz:z∈B):F z≤Real.exp (3*M):=by
    have hx:z 0∈Icc a b:=hz.1
    have hxp:(physicalTargetPoint S z).1∈Icc 0 Real.pi:=by
      change z 0/S.μ∈Icc 0 Real.pi
      refine ⟨div_nonneg (hx.1.trans' (le_max_right _ _)) S.μ_pos.le,
        (div_le_iff₀ S.μ_pos).2 ?_⟩
      simpa [mul_comm] using hx.2.trans (min_le_right _ _)
    have hyp:(physicalTargetPoint S z).2∈Icc e (Real.pi-e):=hz.2
    have H:=HM S T hS hT hAl hAr (physicalTargetPoint S z) ⟨hxp,hyp⟩
    apply Real.exp_le_exp.mpr
    linarith [(le_abs_self _).trans H]
  have hBInt:(∫z in B,F z)≤Real.pi*Real.exp (3*M):=by
    by_cases hab:a≤b
    · have hconst:IntegrableOn (fun _:E₂=>Real.exp (3*M)) W volume:=
        continuous_const.continuousOn.integrableOn_compact hWc
      have H:=(setIntegral_mono_on hFI (hconst.mono_set hBsub) hB.measurableSet hEpt).trans
        (setIntegral_mono_set hconst (Eventually.of_forall fun _=>Real.exp_nonneg _)
          hBsub.eventuallySubset)
      rw [integral_const,smul_eq_mul,show (volume.restrict W).real univ=volume.real W by simp [measureReal_def],
        hWK,fullWindow_axisRect,axisPackedRect_volume true Real.pi_pos.le hab] at H
      have hwn:b-a≤1:=by
        dsimp [b,a]
        linarith [min_le_left (x0+1) (S.μ*Real.pi),le_max_left x0 0]
      exact H.trans (mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_pos]) (Real.exp_nonneg _))
    · have H:B=∅:=by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro z hz
        exact hab (hz.1.1.trans hz.1.2)
      rw [H,setIntegral_empty]
      positivity
  obtain ⟨hI,hUnion⟩:=nonneg_integral_union_bound hPc.measurableSet hB.measurableSet
    hP.1 hFI (fun z=>Real.exp_nonneg _)
  have hFB:IntegrableOn F W volume:=hI.mono_set hcover
  have hMInt:(∫z in W,F z)≤CP+Real.pi*Real.exp (3*M):=
    ((setIntegral_mono_set hI (Eventually.of_forall fun _=>Real.exp_nonneg _) hcover.eventuallySubset).trans
      hUnion).trans (add_le_add hP.2 hBInt)
  have heq:(fun z=>|physicalUnitPotential S z|^(3/2:ℝ))=fun z=>K*F z:=by
    funext z
    dsimp only [physicalUnitPotential,K,F]
    rw [hS,abs_of_nonneg (by positivity),Real.mul_rpow (by positivity) (Real.exp_nonneg _),←Real.exp_mul]
    congr 2
    ring
  have hI':IntegrableOn (fun z=>|physicalUnitPotential S z|^(3/2:ℝ)) W volume:=
    heq ▸ hFB.const_mul K
  refine ⟨hI',?_,?_⟩
  · rw [heq,integral_const_mul]
    exact mul_le_mul_of_nonneg_left hMInt hK
  · have hPcont:Continuous (physicalUnitPotential S):=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul
        (S.a_smooth.continuous.comp (physicalTargetPoint_smooth S).continuous)))
    apply (integrable_norm_rpow_iff hPcont.aestronglyMeasurable (by norm_num)
      ENNReal.ofReal_ne_top).mp
    simpa [IntegrableOn,Real.norm_eq_abs,ENNReal.toReal_ofReal (by norm_num:0≤(3/2:ℝ))] using hI'

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
