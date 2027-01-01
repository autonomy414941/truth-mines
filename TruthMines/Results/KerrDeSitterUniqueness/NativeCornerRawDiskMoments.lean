/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerLocalDiskBounds
public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedPatchBounds
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientThreeHalves
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskWhitneyScaling
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientThreeHalves
import Mathlib.Tactic

/-! # Raw local disk moments under an explicit normalization ceiling

Given a true reflected patch and an upper bound for its individual
polar normalization, its unscaled mass bounds follow immediately.
The existing signed Poisson estimate and the true square defect give
uniform ordinary gradient three-halves moments of both raw fields.
The normalization ceiling remains an explicit premise. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory Function
open scoped ContDiff Topology Laplacian ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The genuine three-halves defect moment by Hölder, with the
three-quarter square-mass and one-quarter area factors. -/
private theorem defect_threeHalves_of_square {R : ℝ} (hR : 0<R) (c : E₂)
    (f : E₂→ℝ) (hn : ∀z,0≤f z)
    (hi : IntegrableOn f (ball c R) volume) (hi2 : IntegrableOn (fun z=>f z^2) (ball c R) volume) :
    IntegrableOn (fun z=>f z^(3/2:ℝ)) (ball c R) volume ∧
      (∫z in ball c R,f z^(3/2:ℝ))≤
        (∫z in ball c R,f z^2)^(3/4:ℝ)*(Real.pi*R^2)^(1/4:ℝ) := by
  let μ : Measure E₂ := volume.restrict (ball c R)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h2 : MemLp f 2 μ := (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 hi2
  have h43 : MemLp (fun z=>f z^(3/2:ℝ)) (ENNReal.ofReal (4/3:ℝ)) μ := by
    have H := h2.norm_rpow_div (ENNReal.ofReal (3/2:ℝ))
    have hex : (2:ℝ≥0∞)/ENNReal.ofReal (3/2:ℝ)=ENNReal.ofReal (4/3:ℝ) := by
      calc
        _=ENNReal.ofReal 2/ENNReal.ofReal (3/2:ℝ) := by rw [ENNReal.ofReal_ofNat]
        _=ENNReal.ofReal (2/(3/2):ℝ) := (ENNReal.ofReal_div_of_pos (by norm_num)).symm
        _=_ := by norm_num
    rw [hex,ENNReal.toReal_ofReal (by norm_num:0≤(3/2:ℝ))] at H
    simpa only [Real.norm_of_nonneg (hn _)] using H
  have hconst : MemLp (fun _ : E₂=>(1:ℝ)) (ENNReal.ofReal 4) μ := memLp_const _
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ)
    (show (4/3:ℝ).HolderConjugate (4:ℝ) from Real.holderConjugate_iff.mpr (by norm_num))
    (Eventually.of_forall fun x=>Real.rpow_nonneg (hn x) _) (Eventually.of_forall fun _=>zero_le_one)
    h43 hconst
  have hpow (x : E₂) : (f x^(3/2:ℝ))^(4/3:ℝ)=f x^2 := by
    rw [←Real.rpow_mul (hn x)]
    norm_num
  simp only [mul_one,Real.one_rpow,integral_const,smul_eq_mul,μ,
    show (1:ℝ)/(4/3)=3/4 by norm_num,
    show (volume.restrict (ball c R)).real univ=volume.real (ball c R) by simp [measureReal_def]] at H
  simp_rw [hpow] at H
  rw [plane_ball_real_volume c hR.le] at H
  exact ⟨h43.integrable (by norm_num),H⟩

/-- One fixed constant works for every translated raw disk with the
same normalization ceiling, normalized mass bound, defect constant
and radius. The reference field's moment is controlled by the actual
potential gradient and its squared difference. -/
theorem reflectedCorner_raw_local_disk_bounds {Mmax K C R : ℝ}
    (hMmax : 0≤Mmax) (hK : 0≤K) (hC : 0≤C) (hR : 0<R) :
    ∃ N≥0,∀ {M t : ℝ} (_hMM : M≤Mmax) (c : E₂) (f sigma : OrbitPlane→ℝ) (U : Set OrbitPlane)
      (_hp : ReflectedCornerPatchBounds M K C U f sigma)
      (_hsub : closedBall c (4*R)⊆cornerShiftEquiv t ⁻¹' U),
      let q := cornerNormalizedPull 1 t f
      let s := cornerNormalizedPull 1 t sigma
      let V := ball c (3*R)
      let D := ball c R
      ContDiffOn ℝ ∞ q (ball c (4*R)) ∧ ContDiff ℝ ∞ s ∧
      (IntegrableOn (fun z=>|Δ q z|) V volume ∧ (∫z in V,|Δ q z|)≤K*Mmax) ∧
      (IntegrableOn (fun z=>‖planarGradient s z‖) V volume ∧ (∫z in V,‖planarGradient s z‖)≤K*Mmax) ∧
      (IntegrableOn (fun z=>‖planarGradient q z-planarGradient s z‖^2) V volume ∧
        (∫z in V,‖planarGradient q z-planarGradient s z‖^2)≤C*(K*Mmax)) ∧
      (IntegrableOn (fun z=>‖planarGradient q z‖) V volume ∧
        (∫z in V,‖planarGradient q z‖)≤K*Mmax+Real.sqrt (C*(K*Mmax))*Real.sqrt (volume.real V)) ∧
      (IntegrableOn (fun z=>‖planarGradient q z‖^(3/2:ℝ)) D volume ∧
        (∫z in D,‖planarGradient q z‖^(3/2:ℝ))≤N) ∧
      (IntegrableOn (fun z=>‖planarGradient s z‖^(3/2:ℝ)) D volume ∧
        (∫z in D,‖planarGradient s z‖^(3/2:ℝ))≤N) := by
  let P := K*Mmax
  let B := P+Real.sqrt (C*P)*Real.sqrt (Real.pi*(3*R)^2)
  let E := (C*P)^(3/4:ℝ)*(Real.pi*R^2)^(1/4:ℝ)
  have hP : 0≤P := mul_nonneg hK hMmax
  have hB : 0≤B := add_nonneg hP (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hE : 0≤E := by dsimp [E];positivity
  obtain ⟨Nq,hNq,hMoment⟩ := gradient_threeHalves_bound hR hP hB
  let N := max Nq ((2:ℝ)^(3/2:ℝ)*(Nq+E))
  refine ⟨N,hNq.trans (le_max_left _ _),?_⟩
  intro M t hMM c f sigma U hp hsub
  let q := cornerNormalizedPull 1 t f
  let s := cornerNormalizedPull 1 t sigma
  let V := ball c (3*R)
  let D := ball c R
  let e := fun z=>‖planarGradient q z-planarGradient s z‖
  have hM : 0<M := (by norm_num : (0:ℝ)<1).trans_le hp.normalization
  have hmass : (∫z in U,-conformalLaplacian 1 f z)/1≤P := by
    rw [div_one]
    exact ((div_le_iff₀ hM).mp hp.sourceMass).trans (mul_le_mul_of_nonneg_left hMM hK)
  have hgrad : (∫z in U,Real.sqrt (conformalDot 1 sigma sigma z))/1≤P := by
    rw [div_one]
    exact ((div_le_iff₀ hM).mp hp.sigmaGradientMass).trans (mul_le_mul_of_nonneg_left hMM hK)
  obtain ⟨hq,hs,⟨iLap,bLap⟩,⟨iSig,bSig⟩,⟨iE2,bE2⟩,⟨iE,_⟩,⟨iGrad,bGrad⟩⟩ :=
    cornerNormalizedPull_local_disk_bounds (M:=1) (t:=t) (K:=P) (C:=C)
      le_rfl hP hC hR c f sigma U hp.meas hp.smooth hp.sigmaSmooth hp.sourceNonneg
      hp.sourceIntegrable hp.sigmaGradientIntegrable hmass hgrad hp.defect hsub
  have hE2 : (∫z in V,e z^2)≤C*P := by simpa only [div_one] using bE2
  have hGrad : (∫z in V,‖planarGradient q z‖)≤P+Real.sqrt (C*P)*Real.sqrt (volume.real V) := by
    simpa only [div_one] using bGrad
  have hBq : (∫z in V,‖fderiv ℝ q z‖)≤B := by
    simp only [←planarGradient_norm_fderiv, B, ←plane_ball_real_volume c (show 0≤3*R by positivity)]
    exact hGrad
  obtain ⟨iQm,bQm⟩ := hMoment c q hq bLap hBq
  have iQ : IntegrableOn (fun z=>‖planarGradient q z‖^(3/2:ℝ)) D volume := by
    simpa only [planarGradient_norm_fderiv] using iQm
  have bQ : (∫z in D,‖planarGradient q z‖^(3/2:ℝ))≤Nq := by
    simpa only [planarGradient_norm_fderiv] using bQm
  have hDV : D⊆V := ball_subset_ball (by linarith)
  have bEd : (∫z in D,e z^2)≤C*P :=
    (setIntegral_mono_set iE2 (Eventually.of_forall fun _=>sq_nonneg _) hDV.eventuallySubset).trans hE2
  obtain ⟨iEd,bEd'⟩ := defect_threeHalves_of_square hR c e (fun _=>norm_nonneg _)
    (iE.mono_set hDV) (iE2.mono_set hDV)
  have bE : (∫z in D,e z^(3/2:ℝ))≤E :=
    bEd'.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow
      (integral_nonneg fun _=>sq_nonneg _) bEd (by norm_num)) (by positivity))
  have iS : IntegrableOn (fun z=>‖planarGradient s z‖^(3/2:ℝ)) D volume :=
    continuous_integrableOn_ball ((planarGradient_smooth hs).continuous.norm.rpow_const
      (fun _=>Or.inr (by norm_num:0≤(3/2:ℝ)))) _ _
  have pt (z : E₂) : ‖planarGradient s z‖^(3/2:ℝ)≤
      (2:ℝ)^(3/2:ℝ)*(‖planarGradient q z‖^(3/2:ℝ)+e z^(3/2:ℝ)) := by
    have h := norm_sub_le (planarGradient q z) (planarGradient q z-planarGradient s z)
    rw [sub_sub_cancel] at h
    exact (Real.rpow_le_rpow (norm_nonneg _) h (by norm_num)).trans
      (rpow_threeHalves_add_le (norm_nonneg _) (norm_nonneg _))
  have bS : (∫z in D,‖planarGradient s z‖^(3/2:ℝ))≤(2:ℝ)^(3/2:ℝ)*(Nq+E) := by
    have h := setIntegral_mono_on iS ((iQ.add iEd).const_mul ((2:ℝ)^(3/2:ℝ))) measurableSet_ball
      (fun z _=>pt z)
    change (∫z in D,‖planarGradient s z‖^(3/2:ℝ))≤
      ∫z in D,(2:ℝ)^(3/2:ℝ)*(‖planarGradient q z‖^(3/2:ℝ)+e z^(3/2:ℝ)) at h
    rw [integral_const_mul,integral_add iQ iEd] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add bQ bE) (by positivity))
  exact ⟨hq,hs,⟨iLap,bLap⟩,⟨iSig,bSig⟩,⟨iE2,hE2⟩,⟨iGrad,hGrad⟩,
    ⟨iQ,bQ.trans (le_max_left _ _)⟩,⟨iS,bS.trans (le_max_right _ _)⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
