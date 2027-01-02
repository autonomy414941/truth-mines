/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSecondBlowupFourthForce
import Mathlib.Tactic

/-! # A positive mass in the original chart at the selected scale

The actual affine and target normalizations, the genuine scaled
equations, and the ordinary fourth force moment give the lower bound
on a disk of radius proportional to the selected inverse energy.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem affine_mem_closedBall {c z:Plane}{r R:ℝ}(hr:0<r)
    (hz:z∈closedBall (0:Plane) R):blowupAffine c r z∈closedBall c (r*R):=by
  rw [mem_closedBall,blowupAffine,dist_eq_norm,add_sub_cancel_right,norm_smul,
    Real.norm_eq_abs,abs_of_pos hr]
  exact mul_le_mul_of_nonneg_left (by simpa [mem_closedBall,dist_eq_norm] using hz) hr.le

/-- The original-chart energy mass at the true dilation scale. The
bounded dimensionless drift and the unscaled ordinary force fourth
moment are explicit; the exact normalization is not an assumption
about any limiting profile. -/
theorem secondBlowup_original_positive_mass {N:ℝ}(hN:0≤N):
    ∃a:ℝ,0<a∧a≤1∧∃e:ℝ,0<e∧
      ∀(p Y:Plane→ℝ)(d:Plane→Fin 2→ℝ)(V:Plane→ℝ)
        (U:Set Plane)(c:Plane)(r:ℝ),
      IsOpen U→ContDiffOn ℝ ∞ p U→ContDiffOn ℝ ∞ Y U→ContinuousOn V U→
      0 < r → r ≤ 1 → closedBall c (8*r) ⊆ U →
      r^2*hyperbolicEnergy p Y c=1→
      (∀z∈closedBall c (4*r),r^2*hyperbolicEnergy p Y z≤4)→
      (∀z∈ball c (3*r),(∀i,|r*d z i|≤1)∧
        Δ p z=halfPlanePSource p Y d V z ∧ Δ Y z=halfPlaneYSource p Y d z)→
      IntegrableOn (fun z=>|V z|^(4:ℕ)) (ball c (3*r))→
      (∫z in ball c (3*r),|V z|^(4:ℕ))≤N→
      IntegrableOn (hyperbolicEnergy p Y) (ball c (r*a)) ∧
      e≤∫z in ball c (r*a),hyperbolicEnergy p Y z:=by
  let K:=N^(1/4:ℝ)
  have hK:0≤K:=Real.rpow_nonneg hN _
  obtain ⟨a,ha,ha1,e,he,H⟩:=normalized_halfPlane_positive_mass_of_fourth_force hK
  refine ⟨a,ha,ha1,e,he,?_⟩
  intro p Y d V U c r hU hp hY hV hr hr1 hsub h0 hE hEq hVI hVN
  let p':=halfPlaneP p c r
  let Y':=halfPlaneY p Y c r
  let d':=halfPlaneDrift d c r
  let V':=halfPlaneForce V c r
  have hr8:r*8=8*r:=by ring
  have hr4:r*4=4*r:=by ring
  have hr3:r*3=3*r:=by ring
  have h8:∀z∈ball (0:Plane) 8,blowupAffine c r z∈U:=by
    intro z hz
    apply hsub
    rw [←hr8]
    exact ball_subset_closedBall (blowupAffine_mem_ball hr hz)
  have h4:∀z∈closedBall (0:Plane) 4,blowupAffine c r z∈closedBall c (4*r):=by
    intro z hz
    rw [←hr4];exact affine_mem_closedBall hr hz
  have h3:∀z∈ball (0:Plane) 3,blowupAffine c r z∈ball c (3*r):=by
    intro z hz
    rw [←hr3];exact blowupAffine_mem_ball hr hz
  have h4U:closedBall c (4*r)⊆U:=
    (closedBall_subset_closedBall (by linarith)).trans hsub
  have hp':ContDiffOn ℝ ∞ p' (ball 0 8):=
    (halfPlaneP_smoothOn hU hp c r).mono h8
  have hY':ContDiffOn ℝ ∞ Y' (ball 0 8):=
    (halfPlaneY_smoothOn hU hY c r).mono h8
  have hE':∀z∈closedBall (0:Plane) 4,hyperbolicEnergy p' Y' z≤4:=by
    intro z hz
    have hu:=h4U (h4 z hz)
    rw [hyperbolicEnergy_halfPlane
      ((hp.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp))
      ((hY.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp))]
    exact hE _ (h4 z hz)
  have hE0:hyperbolicEnergy p' Y' 0=1:=by
    have hu:=h8 0 (mem_ball_self (by norm_num))
    rw [hyperbolicEnergy_halfPlane
      ((hp.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp))
      ((hY.contDiffAt (hU.mem_nhds hu)).differentiableAt (by simp)),blowupAffine_zero]
    exact h0
  have hEq':∀z∈ball (0:Plane) 3,(∀i,|d' z i|≤1)∧
      Δ p' z=halfPlanePSource p' Y' d' V' z∧Δ Y' z=halfPlaneYSource p' Y' d' z:=by
    intro z hz
    have hh:=hEq _ (h3 z hz)
    exact ⟨hh.1,halfPlaneRescale_equations hU hp hY d V
      (h8 z (ball_subset_ball (by norm_num) hz)) hh.2.1 hh.2.2⟩
  have hVI':IntegrableOn (fun z=>|V' z|^(4:ℕ)) (ball 0 3)∧
      (∫z in ball 0 3,|V' z|^(4:ℕ))=r^6*(∫z in ball c (3*r),|V z|^(4:ℕ)):=by
    simpa only [hr3] using halfPlaneForce_fourth_moment V c hr
      (R:=3) (by simpa only [hr3] using hVI)
  have hVbound:(∫z in ball (0:Plane) 3,|V' z|^(4:ℕ))≤N:=by
    rw [hVI'.2]
    have hpow:r^6≤1:=by exact pow_le_one₀ hr.le hr1
    calc
      _≤r^6*N:=mul_le_mul_of_nonneg_left hVN (by positivity)
      _≤N:=by simpa using mul_le_mul_of_nonneg_right hpow hN
  have haff:Continuous (blowupAffine c r):=by
    unfold blowupAffine
    exact ((continuous_const : Continuous (fun _:Plane=>r)).smul continuous_id).add continuous_const
  have hVcont:ContinuousOn V' (ball 0 3):=by
    change ContinuousOn (fun z:Plane=>r^2*V (blowupAffine c r z)) (ball 0 3)
    exact (continuousOn_const : ContinuousOn (fun _:Plane=>r^2) (ball 0 3)).mul
      (hV.comp haff.continuousOn (fun z hz=>h8 z (ball_subset_ball (by norm_num) hz)))
  have hm:=hVcont.aestronglyMeasurable (μ:=volume) measurableSet_ball
  have hmV:MemLp V' 4 (volume.restrict (ball 0 3)):=by
    apply (integrable_norm_rpow_iff hm (by norm_num) (by norm_num)).mp
    simpa only [Real.norm_eq_abs,ENNReal.toReal_ofNat,show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast,IntegrableOn] using hVI'.1
  have hVN':lpNorm V' 4 (volume.restrict (ball 0 3))≤K:=by
    rw [←diskFourthNorm_eq_lpNorm hm]
    unfold diskFourthNorm K
    simp only [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
    exact Real.rpow_le_rpow (setIntegral_nonneg measurableSet_ball (fun _ _=>pow_nonneg (abs_nonneg _) _))
      hVbound (by norm_num)
  obtain ⟨_,hL⟩:=H p' Y' d' V' hp' hY' (halfPlaneP_center _ _ _) (halfPlaneY_center _ _ _ _)
    hE0 hE' hEq' hmV hVN'
  have hsuba:closedBall c (r*a)⊆U:=
    (closedBall_subset_closedBall (by nlinarith [mul_le_mul_of_nonneg_left ha1 hr.le])).trans hsub
  have hI:IntegrableOn (hyperbolicEnergy p Y) (ball c (r*a)):=
    (((hyperbolicEnergy_continuousOn hU hp hY).mono hsuba).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hchange:=hyperbolicEnergy_halfPlane_integral hU hp hY c hr
    (ball_subset_closedBall.trans hsuba)
  rw [←hchange]
  exact ⟨hI,hL⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
