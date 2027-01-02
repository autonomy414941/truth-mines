/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerReflectedDefects
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-! # Actual normalized pulled-back disk mass and gradient estimates

These are the local analytic estimates for a selected corner window.
They use actual measure-preserving translation, the genuine planar
gradient and Laplacian, and explicit input bounds on the original
set. The square defect gains a factor of the positive normalization;
Cauchy--Schwarz gives the corresponding (L^1) gradient error.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter MeasureTheory Function
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem integral_pull_div_le {M t K : ℝ} (hM : 0<M)
    (F : OrbitPlane → ℝ) {U : Set OrbitPlane} {V : Set E₂}
    (hU : MeasurableSet U) (hVU : V⊆cornerShiftEquiv t ⁻¹' U)
    (hI : IntegrableOn F U volume) (hn : ∀p∈U,0≤F p)
    (hK : (∫p in U,F p)/M≤K) :
    IntegrableOn (fun z=>F (cornerShiftEquiv t z)/M) V volume ∧
      (∫z in V,F (cornerShiftEquiv t z)/M)≤K := by
  have I : IntegrableOn (F∘cornerShiftEquiv t) (cornerShiftEquiv t ⁻¹' U) volume :=
    (cornerShift_integrableOn t F U).2 hI
  have J : IntegrableOn (fun z=>F (cornerShiftEquiv t z)/M)
      (cornerShiftEquiv t ⁻¹' U) volume := I.div_const M
  have E : (∫z in cornerShiftEquiv t ⁻¹' U,F (cornerShiftEquiv t z)/M)=
      (∫p in U,F p)/M := by
    rw [integral_div,cornerShift_integral]
  have nn : 0≤ᵐ[volume.restrict (cornerShiftEquiv t ⁻¹' U)]
      (fun z=>F (cornerShiftEquiv t z)/M) := by
    filter_upwards [ae_restrict_mem (hU.preimage (cornerShiftEquiv t).measurable)] with z hz
    exact div_nonneg (hn _ hz) hM.le
  exact ⟨J.mono_set hVU,(setIntegral_mono_set J nn hVU.eventuallySubset).trans
    (E.trans_le hK)⟩

private theorem planarGradient_continuousAt' {q : LocalDisk.Plane→ℝ}
    {z : LocalDisk.Plane} (hq : ContDiffAt ℝ ∞ q z) :
    ContinuousAt (LocalDisk.planarGradient q) z := by
  have hF : ContinuousAt (fderiv ℝ q) z := (hq.fderiv_right (m:=∞) (by simp)).continuousAt
  have hP : ContinuousAt (fun (x : LocalDisk.Plane) (i : Fin 2) => fderiv ℝ q x (stdBasis i)) z := by
    apply continuousAt_pi.mpr
    intro i
    exact hF.clm_apply continuousAt_const
  change ContinuousAt (fun x =>
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2=>ℝ)).symm
      (fun i=>fderiv ℝ q x (stdBasis i))) z
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2=>ℝ)).symm.continuous.continuousAt.comp hP

private theorem disk_abs_integral_le_sq_root {f : LocalDisk.Plane → ℝ} (c : LocalDisk.Plane)
    (r : ℝ) (hi : IntegrableOn f (ball c r) volume)
    (hi2 : IntegrableOn (fun z=>f z^2) (ball c r) volume) :
    (∫z in ball c r,|f z|)≤
      Real.sqrt (∫z in ball c r,f z^2)*Real.sqrt (volume.real (ball c r)) := by
  let μ : Measure LocalDisk.Plane := volume.restrict (ball c r)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hf2 : MemLp f (2:ℝ≥0∞) μ :=
    (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).2 hi2
  have h1 : MemLp (fun _ : LocalDisk.Plane => (1:ℝ)) (2:ℝ≥0∞) μ := memLp_const _
  have H := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
    (by simpa only [ENNReal.ofReal_ofNat] using hf2)
    (by simpa only [ENNReal.ofReal_ofNat] using h1)
  simp only [Real.norm_eq_abs,abs_one,mul_one,Real.rpow_two,←Real.sqrt_eq_rpow,
    one_pow,sq_abs,integral_const,smul_eq_mul,μ,measureReal_def,
    Measure.restrict_apply_univ] at H
  simpa only [mul_one,measureReal_def] using H

/-- On the actual smaller translated disk, the normalized source and
reference gradient keep their prescribed (L^1) bounds, while the
gradient-difference square gains a factor of the normalization. The
ordinary gradient error follows by Cauchy--Schwarz and the gradient
bound by the triangle inequality. All original-set and local smoothness
hypotheses are explicit. -/
theorem cornerNormalizedPull_local_disk_bounds {M t K C R : ℝ}
    (hM : 1≤M) (_hK : 0≤K) (hC : 0≤C) (hR : 0<R)
    (c : LocalDisk.Plane) (f σ : OrbitPlane→ℝ) (U : Set OrbitPlane)
    (hU : MeasurableSet U)
    (hf : ∀p∈U,ContDiffAt ℝ ∞ f p) (hσ : ContDiff ℝ ∞ σ)
    (hH : ∀p∈U,0≤-conformalLaplacian 1 f p)
    (hI : IntegrableOn (fun p=>-conformalLaplacian 1 f p) U volume)
    (hS : IntegrableOn (fun p=>Real.sqrt (conformalDot 1 σ σ p)) U volume)
    (hMass : (∫p in U,-conformalLaplacian 1 f p)/M≤K)
    (hGrad : (∫p in U,Real.sqrt (conformalDot 1 σ σ p))/M≤K)
    (hDef : ∀p∈U,conformalDot 1 (fun w=>f w-σ w) (fun w=>f w-σ w) p≤
      C*(-conformalLaplacian 1 f p))
    (hBall : closedBall c (4*R)⊆cornerShiftEquiv t ⁻¹' U) :
    let q := cornerNormalizedPull M t f
    let s := cornerNormalizedPull M t σ
    let V := ball c (3*R)
    let D := fun z=>‖LocalDisk.planarGradient q z-LocalDisk.planarGradient s z‖
    ContDiffOn ℝ ∞ q (ball c (4*R)) ∧ ContDiff ℝ ∞ s ∧
    (IntegrableOn (fun z=>|Laplacian.laplacian q z|) V volume ∧
      (∫z in V,|Laplacian.laplacian q z|)≤K) ∧
    (IntegrableOn (fun z=>‖LocalDisk.planarGradient s z‖) V volume ∧
      (∫z in V,‖LocalDisk.planarGradient s z‖)≤K) ∧
    (IntegrableOn (fun z=>D z^2) V volume ∧ (∫z in V,D z^2)≤C*K/M) ∧
    (IntegrableOn D V volume ∧
      (∫z in V,D z)≤Real.sqrt (C*K/M)*Real.sqrt (volume.real V)) ∧
    (IntegrableOn (fun z=>‖LocalDisk.planarGradient q z‖) V volume ∧
      (∫z in V,‖LocalDisk.planarGradient q z‖)≤
        K+Real.sqrt (C*K/M)*Real.sqrt (volume.real V)) := by
  let q := cornerNormalizedPull M t f
  let s := cornerNormalizedPull M t σ
  let V := ball c (3*R)
  let D := fun z=>‖LocalDisk.planarGradient q z-LocalDisk.planarGradient s z‖
  let A := fun z=>-conformalLaplacian 1 f (cornerShiftEquiv t z)/M
  let F := fun z=>Real.sqrt (conformalDot 1 σ σ (cornerShiftEquiv t z))/M
  have Mpos : 0<M := (by norm_num : (0:ℝ)<1).trans_le hM
  have hVU : V⊆cornerShiftEquiv t ⁻¹' U :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (show 3*R≤4*R by linarith))).trans hBall
  have hclosed : closedBall c (3*R)⊆cornerShiftEquiv t ⁻¹' U :=
    (closedBall_subset_closedBall (show 3*R≤4*R by linarith)).trans hBall
  have hqAt (z : E₂) (hz : z∈closedBall c (4*R)) : ContDiffAt ℝ ∞ q z :=
    cornerNormalizedPull_smoothAt M t (hf _ (hBall hz))
  have hsAt (z : E₂) : ContDiffAt ℝ ∞ s z :=
    cornerNormalizedPull_smoothAt M t hσ.contDiffAt
  have hq : ContDiffOn ℝ ∞ q (ball c (4*R)) :=
    fun z hz => (hqAt z (ball_subset_closedBall hz)).contDiffWithinAt
  have hs : ContDiff ℝ ∞ s := contDiff_iff_contDiffAt.mpr hsAt
  obtain ⟨iA,bA⟩ := integral_pull_div_le Mpos (fun p=>-conformalLaplacian 1 f p)
    hU hVU hI hH hMass
  obtain ⟨iF,bF⟩ := integral_pull_div_le Mpos (fun p=>Real.sqrt (conformalDot 1 σ σ p))
    hU hVU hS (fun _ _=>Real.sqrt_nonneg _) hGrad
  have EA (z : E₂) (hz : z∈V) : A z=|Laplacian.laplacian q z| := by
    have hn := hH _ (hVU hz)
    rw [cornerNormalizedPull_laplacian M t (hf _ (hVU hz)),abs_div,
      abs_of_nonneg Mpos.le,abs_of_nonpos (neg_nonneg.mp hn)]
  have EF (z : E₂) (_hz : z∈V) : F z=‖LocalDisk.planarGradient s z‖ :=
    (cornerNormalizedPull_planarGradient_norm Mpos t (hσ.differentiable (by simp)
      (cornerShiftEquiv t z))).symm
  have iLap : IntegrableOn (fun z=>|Laplacian.laplacian q z|) V volume :=
    iA.congr_fun EA measurableSet_ball
  have bLap : (∫z in V,|Laplacian.laplacian q z|)≤K :=
    (setIntegral_congr_fun measurableSet_ball EA).symm.trans_le bA
  have iSig : IntegrableOn (fun z=>‖LocalDisk.planarGradient s z‖) V volume :=
    iF.congr_fun EF measurableSet_ball
  have bSig : (∫z in V,‖LocalDisk.planarGradient s z‖)≤K :=
    (setIntegral_congr_fun measurableSet_ball EF).symm.trans_le bF
  have qCont : ContinuousOn (LocalDisk.planarGradient q) (closedBall c (3*R)) := by
    intro z hz
    exact (planarGradient_continuousAt' (cornerNormalizedPull_smoothAt M t
      (hf _ (hclosed hz)))).continuousWithinAt
  have sCont : Continuous (LocalDisk.planarGradient s) := (LocalDisk.planarGradient_smooth hs).continuous
  have dCont : ContinuousOn D (closedBall c (3*R)) := (qCont.sub sCont.continuousOn).norm
  have iD : IntegrableOn D V volume :=
    (dCont.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have iD2 : IntegrableOn (fun z=>D z^2) V volume :=
    ((dCont.pow 2).integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have iQ : IntegrableOn (fun z=>‖LocalDisk.planarGradient q z‖) V volume :=
    (qCont.norm.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have dPoint (z : E₂) (hz : z∈V) : D z^2≤(C/M)*A z := by
    have hf' := hf _ (hVU hz)
    have hσ' : ContDiffAt ℝ ∞ σ (cornerShiftEquiv t z) := hσ.contDiffAt
    change ‖LocalDisk.planarGradient q z-LocalDisk.planarGradient s z‖^2≤_
    have E : LocalDisk.planarGradient q z-LocalDisk.planarGradient s z =
        LocalDisk.planarGradient (cornerNormalizedPull M t (fun p=>f p-σ p)) z :=
      cornerNormalizedPull_gradient_difference M t hf' hσ'
    rw [E,cornerNormalizedPull_planarGradient_sq M t ((hf'.sub hσ').differentiableAt (by simp))]
    exact (div_le_div_of_nonneg_right (hDef _ (hVU hz)) (sq_nonneg M)).trans_eq
      (by dsimp [A]; ring)
  have bD2 : (∫z in V,D z^2)≤C*K/M := by
    have L := setIntegral_mono_on iD2 (iA.const_mul (C/M)) measurableSet_ball dPoint
    rw [integral_const_mul] at L
    exact L.trans ((mul_le_mul_of_nonneg_left bA (div_nonneg hC Mpos.le)).trans_eq
      (by ring))
  have bD : (∫z in V,D z)≤Real.sqrt (C*K/M)*Real.sqrt (volume.real V) := by
    have Dnn (z : E₂) : 0≤D z := norm_nonneg _
    have H := disk_abs_integral_le_sq_root c (3*R) iD iD2
    have E (z : E₂) : |D z|=D z := abs_of_nonneg (Dnn z)
    simp_rw [E] at H
    exact H.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt bD2) (Real.sqrt_nonneg _))
  have bQ : (∫z in V,‖LocalDisk.planarGradient q z‖)≤
      K+Real.sqrt (C*K/M)*Real.sqrt (volume.real V) := by
    have J := setIntegral_mono_on iQ (iSig.add iD) measurableSet_ball
      (fun z _ => by
        have H := norm_add_le (LocalDisk.planarGradient q z-LocalDisk.planarGradient s z)
          (LocalDisk.planarGradient s z)
        rw [sub_add_cancel] at H
        change ‖LocalDisk.planarGradient q z‖≤‖LocalDisk.planarGradient s z‖+D z
        exact H.trans_eq (add_comm _ _))
    change (∫ z in V,‖LocalDisk.planarGradient q z‖)≤
      (∫ z in V,‖LocalDisk.planarGradient s z‖+D z) at J
    rw [integral_add iSig iD] at J
    exact J.trans (add_le_add bSig bD)
  exact ⟨hq,hs,⟨iLap,bLap⟩,⟨iSig,bSig⟩,⟨iD2,bD2⟩,⟨iD,bD⟩,⟨iQ,bQ⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
