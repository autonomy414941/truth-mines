/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonGradient
public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskHarmonicAnalytic
import Mathlib.Tactic

/-! # Signed approximation by true smooth disk means

The absolute Green defect is controlled by the signed forcing norm.
The two-jet compactness of the existing smooth probability means
then gives harmonicity of their limit without a sign assumption.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open Set Filter MeasureTheory Metric InnerProductSpace
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem disk_sqrt_sq_le_fourth {f : Plane→ℝ} (hf : Continuous f)
    (c : Plane) (R : ℝ) :
    Real.sqrt (∫ y in ball c R,f y^2)≤
      diskFourthNorm f c R*(volume.real (ball c R))^(1/4:ℝ) := by
  let μ := (volume:Measure Plane).restrict (ball c R)
  let hμ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h2 : MemLp (fun y=>f y^2) 2 μ := (memLp_two_iff_integrable_sq
    (hf.pow 2).aestronglyMeasurable).2
      (continuous_integrableOn_ball ((hf.pow 2).pow 2) c R)
  have H := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ)
    (show (2:ℝ).HolderConjugate 2 from Real.holderConjugate_iff.mpr (by norm_num))
    (Eventually.of_forall fun y=>sq_nonneg (f y))
    (Eventually.of_forall fun _=>zero_le_one)
    (by simpa using h2) (memLp_const (1:ℝ))
  have H' : (∫ y in ball c R,f y^2)≤
      Real.sqrt (∫ y in ball c R,|f y|^(4:ℝ))*Real.sqrt (volume.real (ball c R)) := by
    simp only [Real.rpow_two,← Real.sqrt_eq_rpow,mul_one,
      integral_const,smul_eq_mul] at H
    have E (y : Plane) : (f y^2)^2=|f y|^(4:ℝ) := by
      rw [show (4:ℝ)=(4:ℕ) by norm_num,Real.rpow_natCast]
      rw [show (4:ℕ)=2*2 by norm_num,pow_mul,sq_abs]
    simp_rw [E] at H
    simpa [μ,measureReal_def] using H
  refine (Real.sqrt_le_sqrt H').trans_eq ?_
  rw [Real.sqrt_mul (Real.sqrt_nonneg _)]
  have e (a : ℝ) (ha : 0≤a) : Real.sqrt (Real.sqrt a)=a^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,← Real.rpow_mul ha]
    norm_num
  rw [e _ (setIntegral_nonneg measurableSet_ball (fun _ _=>Real.rpow_nonneg (abs_nonneg _) _)),
    e _ measureReal_nonneg]
  rfl

/-- Absolute defect of the existing smooth probability mean, with the
genuine logarithmic Green potential and no sign condition. -/
theorem radialSmoothMean_signed_defect {q : Plane→ℝ} (hq : ContDiff ℝ ∞ q)
    {R : ℝ} (hR : 0<R) (z : Plane) :
    |q z-radialSmoothMean R q z|≤
      (∫ y in ball z R, |Laplacian.laplacian q y| *diskLog R (y-z))/surfaceMass := by
  let u (y : Plane) := q (y+z)
  let H := ∫ y in ball (0:Plane) R, |Laplacian.laplacian u y| *diskLog R y
  have hu : ContDiff ℝ ∞ u := hq.comp (contDiff_id.add contDiff_const)
  have hu0 : u 0=q z := by simp [u]
  have hpt (t : ℝ) (ht : t∈Ioo 0 R) :
      |surfaceMass*q z-sphereIntegral u t|≤H := by
    have he := sphereIntegral_sub_center_eq_log hu ht.1
    rw [hu0] at he
    rw [abs_sub_comm,he]
    exact diskLog_integral_abs_le (laplacian_continuous hu) ht.1 ht.2.le
  rw [radialSmoothMean_defect_integral hq.continuous hR z]
  change |∫ t in 0..R,t*radialMeanProfile R t*(surfaceMass*q z-sphereIntegral u t)|≤_
  have hc₁ : Continuous (fun t=>t*radialMeanProfile R t) :=
    continuous_id.mul (radialMeanProfile_continuous R)
  have hc₂ : Continuous (fun t=>surfaceMass*q z-sphereIntegral u t) :=
    continuous_const.sub (continuous_sphereIntegral hu.continuous)
  refine (intervalIntegral.abs_integral_le_integral_abs hR.le).trans ?_
  have hi : IntervalIntegrable (fun t=>|t*radialMeanProfile R t*(surfaceMass*q z-sphereIntegral u t)|) volume 0 R :=
    (hc₁.mul hc₂).abs.intervalIntegrable _ _
  have hj : IntervalIntegrable (fun t=>t*radialMeanProfile R t*H) volume 0 R :=
    (hc₁.mul (continuous_const (y:=H))).intervalIntegrable _ _
  have ho := intervalIntegral.integral_mono_on_of_le_Ioo hR.le hi hj
    (fun t ht=>by
      change |t*radialMeanProfile R t*(surfaceMass*q z-sphereIntegral u t)|≤t*radialMeanProfile R t*H
      rw [abs_mul,abs_of_nonneg (mul_nonneg ht.1.le (radialMeanProfile_nonneg hR t))]
      exact mul_le_mul_of_nonneg_left (hpt t ht) (mul_nonneg ht.1.le (radialMeanProfile_nonneg hR t)))
  change _≤∫ t in 0..R,t*radialMeanProfile R t*H at ho
  refine ho.trans_eq ?_
  rw [intervalIntegral.integral_mul_const]
  have hnorm : (∫ t in 0..R,t*radialMeanProfile R t)=1/surfaceMass :=
    (eq_div_iff surfaceMass_pos.ne').2 (radialMeanProfile_normalization hR)
  rw [hnorm]
  have e : H=∫ y in ball z R,|Laplacian.laplacian q y| *diskLog R (y-z) := by
    unfold H
    simp_rw [show Laplacian.laplacian u=fun y=>Laplacian.laplacian q (y+z)
      from funext (laplacian_translate q z)]
    rw [show (fun y=>|Laplacian.laplacian q (y+z)| *diskLog R y)=
      (fun y=>|Laplacian.laplacian q (y+z)| *diskLog R (y+z-z)) from funext fun y=>by simp,
      integral_ball_translate (fun y=>|Laplacian.laplacian q y| *diskLog R (y-z))]
  rw [e]
  ring

theorem radialSmoothMean_signed_error {q : Plane→ℝ} (hq : ContDiff ℝ ∞ q)
    {R : ℝ} (hR : 0<R) (c : Plane) {x : Plane} (hx : x∈ball c R) :
    |q x-radialSmoothMean R q x|≤
      (2*Real.sqrt surfaceMass*R/surfaceMass*
        (volume.real (ball c (2*R)))^(1/4:ℝ))*
      diskFourthNorm (Laplacian.laplacian q) c (2*R) := by
  have H := radialSmoothMean_signed_defect hq hR x
  have hL := diskLog_L2_pairing_bound (laplacian_continuous hq) hR (inner_center_ball_subset c x hx)
  have hs := disk_sqrt_sq_le_fourth (laplacian_continuous hq) c (2*R)
  refine H.trans ((div_le_div_of_nonneg_right hL surfaceMass_pos.le).trans ?_)
  exact ((div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hs (by positivity)) surfaceMass_pos.le)).trans_eq (by ring)

/-- Actual harmonic limit of the smooth radial means for signed data. -/
theorem radialSmoothMean_local_signed_harmonic_subseq {R M : ℝ} (hR : 0<R) (hM : 0≤M)
    (c : Plane) (q : ℕ→Plane→ℝ)
    (hq : ∀ n, ContDiffOn ℝ ∞ (q n) (ball c (3*R)))
    (hmass : ∀ n, (∫ y in ball c (2*R),|q n y|)≤M)
    (hsource : Tendsto (fun n => ∫ y in ball c (2*R), |Laplacian.laplacian (q n) y|)
      atTop (𝓝 0)) :
    ∃ ψ : ℕ→ℕ, StrictMono ψ ∧ ∃ h : Plane→ℝ,
      ContinuousOn h (closedBall c (R/2)) ∧
      InnerProductSpace.HarmonicOnNhd h (ball c (R/2)) ∧
      TendstoUniformlyOn (fun n => radialSmoothMean R (q (ψ n))) h atTop
        (closedBall c (R/2)) := by
  obtain ⟨ψ,hψ,H,hH,hlim⟩ := radialSmoothMean_local_jet_subseq hR hM c q hq hmass
  let u (n : ℕ) := radialSmoothMean R (q (ψ n))
  let h (x : Plane) := (H x).1
  let U := ball c (R/2)
  let K := closedBall c (R/2)
  have hUK : U⊆K := ball_subset_closedBall
  have hUR : U⊆ball c R := ball_subset_ball (by linarith)
  obtain ⟨C,hC,hb⟩ := radialSmoothMean_local_derivative_bounds hR
  have hu (n : ℕ) : ContDiffOn ℝ ∞ (u n) U := ((hb _ _ (hq (ψ n))).1).mono hUR
  have hH' : ContinuousOn H U := hH.mono hUK
  have hl : TendstoUniformlyOn (fun n => diskTwoJet (u n)) H atTop U := hlim.mono hUK
  obtain ⟨hh,_,he₂⟩ := diskTwoJet_limit_identifies isOpen_ball hu hH' hl
  obtain ⟨hv,_,hv₂⟩ := diskTwoJet_uniform_components hlim
  obtain ⟨D,hD,hDle⟩ := radialSmoothMean_local_laplacian_bound hR
  have hsource' := hsource.comp hψ.tendsto_atTop
  have hzero (x : Plane) (hx : x∈U) : Laplacian.laplacian h x=0 := by
    have hlt : Tendsto (fun n => Laplacian.laplacian (u n) x) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      refine squeeze_zero (g:=fun n => D*(∫ y in ball c (2*R),|Laplacian.laplacian (q (ψ n)) y|))
        (fun _ => abs_nonneg _) (fun n => ?_) ?_
      · simpa [u] using hDle (q (ψ n)) c (hq (ψ n)) x (hUR hx)
      · simpa [Function.comp_def] using hsource'.const_mul D
    have ht := diskTwoJet_trace_continuous.continuousAt.tendsto.comp (hv₂.tendsto_at (hUK hx))
    have ht' : Tendsto (fun n => Laplacian.laplacian (u n) x) atTop
        (𝓝 (Laplacian.laplacian h x)) := by
      simpa only [Function.comp_def,← diskLaplacian_trace,← he₂ hx] using ht
    exact tendsto_nhds_unique ht' hlt
  refine ⟨ψ,hψ,h,hH.fst,?_ ,hv⟩
  intro x hx
  refine ⟨hh.contDiffAt (isOpen_ball.mem_nhds hx),?_⟩
  filter_upwards [isOpen_ball.mem_nhds hx] with y hy
  exact hzero y hy

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
