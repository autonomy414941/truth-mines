/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientExponential

/-! # Centered exponential bounds on a retained disk

The mean deviation of a locally smooth potential is bounded in L¹ by
the actual L¹ gradient on the triple disk. The nonnegative Green source
then yields a centered exponential estimate at fixed order.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- The segment kernel gives the actual L¹ disk Poincaré bound. -/
theorem diskMean_L1_le_gradient {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {R : ℝ} (hR : 0 < R) (c : Plane) :
    (∫ x in ball c R, |u x-diskMean u c R|) ≤
      8*R*(∫ y in ball c (3*R), gradientMagnitude u y) := by
  let K (x : Plane) := ENNReal.ofReal (inverseDiskKernel (2*R) x)
  let f (x : Plane) := ENNReal.ofReal (diskGradient u c (3*R) x)
  have hK : Measurable K := (inverseDiskKernel_measurable _).ennreal_ofReal
  have hf : Measurable f := (diskGradient_measurable hu _ _).ennreal_ofReal
  have hC : 0 ≤ 4/surfaceMass := div_nonneg (by norm_num) surfaceMass_pos.le
  have hD : 0 < 2*R := by positivity
  have hKmass : (∫⁻ x, K x) = ENNReal.ofReal (surfaceMass*(2*R)) := by
    have H := inverseDiskKernel_power_integral hD (p:=1) (by norm_num) (by norm_num)
    norm_num [K] at H ⊢
    exact H
  have hfmass : (∫⁻ y, f y) = ENNReal.ofReal (∫ y in ball c (3*R), gradientMagnitude u y) := by
    have he : f = (ball c (3*R)).indicator (fun y => ENNReal.ofReal (gradientMagnitude u y)) := by
      funext y
      by_cases hy : y ∈ ball c (3*R)
      · simp [f,diskGradient,hy]
      · simp [f,diskGradient,hy]
    rw [he,lintegral_indicator measurableSet_ball,
      ← ofReal_integral_eq_lintegral_ofReal
        (continuous_integrableOn_ball (gradientMagnitude_continuous hu) c (3*R))
        (Eventually.of_forall fun y => norm_nonneg (fderiv ℝ u y))]
  have hconv : (∫⁻ x, planarConv K f x) = (∫⁻ x, K x)*(∫⁻ y, f y) := by
    unfold planarConv
    rw [lintegral_lintegral_swap (((hK.comp (measurable_fst.sub measurable_snd)).mul
      (hf.comp measurable_snd)).aemeasurable)]
    calc
      _ = ∫⁻ y, (∫⁻ x, K x)*f y := by
        apply lintegral_congr
        intro y
        have hm : AEMeasurable (fun x : Plane => K (x-y)) volume :=
          (hK.comp (measurable_id.sub measurable_const)).aemeasurable
        rw [lintegral_mul_const'' _ hm, lintegral_sub_translate K hK y]
      _ = _ := lintegral_const_mul'' _ hf.aemeasurable
  have hi : IntegrableOn (fun x => |u x-diskMean u c R|) (ball c R) :=
    continuous_integrableOn_ball
      (hu.continuous.sub (continuous_const (y:=diskMean u c R))).abs c R
  have hgoal : ENNReal.ofReal (∫ x in ball c R, |u x-diskMean u c R|) ≤
      ENNReal.ofReal (8*R*(∫ y in ball c (3*R), gradientMagnitude u y)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun _ => abs_nonneg _)]
    calc
      _ ≤ ∫⁻ x in ball c R, ENNReal.ofReal (4/surfaceMass)*planarConv K f x := by
        apply setLIntegral_mono' measurableSet_ball
        intro x hx
        have H := ENNReal.ofReal_le_ofReal (diskMean_deviation_le_kernel hu hR hx)
        rwa [ENNReal.ofReal_mul hC, ofReal_gradientKernel_integral hu hD c x (3*R)] at H
      _ ≤ ∫⁻ x, ENNReal.ofReal (4/surfaceMass)*planarConv K f x :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = _ := by
        rw [lintegral_const_mul'' _ (planarConv_measurable hK hf).aemeasurable,
          hconv,hKmass,hfmass,← ENNReal.ofReal_mul (mul_nonneg surfaceMass_pos.le hD.le),
          ← ENNReal.ofReal_mul hC]
        congr 1
        field_simp [surfaceMass_pos.ne']
        ring
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg (by positivity) (integral_nonneg fun y => norm_nonneg (fderiv ℝ u y)))).mp hgoal

private theorem retained_disk_volume_pos {r : ℝ} (hr : 0 < r) :
    0 < volume.real (ball (0:Plane) r) :=
  ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_lt_top.ne

/-- The mean-centered integral on a genuine disk is zero. -/
theorem diskMean_centered_integral_zero {u : Plane → ℝ} {c : Plane} {R : ℝ}
    (hR : 0 < R) (hi : IntegrableOn u (ball c R)) :
    (∫ x in ball c R, u x-diskMean u c R) = 0 := by
  rw [integral_sub hi (integrableOn_const measure_ball_lt_top.ne),integral_const,
    measureReal_restrict_apply_univ,smul_eq_mul,diskMean]
  have hp : 0 < volume.real (ball c R) :=
    ENNReal.toReal_pos (measure_ball_pos volume _ hR).ne' measure_ball_lt_top.ne
  field_simp [hp.ne']
  ring

/-- On the smaller disk the mean changes by at most the larger centered
L¹ mass divided by the smaller volume. -/
theorem diskMean_half_diff_le {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u) {N : ℝ}
    (hN : (∫ x in ball (0:Plane) 1, |u x-diskMean u 0 1|) ≤ N) :
    |diskMean u 0 (1/2)-diskMean u 0 1| ≤ N/volume.real (ball (0:Plane) (1/2)) := by
  have hsub : ball (0:Plane) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have hi : IntegrableOn (fun x => |u x-diskMean u 0 1|) (ball 0 1) :=
    continuous_integrableOn_ball
      (hu.continuous.sub (continuous_const (y:=diskMean u 0 1))).abs 0 1
  have hmass : (∫ x in ball (0:Plane) (1/2), |u x-diskMean u 0 1|) ≤ N :=
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => abs_nonneg _)
      (Eventually.of_forall hsub)).trans hN
  let V := volume.real (ball (0:Plane) (1/2))
  have hV : 0 < V := retained_disk_volume_pos (by norm_num)
  have hmean : diskMean u 0 (1/2)-diskMean u 0 1 =
      (∫ x in ball (0:Plane) (1/2), u x-diskMean u 0 1)/V := by
    rw [integral_sub (continuous_integrableOn_ball hu.continuous 0 _)
      (integrableOn_const measure_ball_lt_top.ne),
      integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
    change (∫ x in ball (0:Plane) (1/2), u x)/V - diskMean u 0 1 =
      ((∫ x in ball (0:Plane) (1/2), u x)-V*diskMean u 0 1)/V
    field_simp [hV.ne']
  rw [hmean,abs_div,abs_of_pos hV]
  exact div_le_div_of_nonneg_right
    ((abs_integral_le_integral_abs (f:=fun x => u x-diskMean u 0 1)
      (μ:=volume.restrict (ball (0:Plane) (1/2)))).trans hmass) hV.le

/-- A numerical constant depending only on the chosen fixed radii. -/
def retainedCenteredMass : ℝ :=
  8 + volume.real (ball (0:Plane) 1)*(8/volume.real (ball (0:Plane) (1/2)))

def retainedWExpConstant (s : ℝ) : ℝ :=
  Real.exp (s*(8*retainedCenteredMass/surfaceMass))*diskExpAreaConstant 1

theorem retainedWExpConstant_nonneg (s : ℝ) : 0 ≤ retainedWExpConstant s := by
  apply mul_nonneg (Real.exp_pos _).le
  unfold diskExpAreaConstant
  exact integral_nonneg fun x => logKernelMajorant_nonneg (by norm_num) x

/-- Superharmonic W after subtracting its actual mean on the same
half-radius disk used for the other field. The L¹ gradient bound and
the small actual Laplacian mass yield the centered exponential bound. -/
theorem retainedW_centered_exponential {W : Plane → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hW : ContDiffOn ℝ ∞ W (ball (0:Plane) 4))
    (hneg : ∀ x ∈ ball (0:Plane) 3, Laplacian.laplacian W x ≤ 0)
    (hgrad : (∫ x in ball (0:Plane) 3, gradientMagnitude W x) ≤ 1)
    (hsmall : s*(∫ x in ball (0:Plane) 3, -Laplacian.laplacian W x) ≤ surfaceMass/2) :
    IntegrableOn (fun x => Real.exp (s*(W x-diskMean W 0 (1/2)))) (ball (0:Plane) (1/2)) ∧
      (∫ x in ball (0:Plane) (1/2), Real.exp (s*(W x-diskMean W 0 (1/2)))) ≤
        retainedWExpConstant s := by
  obtain ⟨v,hv,hEq,hLap⟩ := exists_smooth_disk_extension
    (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ)<4) hW
  have hderiv (x : Plane) (hx : x ∈ ball (0:Plane) 3) :
      gradientMagnitude v x = gradientMagnitude W x := by
    have H : v =ᶠ[𝓝 x] W := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact hEq (ball_subset_closedBall hy)
    exact congrArg norm H.fderiv_eq
  have hg : (∫ x in ball (0:Plane) 3, gradientMagnitude v x) ≤ 1 := by
    rw [setIntegral_congr_fun measurableSet_ball hderiv]
    exact hgrad
  have hmass : (∫ x in ball (0:Plane) 1, |v x-diskMean v 0 1|) ≤ 8 := by
    have H := diskMean_L1_le_gradient hv (R:=1) (by norm_num) 0
    norm_num at H
    linarith
  have hdiff := diskMean_half_diff_le hv hmass
  let m := diskMean v 0 (1/2)
  let w (x : Plane) := v x-m
  have hw : ContDiff ℝ ∞ w := hv.sub contDiff_const
  have hwLap (x : Plane) : Laplacian.laplacian w x = Laplacian.laplacian v x := by
    have h1 : ContDiffAt ℝ 2 v x := (hv.of_le (by simp)).contDiffAt
    have h2 : ContDiffAt ℝ 2 (fun _ : Plane => m) x := contDiffAt_const
    change Laplacian.laplacian (v-(fun _ : Plane => m) : Plane → ℝ) x = _
    rw [h1.laplacian_sub h2]
    simp [InnerProductSpace.laplacian_const]
  have hvneg (x : Plane) (hx : x ∈ ball (0:Plane) 3) :
      Laplacian.laplacian v x ≤ 0 := by rw [hLap hx]; exact hneg x hx
  have hsub : ball (0:Plane) 1 ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have hw0 (x : Plane) (hx : x ∈ ball (0:Plane) 1) :
      Laplacian.laplacian w x ≤ 0 := by rw [hwLap]; exact hvneg x (hsub hx)
  have hsmall' : s*(∫ x in ball (0:Plane) 1, -Laplacian.laplacian w x) ≤ surfaceMass/2 := by
    simp_rw [hwLap]
    have HE : (∫ x in ball (0:Plane) 3, -Laplacian.laplacian v x) =
        ∫ x in ball (0:Plane) 3, -Laplacian.laplacian W x := by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      change -Laplacian.laplacian v x = -Laplacian.laplacian W x
      rw [hLap hx]
    refine (mul_le_mul_of_nonneg_left ?_ hs).trans hsmall
    rw [← HE]
    exact setIntegral_mono_set (continuous_integrableOn_ball (laplacian_continuous hv).neg 0 3)
      (by filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
          exact neg_nonneg.mpr (hvneg x hx)) (Eventually.of_forall hsub)
  have hL1 : (∫ x in ball (0:Plane) 1, |w x|) ≤ retainedCenteredMass := by
    have hi₁ : IntegrableOn (fun x => |v x-diskMean v 0 1|) (ball 0 1) :=
      continuous_integrableOn_ball
        (hv.continuous.sub (continuous_const (y:=diskMean v 0 1))).abs 0 1
    have hi₂ : IntegrableOn (fun _ : Plane => |diskMean v 0 (1/2)-diskMean v 0 1|)
        (ball 0 1) := integrableOn_const measure_ball_lt_top.ne
    calc
      _ ≤ ∫ x in ball (0:Plane) 1, |v x-diskMean v 0 1|+
          |diskMean v 0 (1/2)-diskMean v 0 1| := by
        apply setIntegral_mono_on (continuous_integrableOn_ball hw.continuous.abs 0 1)
          (hi₁.add hi₂) measurableSet_ball
        intro x _
        unfold w m
        rw [show v x-diskMean v 0 (1/2) =
          (v x-diskMean v 0 1)-(diskMean v 0 (1/2)-diskMean v 0 1) by ring]
        change |(v x-diskMean v 0 1)-(diskMean v 0 (1/2)-diskMean v 0 1)| ≤
          |v x-diskMean v 0 1|+|diskMean v 0 (1/2)-diskMean v 0 1|
        simpa only [sub_zero,zero_sub,abs_neg] using
          abs_sub_le (v x-diskMean v 0 1) 0 (diskMean v 0 (1/2)-diskMean v 0 1)
      _ ≤ _ := by
        rw [integral_add hi₁ hi₂,integral_const,measureReal_restrict_apply_univ,smul_eq_mul]
        exact add_le_add hmass (mul_le_mul_of_nonneg_left hdiff measureReal_nonneg)
  have hmb : localMeanBound w 0 1 ≤ 8*retainedCenteredMass/surfaceMass := by
    unfold localMeanBound
    norm_num
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hL1 (by norm_num))
      surfaceMass_pos.le
  obtain ⟨_,⟨hi,hle⟩,_⟩ := superharmonic_local_exponential_bounds
    (R:=1) (S:=4) (by norm_num) (by norm_num) hs 0 hw.contDiffOn hw0 hsmall'
  have hsmallsub : ball (0:Plane) (1/2) ⊆ ball 0 3 := ball_subset_ball (by norm_num)
  have hm : m = diskMean W 0 (1/2) := by
    unfold m diskMean
    congr 1
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact hEq (ball_subset_closedBall (hsmallsub hx))
  have He : (fun x => Real.exp (s*w x)) =ᵐ[volume.restrict (ball (0:Plane) (1/2))]
      fun x => Real.exp (s*(W x-diskMean W 0 (1/2))) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp [w,hm,hEq (ball_subset_closedBall (hsmallsub hx))]
  refine ⟨hi.congr He,?_⟩
  rw [← integral_congr_ae He]
  refine hle.trans (mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmb hs)) ?_)
  unfold diskExpAreaConstant
  exact integral_nonneg fun x => logKernelMajorant_nonneg (by norm_num) x

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
