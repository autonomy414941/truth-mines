/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSmoothMean

/-! # Small-mass local smooth mean error

For a smooth superharmonic function the error from its normalized smooth
radial mean is nonnegative. Its L¹ error both in area and on every
unit-speed straight line in the inner disk is bounded by a constant times
the true local Laplacian mass. The area and line bounds follow by Tonelli/
Fubini using the already established inverse-power majorants. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

def smoothMeanAreaErrorConstant (R : ℝ) : ℝ :=
  (2/surfaceMass)*(∫ x in ball (0:Plane) (3*R), logKernelMajorant (3*R) x)

def smoothMeanLineErrorConstant (R : ℝ) : ℝ :=
  (2/surfaceMass)*(4*R+(3*R)^(1/2:ℝ)*(∫ t in ball (0:ℝ) (4*R), |t|^(-(1/2:ℝ))))

theorem inner_center_ball_subset {R : ℝ} (c x : Plane) (hx : x∈ball c R) :
    ball x R ⊆ ball c (2*R) := by
  intro y hy
  rw [mem_ball] at *
  linarith [dist_triangle y x c]

theorem outer_ball_subset_center {R : ℝ} (c x : Plane) (hx : x∈ball c R) :
    ball c (2*R) ⊆ ball x (3*R) := by
  intro y hy
  rw [mem_ball] at *
  linarith [dist_triangle y c x,dist_comm c x]

theorem radialSmoothMean_defect_majorant_global {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    {R : ℝ} (hR : 0<R) (c : Plane)
    (hneg : ∀ y∈ball c (2*R), Laplacian.laplacian q y≤0)
    {x : Plane} (hx : x∈ball c R) :
    0≤q x-radialSmoothMean R q x ∧
    q x-radialSmoothMean R q x ≤
      (2/surfaceMass) * ∫ y, logKernelMajorant (3*R) (y-x)
        ∂diskSourceMeasure (positiveLaplacianSource q) c (2*R) := by
  have hsub := inner_center_ball_subset c x hx
  have hsub' := outer_ball_subset_center c x hx
  have hp := radialSmoothMean_pointwise_global hq hR x (fun y hy => hneg y (hsub hy))
  refine ⟨hp.1,hp.2.trans ?_⟩
  let f := positiveLaplacianSource q
  let ν := diskSourceMeasure f c (2*R)
  have hf := positiveLaplacianSource_continuous hq
  have hfpos := positiveLaplacianSource_nonneg q
  have hD : 0<3*R := by positivity
  have hν : ∀ᵐ y ∂ν, y∈ball c (2*R) := diskSourceMeasure_ae_ball f c (2*R)
  have hlog : Integrable (fun y => diskLog (3*R) (y-x)) ν :=
    integrable_diskSourceMeasure hf hfpos
      ((integrableOn_ball_translate (diskLog_integrableOn hD)).mono_set hsub')
  have hK : Integrable (fun y => logKernelMajorant (3*R) (y-x)) ν :=
    integrable_diskSourceMeasure hf hfpos
      ((integrableOn_ball_translate (logKernelMajorant_integrableOn hD)).mono_set hsub')
  have hsrc : (∫ y in ball x R, (-Laplacian.laplacian q y)*diskLog R (y-x)) ≤
      ∫ y in ball c (2*R), f y*diskLog (3*R) (y-x) := by
    have hi := (diskLog_translate_mul_integrable hf (x:=x) hD).mono_set hsub'
    calc
      _ ≤ ∫ y in ball x R, f y*diskLog (3*R) (y-x) := by
        apply setIntegral_mono_on (diskLog_translate_mul_integrable (laplacian_continuous hq).neg hR)
          (hi.mono_set hsub) measurableSet_ball
        intro y hy
        change (-Laplacian.laplacian q y)*diskLog R (y-x) ≤ _
        have hn := hneg y (hsub hy)
        have he : -Laplacian.laplacian q y=f y := (max_eq_right (neg_nonneg.mpr hn)).symm
        rw [he]
        apply mul_le_mul_of_nonneg_left _ (hfpos y)
        by_cases hz : y-x=0
        · simp [diskLog,hz]
        · have hn' := norm_pos_iff.mpr hz
          exact Real.log_le_log (div_pos hR hn')
            (div_le_div_of_nonneg_right (by linarith) hn'.le)
      _ ≤ _ := setIntegral_mono_set hi
        (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
            exact mul_nonneg (hfpos y) (diskLog_nonneg hD (by simpa [mem_ball,dist_eq_norm] using hsub' hy)))
        (Filter.Eventually.of_forall hsub)
  have hsrc' : (∫ y, diskLog (3*R) (y-x) ∂ν) ≤
      2*∫ y, logKernelMajorant (3*R) (y-x) ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono_ae hlog (hK.const_mul _)
    filter_upwards [hν] with y hy
    exact diskLog_le_majorant_mul_two hD (by simpa [mem_ball,dist_eq_norm] using hsub' hy)
  rw [← integral_diskSourceMeasure hf hfpos] at hsrc
  refine (div_le_div_of_nonneg_right (hsrc.trans hsrc') surfaceMass_pos.le).trans_eq ?_
  ring

/-- Integrating the actual defect against an outer finite measure and a
spatial evaluation map reduces to the local source mass. -/
theorem radialSmoothMean_defect_integral_with_map {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    {R : ℝ} (hR : 0<R) (c : Plane)
    (hneg : ∀ y∈ball c (2*R), Laplacian.laplacian q y≤0)
    (z : α → Plane) (hz : Measurable z) (hinner : ∀ᵐ t ∂μ, z t∈ball c R)
    (C : ℝ)
    (hkernel : ∀ y∈ball c (2*R), Integrable (fun t => logKernelMajorant (3*R) (y-z t)) μ ∧
      (∫ t, logKernelMajorant (3*R) (y-z t) ∂μ)≤C) :
    Integrable (fun t => |q (z t)-radialSmoothMean R q (z t)|) μ ∧
      (∫ t, |q (z t)-radialSmoothMean R q (z t)| ∂μ) ≤
      (2/surfaceMass)*C*(∫ y in ball c (2*R), -Laplacian.laplacian q y) := by
  let f := positiveLaplacianSource q
  let ν := diskSourceMeasure f c (2*R)
  let F (p : Plane×α) := logKernelMajorant (3*R) (p.1-z p.2)
  have hf := positiveLaplacianSource_continuous hq
  have hfpos := positiveLaplacianSource_nonneg q
  let : IsFiniteMeasure ν := diskSourceMeasure_finite hf c (2*R)
  have hν : ∀ᵐ y ∂ν, y∈ball c (2*R) := diskSourceMeasure_ae_ball f c (2*R)
  have hmass : ν.real univ = ∫ y in ball c (2*R), -Laplacian.laplacian q y := by
    rw [diskSourceMeasure_mass hf hfpos]
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    exact max_eq_right (neg_nonneg.mpr (hneg y hy))
  have hD : 0<3*R := by positivity
  have hF : Measurable F := (logKernelMajorant_measurable _).comp
    (measurable_fst.sub (hz.comp measurable_snd))
  have hsource : ∀ᵐ y ∂ν, Integrable (fun t => F (y,t)) μ ∧ (∫ t, F (y,t) ∂μ)≤C :=
    hν.mono fun y hy => hkernel y hy
  have hi : Integrable F (ν.prod μ) := by
    rw [integrable_prod_iff hF.aestronglyMeasurable]
    refine ⟨hsource.mono fun y hy => hy.1,?_⟩
    apply (integrable_const C).mono' hF.aestronglyMeasurable.norm.integral_prod_right'
    filter_upwards [hsource] with y hy
    have he : (∫ t, ‖F (y,t)‖ ∂μ) = ∫ t, F (y,t) ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      exact Real.norm_of_nonneg (logKernelMajorant_nonneg hD.le _)
    rw [he, Real.norm_of_nonneg (integral_nonneg fun t => logKernelMajorant_nonneg hD.le _)]
    exact hy.2
  let G (t : α) := (2/surfaceMass)*∫ y, F (y,t) ∂ν
  have hG : Integrable G μ := hi.integral_prod_right.const_mul _
  have hpt : ∀ᵐ t ∂μ, |q (z t)-radialSmoothMean R q (z t)|≤G t := by
    filter_upwards [hinner] with t ht
    have hh := radialSmoothMean_defect_majorant_global hq hR c hneg ht
    rw [abs_of_nonneg hh.1]
    exact hh.2
  have hmeas : Measurable (fun t => |q (z t)-radialSmoothMean R q (z t)|) :=
    continuous_abs.measurable.comp ((hq.continuous.measurable.comp hz).sub
      ((radialSmoothMean_continuous hR hq.continuous).measurable.comp hz))
  have hgi : Integrable (fun t => |q (z t)-radialSmoothMean R q (z t)|) μ := by
    apply hG.mono' hmeas.aestronglyMeasurable
    filter_upwards [hpt] with t ht
    simpa using ht
  refine ⟨hgi,?_⟩
  calc
    _ ≤ ∫ t, G t ∂μ := integral_mono_ae hgi hG hpt
    _ = (2/surfaceMass)*∫ y, ∫ t, F (y,t) ∂μ ∂ν := by
      unfold G
      rw [integral_const_mul,← integral_integral_swap hi]
    _ ≤ (2/surfaceMass)*∫ y, C ∂ν := mul_le_mul_of_nonneg_left
      (integral_mono_ae hi.integral_prod_left (integrable_const C) (hsource.mono fun y hy => hy.2))
      (div_nonneg (by norm_num) surfaceMass_pos.le)
    _ = _ := by simp only [integral_const,smul_eq_mul,hmass]; ring

theorem radialSmoothMean_area_error_global {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    {R : ℝ} (hR : 0<R) (c : Plane)
    (hneg : ∀ y ∈ ball c (2*R), Laplacian.laplacian q y ≤ 0) :
    IntegrableOn (fun x => |q x-radialSmoothMean R q x|) (ball c R) ∧
      (∫ x in ball c R, |q x-radialSmoothMean R q x|) ≤
        smoothMeanAreaErrorConstant R*(∫ y in ball c (2*R), -Laplacian.laplacian q y) := by
  let : IsFiniteMeasure ((volume:Measure Plane).restrict (ball c R)) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine radialSmoothMean_defect_integral_with_map (volume.restrict (ball c R)) hq hR c hneg
    id measurable_id (ae_restrict_mem measurableSet_ball)
    (∫ x in ball (0:Plane) (3*R), logKernelMajorant (3*R) x) ?_
  intro y hy
  have hsub : ball c R ⊆ ball y (3*R) := by
    intro x hx
    rw [mem_ball] at *
    linarith [dist_triangle x c y,dist_comm c y]
  have h := logKernelMajorant_area (by positivity : 0<3*R) c y hsub
  change IntegrableOn (fun t : Plane => logKernelMajorant (3*R) (y-t)) (ball c R) ∧
    (∫ t in ball c R, logKernelMajorant (3*R) (y-t)) ≤ ∫ x in ball (0:Plane) (3*R), logKernelMajorant (3*R) x
  have he : (fun t : Plane => logKernelMajorant (3*R) (y-t)) =
      fun t => logKernelMajorant (3*R) (t-y) := by
    funext t
    rw [show y-t=-(t-y) by abel,logKernelMajorant_even]
  rw [he]
  exact h

theorem radialSmoothMean_line_error_global {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    {R : ℝ} (hR : 0<R) (c e : Plane) (he : ‖e‖=1)
    (hneg : ∀ y∈ball c (2*R), Laplacian.laplacian q y≤0) :
    IntegrableOn (fun t : ℝ => |q (c+t • e)-radialSmoothMean R q (c+t • e)|) (Ioo (-R) R) ∧
      (∫ t in Ioo (-R) R, |q (c+t • e)-radialSmoothMean R q (c+t • e)|) ≤
        smoothMeanLineErrorConstant R*(∫ y in ball c (2*R), -Laplacian.laplacian q y) := by
  unfold smoothMeanLineErrorConstant
  refine radialSmoothMean_defect_integral_with_map (volume.restrict (Ioo (-R) R)) hq hR c hneg
    (fun t : ℝ => c+t • e) (by fun_prop) ?_
    (4*R+(3*R)^(1/2:ℝ)*(∫ t in ball (0:ℝ) (4*R), |t|^(-(1/2:ℝ)))) ?_
  · filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with t ht
    simpa [mem_ball,dist_eq_norm,norm_smul,Real.norm_eq_abs,he] using (abs_lt.mpr ht : |t|<R)
  · intro y hy
    obtain ⟨hi,hle⟩ := logKernelMajorant_line (by positivity : 0<3*R) (by positivity : 0<2*R)
      c y e he (ball_subset_closedBall hy)
    have hsub : Ioo (-R) R ⊆ Ioo (-(2*R)) (2*R) := fun t ht =>
      ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have heq : (fun t : ℝ => logKernelMajorant (3*R) (y-(c+t • e))) =
        fun t => logKernelMajorant (3*R) (c+t • e-y) := by
      funext t
      rw [show y-(c+t • e)=-(c+t • e-y) by abel,logKernelMajorant_even]
    rw [heq]
    refine ⟨hi.mono_set hsub,?_⟩
    have h := (setIntegral_mono_set hi (Filter.Eventually.of_forall fun t =>
      logKernelMajorant_nonneg (by positivity : 0≤3*R) (c+t • e-y))
      (Filter.Eventually.of_forall hsub)).trans hle
    simpa only [show 2*(2*R)=4*R by ring] using h

theorem radialSmoothMean_eqOn {R : ℝ} (hR : 0<R) {c : Plane} {q v : Plane → ℝ}
    (he : EqOn q v (closedBall c (2*R))) :
    EqOn (radialSmoothMean R q) (radialSmoothMean R v) (ball c R) := by
  intro x hx
  unfold radialSmoothMean
  apply integral_congr_ae
  filter_upwards with y
  by_cases hy : y∈ball (0:Plane) R
  · have hxy : x-y∈closedBall c (2*R) := by
      apply mem_closedBall.mpr
      rw [dist_eq_norm,show x-y-c=(x-c)-y by abel]
      have h := norm_sub_le (x-c) y
      have hx' := mem_ball.mp hx
      rw [dist_eq_norm] at hx'
      linarith [mem_ball_zero_iff.mp hy]
    rw [he hxy]
  · rw [radialMeanKernel_zero hR hy]
    simp

/-- Inner disk and line L¹ approximation by the genuine smooth radial
mean. The source mass is on the intermediate disk, whose closure is
strictly inside the smooth superharmonic domain. -/
theorem radialSmoothMean_local_error {q : Plane → ℝ} {R : ℝ} (hR : 0<R) (c : Plane)
    (hq : ContDiffOn ℝ ∞ q (ball c (3*R)))
    (hneg : ∀ y∈ball c (3*R), Laplacian.laplacian q y≤0) :
    (∀ x∈ball c R, 0≤q x-radialSmoothMean R q x) ∧
    (IntegrableOn (fun x => |q x-radialSmoothMean R q x|) (ball c R) ∧
      (∫ x in ball c R, |q x-radialSmoothMean R q x|) ≤ smoothMeanAreaErrorConstant R *
        (∫ y in ball c (2*R), -Laplacian.laplacian q y)) ∧
    (∀ e : Plane, ‖e‖=1 →
      IntegrableOn (fun t : ℝ => |q (c+t • e)-radialSmoothMean R q (c+t • e)|) (Ioo (-R) R) ∧
      (∫ t in Ioo (-R) R, |q (c+t • e)-radialSmoothMean R q (c+t • e)|) ≤
        smoothMeanLineErrorConstant R*(∫ y in ball c (2*R), -Laplacian.laplacian q y)) := by
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension
    (by positivity : 0<2*R) (by linarith : 2*R<3*R) hq
  have hqv (x : Plane) (hx : x∈ball c R) : v x=q x :=
    he (ball_subset_closedBall (ball_subset_ball (by linarith : R≤2*R) hx))
  have hm := radialSmoothMean_eqOn hR he
  have hvneg (y : Plane) (hy : y∈ball c (2*R)) : Laplacian.laplacian v y≤0 := by
    rw [hlap hy]
    exact hneg y (ball_subset_ball (by linarith) hy)
  have hmass : (∫ y in ball c (2*R), -Laplacian.laplacian v y)=
      ∫ y in ball c (2*R), -Laplacian.laplacian q y := by
    apply setIntegral_congr_fun measurableSet_ball
    intro y hy
    exact congrArg Neg.neg (hlap hy)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [← hqv x hx,← hm hx]
    exact (radialSmoothMean_pointwise_global hv hR x
      (fun y hy => hvneg y (inner_center_ball_subset c x hx hy))).1
  · obtain ⟨hi,hle⟩ := radialSmoothMean_area_error_global hv hR c hvneg
    have he' : (fun x => |v x-radialSmoothMean R v x|) =ᵐ[volume.restrict (ball c R)]
        fun x => |q x-radialSmoothMean R q x| := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [hqv x hx,hm hx]
    exact ⟨hi.congr he',by rwa [← integral_congr_ae he',← hmass]⟩
  · intro e hE
    obtain ⟨hi,hle⟩ := radialSmoothMean_line_error_global hv hR c e hE hvneg
    have he' : (fun t : ℝ => |v (c+t • e)-radialSmoothMean R v (c+t • e)|) =ᵐ[volume.restrict (Ioo (-R) R)]
        fun t => |q (c+t • e)-radialSmoothMean R q (c+t • e)| := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have hx : c+t • e∈ball c R := by
        simpa [mem_ball,dist_eq_norm,norm_smul,Real.norm_eq_abs,hE] using (abs_lt.mpr ht : |t|<R)
      rw [hqv _ hx,hm hx]
    exact ⟨hi.congr he',by rwa [← integral_congr_ae he',← hmass]⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
