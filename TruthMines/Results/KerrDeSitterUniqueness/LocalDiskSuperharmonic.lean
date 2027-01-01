/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskLogJensen
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! # Small-mass estimates for actual superharmonic functions on disks

The measure in Jensen is the actual nonnegative source -ΔQ on the larger
disk. The mean bound is supplied by the Green formula. The result includes
volume and straight-line trace exponential estimates and a local lower
bound, as used for the conformal potential in the compactness argument. -/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

theorem surfaceMass_eq_two_pi : surfaceMass = 2 * Real.pi := by
  unfold surfaceMass
  rw [Measure.toSphere_real_apply_univ, show Module.finrank ℝ Plane = 2 by simp, Nat.cast_ofNat]
  rw [measureReal_def, InnerProductSpace.volume_ball_of_dim_even (k:=1)
    (show Module.finrank ℝ Plane = 2*1 by simp)]
  simp [Real.pi_nonneg]

def diskSourceMeasure (f : Plane → ℝ) (c : Plane) (R : ℝ) : Measure Plane :=
  (volume.restrict (ball c R)).withDensity (fun y => ENNReal.ofReal (f y))

theorem continuous_integrableOn_ball {f : Plane → ℝ} (hf : Continuous f) (c : Plane) (R : ℝ) :
    IntegrableOn f (ball c R) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall c R)).mono_set ball_subset_closedBall

theorem diskSourceMeasure_finite {f : Plane → ℝ} (hf : Continuous f) (c : Plane) (R : ℝ) :
    IsFiniteMeasure (diskSourceMeasure f c R) :=
  isFiniteMeasure_withDensity_ofReal (continuous_integrableOn_ball hf c R).hasFiniteIntegral

theorem diskSourceMeasure_ae_ball (f : Plane → ℝ) (c : Plane) (R : ℝ) :
    ∀ᵐ x ∂diskSourceMeasure f c R, x ∈ ball c R :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)

theorem integral_diskSourceMeasure {f : Plane → ℝ} (hf : Continuous f)
    (hpos : ∀ y, 0 ≤ f y) (c : Plane) (R : ℝ) (g : Plane → ℝ) :
    (∫ y, g y ∂diskSourceMeasure f c R) = ∫ y in ball c R, f y*g y := by
  unfold diskSourceMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (hf.measurable.ennreal_ofReal) (by simp)]
  simp [ENNReal.toReal_ofReal,hpos,smul_eq_mul]

theorem diskSourceMeasure_mass {f : Plane → ℝ} (hf : Continuous f)
    (hpos : ∀ y, 0 ≤ f y) (c : Plane) (R : ℝ) :
    (diskSourceMeasure f c R).real univ = ∫ y in ball c R, f y := by
  have h := integral_diskSourceMeasure hf hpos c R (fun _ => 1)
  simpa using h

theorem integrable_diskSourceMeasure {f : Plane → ℝ} (hf : Continuous f)
    (hpos : ∀ y, 0 ≤ f y) {c : Plane} {R : ℝ} {g : Plane → ℝ}
    (hg : IntegrableOn g (ball c R)) :
    Integrable g (diskSourceMeasure f c R) := by
  unfold diskSourceMeasure
  rw [integrable_withDensity_iff_integrable_smul' hf.measurable.ennreal_ofReal (by simp)]
  simp only [ENNReal.toReal_ofReal (hpos _),smul_eq_mul]
  obtain ⟨C,hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hf.continuousOn
  refine (hg.norm.const_mul (max C 0)).mono' (hf.measurable.aestronglyMeasurable.mul hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right ((hC x (ball_subset_closedBall hx)).trans (le_max_left _ _)) (norm_nonneg _)

def positiveLaplacianSource (q : Plane → ℝ) (x : Plane) : ℝ :=
  max 0 (-Laplacian.laplacian q x)

theorem positiveLaplacianSource_continuous {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q) :
    Continuous (positiveLaplacianSource q) :=
  continuous_const.max (laplacian_continuous hq).neg

theorem positiveLaplacianSource_nonneg (q : Plane → ℝ) (x : Plane) :
    0 ≤ positiveLaplacianSource q x := le_max_left _ _

def localMeanBound (q : Plane → ℝ) (c : Plane) (R : ℝ) : ℝ :=
  (8 / R^2 * ∫ y in ball c R, |q y|) / surfaceMass

theorem logKernelMajorant_ge_one {D : ℝ} (hD : 0 ≤ D) (x : Plane) :
    1 ≤ logKernelMajorant D x := by
  unfold logKernelMajorant
  exact le_add_of_nonneg_right (mul_nonneg (Real.rpow_nonneg hD _) (Real.rpow_nonneg (norm_nonneg _) _))

theorem ball_half_subset {R : ℝ} (_hR : 0 < R) {c x : Plane} (hx : x ∈ ball c (R/2)) :
    ball x (R/2) ⊆ ball c R := by
  intro y hy
  rw [mem_ball] at *
  linarith [dist_triangle y x c]

theorem ball_subset_large_center {R : ℝ} (hR : 0 < R) {c x : Plane} (hx : x ∈ ball c (R/2)) :
    ball c R ⊆ ball x (2*R) := by
  intro y hy
  rw [mem_ball] at *
  linarith [dist_triangle y c x,dist_comm c x]

theorem logKernelMajorant_even (D : ℝ) (x : Plane) :
    logKernelMajorant D (-x) = logKernelMajorant D x := by simp [logKernelMajorant]

theorem diskLog_translate_mul_integrable {f : Plane → ℝ} (hf : Continuous f)
    {x : Plane} {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun y => f y * diskLog r (y-x)) (ball x r) := by
  have hf' : Continuous (fun y => f (y+x)) := hf.comp (continuous_id.add continuous_const)
  have h := integrableOn_ball_translate (z:=x) (continuous_mul_diskLog_integrableOn hr hf')
  simpa using h

/-- Pointwise Green upper/lower estimates on the inner disk with a
nonnegative source and an L¹ bound on the outer disk. -/
theorem superharmonic_pointwise_bounds {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    {R : ℝ} (hR : 0 < R) (c : Plane) (hneg : ∀ x ∈ ball c R, Laplacian.laplacian q x ≤ 0)
    {x : Plane} (hx : x ∈ ball c (R/2)) :
    -localMeanBound q c R ≤ q x ∧
      q x ≤ localMeanBound q c R +
        (∫ y, diskLog (2*R) (y-x) ∂diskSourceMeasure (positiveLaplacianSource q) c R) /
          surfaceMass := by
  have hr : 0 < R/2 := by positivity
  have hsub := ball_half_subset hR hx
  have hsub' := ball_subset_large_center hR hx
  have hi := continuous_integrableOn_ball hq.continuous.abs c R
  have hmean := setIntegral_mono_set hi
    (Filter.Eventually.of_forall fun _ => abs_nonneg _) (Filter.Eventually.of_forall hsub)
  have hcoef : 2 / (R/2)^2 = 8/R^2 := by ring
  have hs := mul_le_mul_of_nonneg_left hmean (show 0 ≤ 8/R^2 by positivity)
  have hl := green_lower_mean_bound hr (by linarith : R/2<R) hq.contDiffOn
    (fun y hy => hneg y (hsub hy))
  rw [hcoef] at hl
  have hf := positiveLaplacianSource_continuous hq
  have hp := positiveLaplacianSource_nonneg q
  have habs := green_abs_mean_bound hr (by linarith : R/2<R) hq.contDiffOn (z:=x)
  rw [hcoef] at habs
  have hsrc : (∫ y in ball x (R/2), |Laplacian.laplacian q y| *diskLog (R/2) (y-x)) ≤
      ∫ y in ball c R, positiveLaplacianSource q y * diskLog (2*R) (y-x) := by
    have hi' := (diskLog_translate_mul_integrable hf (x:=x) (r:=2*R) (by positivity)).mono_set hsub'
    calc
      _ ≤ ∫ y in ball x (R/2), positiveLaplacianSource q y * diskLog (2*R) (y-x) := by
        apply setIntegral_mono_on
          (diskLog_translate_mul_integrable (laplacian_continuous hq).abs hr)
          (hi'.mono_set hsub) measurableSet_ball
        intro y hy
        have hn := hneg y (hsub hy)
        have hmem : y-x ∈ ball (0:Plane) (R/2) := by simpa [mem_ball,dist_eq_norm] using hy
        rw [show |Laplacian.laplacian q y| = positiveLaplacianSource q y by
          simp [positiveLaplacianSource,abs_of_nonpos hn,max_eq_right (neg_nonneg.mpr hn)]]
        exact mul_le_mul_of_nonneg_left (by
          by_cases hz : y-x=0
          · simp [diskLog,hz]
          · have hn' := norm_pos_iff.mpr hz
            exact Real.log_le_log (div_pos hr hn')
              (div_le_div_of_nonneg_right (by linarith) hn'.le)) (hp y)
      _ ≤ _ := setIntegral_mono_set hi'
        (by filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
            exact mul_nonneg (hp y) (diskLog_nonneg (by positivity) (by
              simpa [mem_ball,dist_eq_norm] using hsub' hy)))
        (Filter.Eventually.of_forall hsub)
  rw [← integral_diskSourceMeasure hf hp] at hsrc
  unfold localMeanBound
  constructor
  · have h := (div_le_iff₀ surfaceMass_pos).2 (by linarith [hl,hs] :
      -(8/R^2 * ∫ y in ball c R, |q y|) ≤ q x * surfaceMass)
    simpa [neg_div] using h
  · have h := (le_div_iff₀ surfaceMass_pos).2 (by
      nlinarith only [habs,hs,hsrc, mul_le_mul_of_nonneg_left (le_abs_self (q x)) surfaceMass_pos.le] :
      q x * surfaceMass ≤ 8/R^2*(∫ y in ball c R, |q y|) +
        ∫ y, diskLog (2*R) (y-x) ∂diskSourceMeasure (positiveLaplacianSource q) c R)
    simpa [add_div] using h

/-- The actual source measure, Green bound and Jensen estimate, specialized
to any spatial evaluation whose samples stay in the inner disk. -/
theorem superharmonic_exp_bound_with_map {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (c : Plane)
    (hneg : ∀ x ∈ ball c R, Laplacian.laplacian q x ≤ 0)
    (hsmall : s*(∫ x in ball c R, -Laplacian.laplacian q x) ≤ surfaceMass/2)
    (z : α → Plane) (hz : Measurable z) (hInner : ∀ᵐ t ∂μ, z t ∈ ball c (R/2))
    (C : ℝ)
    (hkernel : ∀ y ∈ ball c R, Integrable (fun t => logKernelMajorant (2*R) (y-z t)) μ ∧
      (∫ t, logKernelMajorant (2*R) (y-z t) ∂μ) ≤ C) :
    Integrable (fun t => Real.exp (s*q (z t))) μ ∧
    (∫ t, Real.exp (s*q (z t)) ∂μ) ≤ Real.exp (s*localMeanBound q c R)*C := by
  let f := positiveLaplacianSource q
  let ν := diskSourceMeasure f c R
  have hf := positiveLaplacianSource_continuous hq
  have hp := positiveLaplacianSource_nonneg q
  let : IsFiniteMeasure ν := diskSourceMeasure_finite hf c R
  have hmass : ν.real univ = ∫ x in ball c R, -Laplacian.laplacian q x := by
    rw [diskSourceMeasure_mass hf hp]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact max_eq_right (neg_nonneg.mpr (hneg x hx))
  have hsmall' : s * ν.real univ ≤ surfaceMass/2 := by simpa [hmass] using hsmall
  have hν : ∀ᵐ y ∂ν, y ∈ ball c R := diskSourceMeasure_ae_ball f c R
  have hD : 0 < 2*R := by positivity
  have hμmass : μ.real univ ≤ C := by
    obtain ⟨hi,hle⟩ := hkernel c (mem_ball_self hR)
    have h := integral_mono_ae (integrable_const (1:ℝ)) hi
      (Filter.Eventually.of_forall fun t => logKernelMajorant_ge_one hD.le (c-z t))
    simpa using h.trans hle
  exact exponential_integral_of_log_bound μ ν hD hs
    ((ENNReal.toReal_nonneg : 0 ≤ μ.real univ).trans hμmass) hsmall' z hz (fun t => q (z t))
    (hq.continuous.measurable.comp hz) hμmass
    (by
      filter_upwards [hInner] with t ht
      refine ⟨?_,(superharmonic_pointwise_bounds hq hR c hneg ht).2⟩
      filter_upwards [hν] with y hy
      have h := ball_subset_large_center hR ht hy
      simpa [mem_ball,dist_eq_norm] using h)
    (hν.mono fun y hy => hkernel y hy)

def diskExpAreaConstant (R : ℝ) : ℝ :=
  ∫ x in ball (0:Plane) (2*R), logKernelMajorant (2*R) x

def diskExpLineConstant (R : ℝ) : ℝ :=
  2*R + (2*R)^(1/2:ℝ)*(∫ t in ball (0:ℝ) (2*R), |t|^(-(1/2:ℝ)))

theorem superharmonic_exp_area_global {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (c : Plane)
    (hneg : ∀ x ∈ ball c R, Laplacian.laplacian q x ≤ 0)
    (hsmall : s*(∫ x in ball c R, -Laplacian.laplacian q x) ≤ surfaceMass/2) :
    IntegrableOn (fun x => Real.exp (s*q x)) (ball c (R/2)) ∧
    (∫ x in ball c (R/2), Real.exp (s*q x)) ≤
      Real.exp (s*localMeanBound q c R)*diskExpAreaConstant R := by
  let : IsFiniteMeasure ((volume : Measure Plane).restrict (ball c (R/2))) :=
    isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  refine superharmonic_exp_bound_with_map (volume.restrict (ball c (R/2)))
    hq hR hs c hneg hsmall id measurable_id (ae_restrict_mem measurableSet_ball) _ ?_
  intro y hy
  have hsub : ball c (R/2) ⊆ ball y (2*R) := by
    intro x hx
    rw [mem_ball] at *
    linarith [dist_triangle x c y,dist_comm c y]
  have h := logKernelMajorant_area (by positivity : 0 < 2*R) c y hsub
  change IntegrableOn (fun t : Plane => logKernelMajorant (2*R) (y-t)) (ball c (R/2)) ∧
    (∫ t in ball c (R/2), logKernelMajorant (2*R) (y-t)) ≤ diskExpAreaConstant R
  have he : (fun t : Plane => logKernelMajorant (2*R) (y-t)) =
      fun t => logKernelMajorant (2*R) (t-y) := by
    funext t
    rw [show y-t = -(t-y) by simp,logKernelMajorant_even]
  rw [he]
  exact h

theorem superharmonic_exp_line_global {q : Plane → ℝ} (hq : ContDiff ℝ ∞ q)
    {R s : ℝ} (hR : 0 < R) (hs : 0 ≤ s) (c e : Plane) (he : ‖e‖=1)
    (hneg : ∀ x ∈ ball c R, Laplacian.laplacian q x ≤ 0)
    (hsmall : s*(∫ x in ball c R, -Laplacian.laplacian q x) ≤ surfaceMass/2) :
    IntegrableOn (fun t : ℝ => Real.exp (s*q (c+t • e))) (Ioo (-R/2) (R/2)) ∧
    (∫ t in Ioo (-R/2) (R/2), Real.exp (s*q (c+t • e))) ≤
      Real.exp (s*localMeanBound q c R)*diskExpLineConstant R := by
  refine superharmonic_exp_bound_with_map (volume.restrict (Ioo (-R/2) (R/2)))
    hq hR hs c hneg hsmall (fun t : ℝ => c+t • e) (by fun_prop) ?_ _ ?_
  · filter_upwards [ae_restrict_mem (μ:=(volume:Measure ℝ)) measurableSet_Ioo] with t ht
    simpa [mem_ball,dist_eq_norm,norm_smul,Real.norm_eq_abs,he] using
      (abs_lt.mpr ⟨by simpa [neg_div] using ht.1,ht.2⟩ : |t| < R/2)
  · intro y hy
    obtain ⟨hi,hle⟩ := logKernelMajorant_line (by positivity : 0 < 2*R) hR c y e he (ball_subset_closedBall hy)
    have hsub : Ioo (-R/2) (R/2) ⊆ Ioo (-R) R := by
      intro t ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    have heq : (fun t : ℝ => logKernelMajorant (2*R) (y-(c+t • e))) =
        fun t => logKernelMajorant (2*R) (c+t • e-y) := by
      funext t
      rw [show y-(c+t • e) = -(c+t • e-y) by abel,logKernelMajorant_even]
    rw [heq]
    refine ⟨hi.mono_set hsub,(setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall hsub)).trans hle⟩
    exact Filter.Eventually.of_forall fun t => logKernelMajorant_nonneg (by positivity) _

/-- The local volume/line exponential integrability and the local lower
bound for a genuinely smooth superharmonic solution. Only smoothness on a
slightly larger disk, its actual L¹ norm and its actual Laplacian mass are
used. In particular no bound on pointwise values or on the derivative of
the source is required. -/
theorem superharmonic_local_exponential_bounds {q : Plane → ℝ} {R S s : ℝ}
    (hR : 0 < R) (hRS : R < S) (hs : 0 ≤ s) (c : Plane) (hq : ContDiffOn ℝ ∞ q (ball c S))
    (hneg : ∀ x ∈ ball c R, Laplacian.laplacian q x ≤ 0)
    (hsmall : s*(∫ x in ball c R, -Laplacian.laplacian q x) ≤ surfaceMass/2) :
    (∀ x ∈ ball c (R/2), -localMeanBound q c R ≤ q x) ∧
    (IntegrableOn (fun x => Real.exp (s*q x)) (ball c (R/2)) ∧
      (∫ x in ball c (R/2), Real.exp (s*q x)) ≤
        Real.exp (s*localMeanBound q c R)*diskExpAreaConstant R) ∧
    (∀ e : Plane, ‖e‖=1 →
      IntegrableOn (fun t : ℝ => Real.exp (s*q (c+t • e))) (Ioo (-R/2) (R/2)) ∧
      (∫ t in Ioo (-R/2) (R/2), Real.exp (s*q (c+t • e))) ≤
        Real.exp (s*localMeanBound q c R)*diskExpLineConstant R) := by
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension hR hRS hq
  have hvneg : ∀ x ∈ ball c R, Laplacian.laplacian v x ≤ 0 := fun x hx => hlap hx ▸ hneg x hx
  have hvsmall : s*(∫ x in ball c R, -Laplacian.laplacian v x) ≤ surfaceMass/2 := by
    rw [show (∫ x in ball c R, -Laplacian.laplacian v x) = ∫ x in ball c R, -Laplacian.laplacian q x by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      exact congrArg Neg.neg (hlap hx)]
    exact hsmall
  have hmean : localMeanBound v c R = localMeanBound q c R := by
    unfold localMeanBound
    congr 2
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact congrArg abs (he (ball_subset_closedBall hx))
  have hvEq (x : Plane) (hx : x ∈ ball c (R/2)) : v x = q x :=
    he (ball_subset_closedBall (ball_subset_ball (by linarith : R/2≤R) hx))
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [← hmean,← hvEq x hx]
    exact (superharmonic_pointwise_bounds hv hR c hvneg hx).1
  · obtain ⟨hi,hle⟩ := superharmonic_exp_area_global hv hR hs c hvneg hvsmall
    have heq : (fun x => Real.exp (s*v x)) =ᵐ[volume.restrict (ball c (R/2))]
      fun x => Real.exp (s*q x) := by
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [hvEq x hx]
    exact ⟨hi.congr heq,by rw [← integral_congr_ae heq,← hmean]; exact hle⟩
  · intro e hE
    obtain ⟨hi,hle⟩ := superharmonic_exp_line_global hv hR hs c e hE hvneg hvsmall
    have heq : (fun t : ℝ => Real.exp (s*v (c+t • e))) =ᵐ[volume.restrict (Ioo (-R/2) (R/2))]
      fun t => Real.exp (s*q (c+t • e)) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hvEq]
      simpa [mem_ball,dist_eq_norm,norm_smul,Real.norm_eq_abs,hE] using
        (abs_lt.mpr ⟨by simpa [neg_div] using ht.1,ht.2⟩ : |t| < R/2)
    exact ⟨hi.congr heq,by rw [← integral_congr_ae heq,← hmean]; exact hle⟩

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
