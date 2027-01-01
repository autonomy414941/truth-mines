/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGreenIdentity

/-! # Local disk bounds from the planar Green formula

These estimates use the true Laplacian and the positive logarithmic
potential. Only the source and function on the indicated disk enter the
bound. The local extension is by a smooth bump, not an assertion about the
solution outside its domain.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure

private theorem diskLog_mono {r R : ℝ} (hr : 0 < r) (h : r ≤ R) {x : Plane} :
    diskLog r x ≤ diskLog R x := by
  by_cases hx : x=0
  · simp [diskLog,hx]
  exact Real.log_le_log (div_pos hr (norm_pos_iff.mpr hx))
    (div_le_div_of_nonneg_right h (norm_nonneg _))

theorem diskLog_integral_abs_le {f : Plane → ℝ} (hf : Continuous f)
    {r R : ℝ} (hr : 0 < r) (h : r ≤ R) :
    |∫ x in ball (0:Plane) r, f x * diskLog r x| ≤
      ∫ x in ball (0:Plane) R, |f x| * diskLog R x := by
  calc
    _ ≤ ∫ x in ball (0:Plane) r, |f x| * diskLog r x := by
      have hi := norm_integral_le_integral_norm (μ:=volume.restrict (ball (0:Plane) r))
        (fun x => f x * diskLog r x)
      rw [Real.norm_eq_abs] at hi
      apply hi.trans_eq
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      simp [Real.norm_eq_abs,abs_of_nonneg (diskLog_nonneg hr hx)]
    _ ≤ ∫ x in ball (0:Plane) r, |f x| * diskLog R x := by
      apply setIntegral_mono_on
        (continuous_mul_diskLog_integrableOn hr hf.abs)
        ((continuous_mul_diskLog_integrableOn (hr.trans_le h) hf.abs).mono_set (ball_subset_ball h))
        measurableSet_ball
      intro x _
      exact mul_le_mul_of_nonneg_left (diskLog_mono hr h) (abs_nonneg _)
    _ ≤ _ := by
      apply setIntegral_mono_set (continuous_mul_diskLog_integrableOn (hr.trans_le h) hf.abs)
      · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
        exact mul_nonneg (abs_nonneg _) (diskLog_nonneg (hr.trans_le h) hx)
      · exact Filter.Eventually.of_forall (ball_subset_ball h)

theorem abs_sphereIntegral_le (u : Plane → ℝ) (r : ℝ) :
    |sphereIntegral u r| ≤ sphereIntegral (fun x => |u x|) r := by
  simpa [sphereIntegral,Real.norm_eq_abs] using
    norm_integral_le_integral_norm (μ:=surfaceMeasure 2) (fun w : UnitSphere 2 => u (r • (w:Plane)))

private theorem integral_linear_const (R c : ℝ) :
    (∫ t in 0..R, t*c) = R^2/2*c := by
  rw [intervalIntegral.integral_mul_const]
  congr 1
  simp

/-- The center estimate with the actual positive logarithmic potential of
the absolute Laplacian, for every smooth function, including signed ones. -/
theorem green_abs_mean_bound_origin {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {R : ℝ} (hR : 0 < R) :
    surfaceMass * |u 0| ≤
      2 / R^2 * (∫ x in ball (0:Plane) R, |u x|) +
      ∫ x in ball (0:Plane) R, |Laplacian.laplacian u x| * diskLog R x := by
  let H := ∫ x in ball (0:Plane) R, |Laplacian.laplacian u x| * diskLog R x
  have hpt (t : ℝ) (ht : t ∈ Ioo 0 R) :
      surfaceMass * |u 0| ≤ sphereIntegral (fun x => |u x|) t + H := by
    have he := sphereIntegral_sub_center_eq_log hu ht.1
    calc
      _ = |surfaceMass * u 0| := by rw [abs_mul,abs_of_pos surfaceMass_pos]
      _ = |sphereIntegral u t - ∫ x in ball (0:Plane) t,
          Laplacian.laplacian u x * diskLog t x| := by congr 1; linarith
      _ ≤ |sphereIntegral u t| + |∫ x in ball (0:Plane) t,
          Laplacian.laplacian u x * diskLog t x| := by simpa [sub_eq_add_neg] using abs_add_le (sphereIntegral u t) (-(∫ x in ball (0:Plane) t, Laplacian.laplacian u x * diskLog t x))
      _ ≤ _ := add_le_add (abs_sphereIntegral_le u t)
        (diskLog_integral_abs_le (laplacian_continuous hu) ht.1 ht.2.le)
  have hc := continuous_sphereIntegral hu.continuous.abs
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hR.le
    ((continuous_id.mul continuous_const).intervalIntegrable 0 R)
    ((continuous_id.mul (hc.add continuous_const)).intervalIntegrable 0 R)
    (fun t ht => mul_le_mul_of_nonneg_left (hpt t ht) ht.1.le)
  change (∫ t in 0..R, t*(surfaceMass * |u 0|)) ≤
      (∫ t in 0..R, t*(sphereIntegral (fun x => |u x|) t + H)) at hle
  rw [integral_linear_const] at hle
  simp_rw [mul_add] at hle
  have hi₁ : IntervalIntegrable (fun t => t*sphereIntegral (fun x => |u x|) t) volume 0 R :=
    (continuous_id.mul hc).intervalIntegrable 0 R
  have hi₂ : IntervalIntegrable (fun t => t*H) volume 0 R :=
    (continuous_id.mul continuous_const).intervalIntegrable 0 R
  rw [intervalIntegral.integral_add hi₁ hi₂, integral_linear_const] at hle
  have hball := integral_ball_eq_interval (n:=2) (by decide) hu.continuous.abs hR.le
  change (∫ x in ball (0:Plane) R, |u x|) =
    ∫ t in 0..R, sphereSurfaceIntegral (fun x => |u x|) t at hball
  simp only [sphereSurfaceIntegral,Nat.reduceSubDiff,pow_one] at hball
  rw [← hball] at hle
  have hR2 : 0 < R^2/2 := by positivity
  have hle' : surfaceMass * |u 0| ≤
      ((∫ x in ball (0:Plane) R, |u x|) + (R^2/2)*H) / (R^2/2) := by
    apply (le_div_iff₀ hR2).2
    simpa [mul_comm] using hle
  rw [add_div, mul_div_cancel_left₀ H hR2.ne'] at hle'
  convert hle' using 1; ring

/-- A nonpositive Laplacian gives a lower bound by the local absolute mean.
This does not require any bound on the source. -/
theorem green_lower_mean_bound_origin {u : Plane → ℝ} (hu : ContDiff ℝ ∞ u)
    {R : ℝ} (hR : 0 < R)
    (hneg : ∀ x ∈ ball (0:Plane) R, Laplacian.laplacian u x ≤ 0) :
    -(2 / R^2 * (∫ x in ball (0:Plane) R, |u x|)) ≤ surfaceMass * u 0 := by
  have hpt (t : ℝ) (ht : t ∈ Ioo 0 R) :
      - (sphereIntegral (fun x => |u x|) t) ≤ surfaceMass * u 0 := by
    have he := sphereIntegral_sub_center_eq_log hu ht.1
    have hsrc : (∫ x in ball (0:Plane) t,
        Laplacian.laplacian u x * diskLog t x) ≤ 0 := by
      apply setIntegral_nonpos measurableSet_ball
      intro x hx
      exact mul_nonpos_of_nonpos_of_nonneg
        (hneg x (ball_subset_ball ht.2.le hx)) (diskLog_nonneg ht.1 hx)
    have h := abs_sphereIntegral_le u t
    linarith [neg_abs_le (sphereIntegral u t)]
  have hc := continuous_sphereIntegral hu.continuous.abs
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hR.le
    ((continuous_id.mul hc.neg).intervalIntegrable 0 R)
    ((continuous_id.mul continuous_const).intervalIntegrable 0 R)
    (fun t ht => mul_le_mul_of_nonneg_left (hpt t ht) ht.1.le)
  change (∫ t in 0..R, t*(- sphereIntegral (fun x => |u x|) t)) ≤
      (∫ t in 0..R, t*(surfaceMass * u 0)) at hle
  rw [integral_linear_const] at hle
  simp_rw [mul_neg] at hle
  rw [intervalIntegral.integral_neg] at hle
  have hball := integral_ball_eq_interval (n:=2) (by decide) hu.continuous.abs hR.le
  change (∫ x in ball (0:Plane) R, |u x|) =
    ∫ t in 0..R, sphereSurfaceIntegral (fun x => |u x|) t at hball
  simp only [sphereSurfaceIntegral,Nat.reduceSubDiff,pow_one] at hball
  rw [← hball] at hle
  have hpos : 0 < R^2/2 := by positivity
  have h := (div_le_iff₀ hpos).2 (by simpa [mul_comm] using hle :
    -(∫ x in ball (0:Plane) R, |u x|) ≤ surfaceMass * u 0 * (R^2/2))
  convert h using 1; ring

theorem laplacian_translate (u : Plane → ℝ) (z x : Plane) :
    Laplacian.laplacian (fun y => u (y+z)) x = Laplacian.laplacian u (x+z) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 2) ℝ), iteratedFDeriv_comp_add_right]

theorem integral_ball_translate (f : Plane → ℝ) (z : Plane) (R : ℝ) :
    (∫ x in ball (0:Plane) R, f (x+z)) = ∫ x in ball z R, f x := by
  have h := (measurePreserving_add_right (volume : Measure Plane) z).integral_comp
    (Homeomorph.addRight z).measurableEmbedding ((ball z R).indicator f)
  rw [← integral_indicator measurableSet_ball, ← integral_indicator measurableSet_ball]
  convert h using 1
  apply integral_congr_ae
  filter_upwards with x
  simp [indicator, dist_eq_norm]

/-- A smooth extension for a strictly interior disk. -/
theorem exists_smooth_disk_extension {u : Plane → ℝ} {z : Plane} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hu : ContDiffOn ℝ ∞ u (ball z R)) :
    ∃ v : Plane → ℝ, ContDiff ℝ ∞ v ∧ EqOn v u (closedBall z r) ∧
      EqOn (Laplacian.laplacian v) (Laplacian.laplacian u) (ball z r) := by
  let χ : ContDiffBump z := ⟨r,(r+R)/2,hr,by linarith⟩
  let v (x : Plane) := χ x * u x
  have he : EqOn v u (closedBall z r) := by
    intro x hx
    simp [v, χ.one_of_mem_closedBall (show x ∈ closedBall z χ.rIn from hx)]
  refine ⟨v,?_,he,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ ball z R
    · exact χ.contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hnot : x ∉ tsupport χ := by
        rw [χ.tsupport_eq]
        exact fun h => hx (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (by dsimp [χ]; linarith)))
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
      have hχ : χ y = 0 := by
        by_contra hn
        exact hy (subset_tsupport (χ : Plane → ℝ) hn)
      simp [v,hχ]
  · intro x hx
    have hev : v =ᶠ[𝓝 x] u := by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact he (ball_subset_closedBall hy)
    have hj := (hev.iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 2) ℝ), hj]

/-- Actual local signed Green estimate, centered at any point in the open
domain. All right-hand-side integrals are on the interior disk itself. -/
theorem green_abs_mean_bound {u : Plane → ℝ} {z : Plane} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hu : ContDiffOn ℝ ∞ u (ball z R)) :
    surfaceMass * |u z| ≤
      2 / r^2 * (∫ x in ball z r, |u x|) +
      ∫ x in ball z r, |Laplacian.laplacian u x| * diskLog r (x-z) := by
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension hr hrR hu
  let w (x : Plane) := v (x+z)
  have hw : ContDiff ℝ ∞ w := hv.comp (contDiff_id.add contDiff_const)
  have hb := green_abs_mean_bound_origin hw hr
  have h0 : w 0 = u z := by
    simpa [w] using he (mem_closedBall_self hr.le)
  rw [h0] at hb
  have h₁ : (∫ x in ball (0:Plane) r, |w x|) = ∫ x in ball z r, |u x| := by
    rw [show (fun x => |w x|) = (fun x => |v (x+z)|) from rfl,
      integral_ball_translate (fun x => |v x|)]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact congrArg abs (he (ball_subset_closedBall hx))
  have h₂ : (∫ x in ball (0:Plane) r, |Laplacian.laplacian w x| *diskLog r x) =
      ∫ x in ball z r, |Laplacian.laplacian u x| *diskLog r (x-z) := by
    simp_rw [show Laplacian.laplacian w = (fun x => Laplacian.laplacian v (x+z))
      from funext (laplacian_translate v z)]
    rw [show (fun x => |Laplacian.laplacian v (x+z)| * diskLog r x) =
      fun x => |Laplacian.laplacian v (x+z)| * diskLog r (x+z-z) by funext x; simp,
      integral_ball_translate (fun x => |Laplacian.laplacian v x| * diskLog r (x-z))]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    change |Laplacian.laplacian v x| * diskLog r (x-z) = _
    rw [hlap hx]
  rw [h₁,h₂] at hb
  exact hb

theorem green_lower_mean_bound {u : Plane → ℝ} {z : Plane} {r R : ℝ}
    (hr : 0 < r) (hrR : r < R) (hu : ContDiffOn ℝ ∞ u (ball z R))
    (hneg : ∀ x ∈ ball z r, Laplacian.laplacian u x ≤ 0) :
    -(2 / r^2 * (∫ x in ball z r, |u x|)) ≤ surfaceMass * u z := by
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension hr hrR hu
  let w (x : Plane) := v (x+z)
  have hw : ContDiff ℝ ∞ w := hv.comp (contDiff_id.add contDiff_const)
  have hneg' (x : Plane) (hx : x ∈ ball (0:Plane) r) : Laplacian.laplacian w x ≤ 0 := by
    rw [show Laplacian.laplacian w x = Laplacian.laplacian v (x+z) from laplacian_translate v z x]
    have hx' : x+z ∈ ball z r := by simpa [mem_ball,dist_eq_norm] using hx
    rw [hlap hx']
    exact hneg _ hx'
  have hb := green_lower_mean_bound_origin hw hr hneg'
  have h0 : w 0 = u z := by simpa [w] using he (mem_closedBall_self hr.le)
  rw [h0] at hb
  have h₁ : (∫ x in ball (0:Plane) r, |w x|) = ∫ x in ball z r, |u x| := by
    rw [show (fun x => |w x|) = (fun x => |v (x+z)|) from rfl,
      integral_ball_translate (fun x => |v x|)]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact congrArg abs (he (ball_subset_closedBall hx))
  rw [h₁] at hb
  exact hb

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
