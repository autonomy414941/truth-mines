/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskPoissonGradient

/-! # Positive solutions: actual superharmonic disk mean and local absorption

The signed Green identity bounds every circular mean of a superharmonic
function by its center value. Polar integration yields its disk mean.
The actual small-potential estimate then turns positivity into local
pointwise control by the center value.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric
open scoped Topology ContDiff ENNReal NNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.MeasureTheory.SphereMeasure
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

private theorem superharmonic_disk_mean_origin {u : Plane→ℝ}
    (hu : ContDiff ℝ ∞ u) {r : ℝ} (hr : 0<r)
    (hneg : ∀ x∈ball (0:Plane) r, Laplacian.laplacian u x≤0) :
    (∫ x in ball (0:Plane) r, u x) ≤ (surfaceMass/2)*r^2*u 0 := by
  have hpt (t : ℝ) (ht : t∈Ioo 0 r) :
      sphereIntegral u t ≤ surfaceMass*u 0 := by
    have he := sphereIntegral_sub_center_eq_log hu ht.1
    have hs : (∫ x in ball (0:Plane) t,
        Laplacian.laplacian u x*diskLog t x)≤0 := by
      apply setIntegral_nonpos measurableSet_ball
      intro x hx
      exact mul_nonpos_of_nonpos_of_nonneg
        (hneg x (ball_subset_ball ht.2.le hx)) (diskLog_nonneg ht.1 hx)
    linarith
  have hc := continuous_sphereIntegral hu.continuous
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hr.le
    ((continuous_id.mul hc).intervalIntegrable 0 r)
    ((continuous_id.mul continuous_const).intervalIntegrable 0 r)
    (fun t ht => mul_le_mul_of_nonneg_left (hpt t ht) ht.1.le)
  change (∫ t in 0..r, t*sphereIntegral u t) ≤
    (∫ t in 0..r, t*(surfaceMass*u 0)) at hle
  have hball := integral_ball_eq_interval (n:=2) (by decide) hu.continuous hr.le
  change (∫ x in ball (0:Plane) r, u x) =
    ∫ t in 0..r, sphereSurfaceIntegral u t at hball
  simp only [sphereSurfaceIntegral,Nat.reduceSubDiff,pow_one] at hball
  rw [← hball,intervalIntegral.integral_mul_const] at hle
  have hlin : (∫ t in (0:ℝ)..r, t)=r^2/2 := by simp
  rw [hlin] at hle
  convert hle using 1 <;> ring

/-- The actual normalized disk mean of a locally smooth superharmonic
function is at most the center value. -/
theorem superharmonic_disk_mean_le_center {u : Plane→ℝ} {z : Plane} {r R : ℝ}
    (hr : 0<r) (hrR : r<R) (hu : ContDiffOn ℝ ∞ u (ball z R))
    (hneg : ∀ x∈ball z r, Laplacian.laplacian u x≤0) :
    (∫ x in ball z r, u x) ≤ (surfaceMass/2)*r^2*u z := by
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension hr hrR hu
  let w (x : Plane) := v (x+z)
  have hw : ContDiff ℝ ∞ w := hv.comp (contDiff_id.add contDiff_const)
  have hn (x : Plane) (hx : x∈ball (0:Plane) r) :
      Laplacian.laplacian w x≤0 := by
    rw [show Laplacian.laplacian w x=Laplacian.laplacian v (x+z) from
      laplacian_translate v z x]
    have hx' : x+z∈ball z r := by simpa [mem_ball,dist_eq_norm] using hx
    rw [hlap hx']
    exact hneg _ hx'
  have H := superharmonic_disk_mean_origin hw hr hn
  have h0 : w 0=u z := by simpa [w] using he (mem_closedBall_self hr.le)
  have hi : (∫ x in ball (0:Plane) r, w x) = ∫ x in ball z r, u x := by
    change (∫ x in ball (0:Plane) r, v (x+z)) = _
    rw [integral_ball_translate v]
    exact setIntegral_congr_fun measurableSet_ball (fun _ hx=>he (ball_subset_closedBall hx))
  rwa [h0,hi] at H

/-- A scale-independent center comparison for positive solutions on a
small disk, using the literal L²-smallness threshold of Green absorption. -/
theorem positive_potential_inner_bound {u V : Plane→ℝ} {c : Plane} {r R : ℝ}
    (hr : 0<r) (hrR : r<R)
    (hu : ContDiffOn ℝ ∞ u (ball c R)) (hV : ContDiffOn ℝ ∞ V (ball c R))
    (hpos : ∀ x∈ball c r, 0<u x ∧ 0≤V x)
    (hEq : ∀ x∈ball c r, Laplacian.laplacian u x=-(V x*u x))
    (hsmall : 8*Real.sqrt surfaceMass*r*Real.sqrt (∫ x in ball c r, V x^2)≤surfaceMass) :
    ∀ x∈closedBall c (r/2), |u x|≤32*u c := by
  have H := small_potential_interior_bound hr hrR c hu hV hEq hsmall
  have hm := superharmonic_disk_mean_le_center hr hrR hu (fun x hx=>by
    rw [hEq x hx]; exact neg_nonpos.mpr (mul_nonneg (hpos x hx).2 (hpos x hx).1.le))
  have hi : (∫ x in ball c r, |u x|)=(∫ x in ball c r, u x) :=
    setIntegral_congr_fun measurableSet_ball (fun x hx=>abs_of_pos (hpos x hx).1)
  intro x hx
  calc
    |u x| ≤ 64/(surfaceMass*r^2)*∫ y in ball c r, |u y| := H x hx
    _ ≤ 64/(surfaceMass*r^2)*((surfaceMass/2)*r^2*u c) := by
      rw [hi]
      exact mul_le_mul_of_nonneg_left hm (div_nonneg (by norm_num) (mul_nonneg surfaceMass_pos.le (sq_nonneg r)))
    _ = 32*u c := by field_simp [surfaceMass_pos.ne',hr.ne']; ring

/-- A uniform small radius exists for every bounded nonnegative potential;
the bound uses the actual Lebesgue area of a planar ball. -/
theorem bounded_potential_smallness {V : Plane→ℝ} {c : Plane} {r R M : ℝ}
    (hr : 0<r) (hrR : r<R) (hr1 : r≤1) (hscale : 8*r*M≤1)
    (hM : 0≤M) (hV : ContDiffOn ℝ ∞ V (ball c R))
    (hbound : ∀ x∈ball c r, |V x|≤M) :
    8*Real.sqrt surfaceMass*r*Real.sqrt (∫ x in ball c r, V x^2)≤surfaceMass := by
  have hi : IntegrableOn (fun x=>V x^2) (ball c r) :=
    ((hV.continuousOn.mono (closedBall_subset_ball hrR)).pow 2
      |>.integrableOn_compact (isCompact_closedBall c r)).mono_set ball_subset_closedBall
  have hm : (∫ x in ball c r, V x^2)≤(surfaceMass/2)*r^2*M^2 := by
    calc
      _ ≤ ∫ x in ball c r, M^2 :=
        setIntegral_mono_on hi (integrableOn_const (by finiteness)) measurableSet_ball
          (fun x hx=>by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (V x)) (hbound x hx) 2)
      _ = _ := by rw [setIntegral_const,diskVolume_real c hr.le,smul_eq_mul]
  have hs := Real.sqrt_nonneg surfaceMass
  have hs2 := Real.sq_sqrt surfaceMass_pos.le
  have hm' : (∫ x in ball c r, V x^2)≤(Real.sqrt surfaceMass*r*M)^2 := by
    calc
      _ ≤ (surfaceMass/2)*r^2*M^2 := hm
      _ ≤ surfaceMass*r^2*M^2 := by
        gcongr
        linarith [surfaceMass_pos]
      _ = _ := by rw [mul_pow,mul_pow,hs2]
  have hroot : Real.sqrt (∫ x in ball c r, V x^2)≤Real.sqrt surfaceMass*r*M :=
    (Real.sqrt_le_sqrt hm').trans_eq (Real.sqrt_sq (by positivity))
  calc
    _ ≤ 8*Real.sqrt surfaceMass*r*(Real.sqrt surfaceMass*r*M) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)
    _ = surfaceMass*(8*r*M)*r := by
      rw [show 8*Real.sqrt surfaceMass*r*(Real.sqrt surfaceMass*r*M)=
        (Real.sqrt surfaceMass)^2*(8*r*M)*r by ring,hs2]
    _ ≤ surfaceMass*1*1 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hscale surfaceMass_pos.le) hr1 hr.le (by simp [surfaceMass_pos.le])
    _ = surfaceMass := by ring

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
