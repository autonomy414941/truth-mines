/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSuperharmonic

/-! # Logarithmic lower bound from a centered concentration disk

Average the actual Green formula on circles of radius between R and 2R
about the evaluation point. The positive source on a small disk about
the origin gives a lower bound without any weak-measure convergence.
-/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff ENNReal NNReal RealInnerProductSpace
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Core.MeasureTheory.SphereMeasure

private theorem annular_linear_integral (R c : ℝ) :
    (∫ t in R..2*R, t*c) = (3*R^2/2)*c := by
  rw [intervalIntegral.integral_mul_const]
  congr 1
  rw [integral_id]
  ring

/-- A small centered source disk contributes its full mass times the
logarithmic lower bound at every point separated from it. -/
theorem concentration_disk_lower {q : Plane → ℝ} {R r M : ℝ}
    (hR : 0 < R) (hq : ContDiffOn ℝ ∞ q (ball 0 (4*R)))
    (hneg : ∀ x ∈ ball 0 (3*R), Laplacian.laplacian q x ≤ 0)
    (hmean : (∫ x in ball (0:Plane) (3*R), |q x|) ≤ M)
    {z : Plane} (hr : 0 < r) (hzr : r ≤ ‖z‖) (hz : ‖z‖ < R/4) :
    -(M/(3*R^2/2)) + Real.log (R/(2*‖z‖)) *
      (∫ x in ball (0:Plane) r, -Laplacian.laplacian q x) ≤ surfaceMass * q z := by
  have hsub : ball z (3*R) ⊆ ball (0:Plane) (4*R) := by
    intro y hy
    rw [mem_ball,dist_zero_right] at ⊢
    rw [mem_ball] at hy
    linarith [norm_sub_le y z, dist_triangle y z (0:Plane), dist_zero_right y, dist_zero_right z]
  obtain ⟨v,hv,he,hlap⟩ := exists_smooth_disk_extension
    (show 0<2*R by positivity) (show 2*R<3*R by linarith) (hq.mono hsub)
  let w (x : Plane) := v (x+z)
  have hw : ContDiff ℝ ∞ w := hv.comp (contDiff_id.add contDiff_const)
  let ell := Real.log (R/(2*‖z‖))
  let m := ∫ x in ball (0:Plane) r, -Laplacian.laplacian q x
  have hzn : 0 < ‖z‖ := hr.trans_le hzr
  have hell : 0 ≤ ell := Real.log_nonneg ((le_div_iff₀ (by positivity : 0<2*‖z‖)).2 (by linarith))
  have hbig : ball z (2*R) ⊆ ball (0:Plane) (3*R) := by
    intro y hy
    rw [mem_ball,dist_zero_right] at ⊢
    rw [mem_ball] at hy
    linarith [dist_triangle y z (0:Plane), dist_zero_right y, dist_zero_right z]
  have h0 : w 0 = q z := by
    simpa [w] using he (mem_closedBall_self (show 0≤2*R by positivity))
  have hpt (t : ℝ) (ht : t∈Ioo R (2*R)) :
      ell*m - sphereIntegral (fun x => |w x|) t ≤ surfaceMass*q z := by
    have htp : 0<t := hR.trans ht.1
    have hsmall : ball (0:Plane) r ⊆ ball z t := by
      intro y hy
      rw [mem_ball,dist_zero_right] at hy
      rw [mem_ball]
      linarith [dist_triangle y (0:Plane) z,dist_zero_right y,dist_comm (0:Plane) z,dist_zero_right z,ht.1]
    have hnegs (x : Plane) (hx : x∈ball z t) : 0 ≤ -Laplacian.laplacian v x := by
      have hx' := ball_subset_ball ht.2.le hx
      rw [hlap hx']
      exact neg_nonneg.mpr (hneg x (hbig hx'))
    have hi := diskLog_translate_mul_integrable (x:=z) (laplacian_continuous hv).neg htp
    have hsrc : ell*m ≤ ∫ x in ball z t, (-Laplacian.laplacian v x)*diskLog t (x-z) := by
      calc
        ell*m = ∫ x in ball (0:Plane) r, ell*(-Laplacian.laplacian v x) := by
          rw [integral_const_mul]
          congr 1
          apply setIntegral_congr_fun measurableSet_ball
          intro x hx
          exact congrArg Neg.neg (hlap (ball_subset_ball ht.2.le (hsmall hx))).symm
        _ ≤ ∫ x in ball (0:Plane) r, (-Laplacian.laplacian v x)*diskLog t (x-z) := by
          apply setIntegral_mono_on
            ((continuous_integrableOn_ball (laplacian_continuous hv).neg 0 r).const_mul ell)
            (hi.mono_set hsmall) measurableSet_ball
          intro x hx
          have hxn : ‖x‖<r := by simpa using hx
          have hxz : x-z ≠ 0 := by
            intro h
            have h' := sub_eq_zero.mp h
            rw [h'] at hxn
            linarith
          have hnormp := norm_pos_iff.mpr hxz
          have hd : ‖x-z‖ ≤ 2*‖z‖ := by linarith [norm_sub_le x z]
          have hlog : ell ≤ diskLog t (x-z) := by
            unfold ell diskLog
            apply Real.log_le_log (div_pos hR (by positivity))
            exact (div_le_div_of_nonneg_left hR.le hnormp hd).trans
              (div_le_div_of_nonneg_right ht.1.le hnormp.le)
          rw [mul_comm ell]
          exact mul_le_mul_of_nonneg_left hlog (hnegs x (hsmall hx))
        _ ≤ _ := by
          apply setIntegral_mono_set hi
          · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
            have hx' : x-z ∈ ball (0:Plane) t := by simpa [mem_ball,dist_eq_norm] using hx
            exact mul_nonneg (hnegs x hx) (diskLog_nonneg htp hx')
          · exact Filter.Eventually.of_forall hsmall
    have htranslate :
        (∫ x in ball (0:Plane) t, (-Laplacian.laplacian w x)*diskLog t x) =
          ∫ x in ball z t, (-Laplacian.laplacian v x)*diskLog t (x-z) := by
      simp_rw [show Laplacian.laplacian w = (fun x => Laplacian.laplacian v (x+z))
        from funext (laplacian_translate v z)]
      rw [show (fun x => (-Laplacian.laplacian v (x+z))*diskLog t x) =
        (fun x => (-Laplacian.laplacian v (x+z))*diskLog t (x+z-z)) by funext x; simp,
        integral_ball_translate (fun x => (-Laplacian.laplacian v x)*diskLog t (x-z))]
    rw [←htranslate] at hsrc
    simp_rw [neg_mul, integral_neg] at hsrc
    have hg := sphereIntegral_sub_center_eq_log hw htp
    rw [h0] at hg
    linarith [abs_sphereIntegral_le w t, neg_abs_le (sphereIntegral w t)]
  have hc := continuous_sphereIntegral hw.continuous.abs
  have hle := intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) (show R≤2*R by linarith)
    ((continuous_id.mul (continuous_const.sub hc)).intervalIntegrable R (2*R))
    ((continuous_id.mul continuous_const).intervalIntegrable R (2*R))
    (fun t ht => mul_le_mul_of_nonneg_left (hpt t ht) (hR.trans ht.1).le)
  change (∫ t in R..2*R, t*(ell*m-sphereIntegral (fun x=>|w x|) t)) ≤
    ∫ t in R..2*R, t*(surfaceMass*q z) at hle
  simp_rw [mul_sub] at hle
  have hi₁ : IntervalIntegrable (fun t : ℝ=>t*(ell*m)) volume R (2*R) :=
    (continuous_id.mul continuous_const).intervalIntegrable _ _
  have hi₂ : IntervalIntegrable (fun t : ℝ=>t*sphereIntegral (fun x=>|w x|) t) volume R (2*R) :=
    (continuous_id.mul hc).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub hi₁ hi₂,
    annular_linear_integral, annular_linear_integral] at hle
  have hball := integral_ball_eq_interval (n:=2) (by decide) hw.continuous.abs
    (show 0≤2*R by positivity)
  change (∫ x in ball (0:Plane) (2*R), |w x|) =
    ∫ t in 0..2*R, sphereSurfaceIntegral (fun x => |w x|) t at hball
  simp only [sphereSurfaceIntegral,Nat.reduceSubDiff,pow_one] at hball
  have hnn : 0 ≤ ∫ t in 0..R, t*sphereIntegral (fun x=>|w x|) t := by
    apply intervalIntegral.integral_nonneg hR.le
    intro t ht
    exact mul_nonneg ht.1 (integral_nonneg fun _ => abs_nonneg _)
  have hi₀ : IntervalIntegrable (fun t : ℝ=>t*sphereIntegral (fun x=>|w x|) t) volume 0 R :=
    (continuous_id.mul hc).intervalIntegrable _ _
  have hadd := intervalIntegral.integral_add_adjacent_intervals hi₀ hi₂
  rw [←hball] at hadd
  have htrans : (∫ x in ball (0:Plane) (2*R), |w x|) =
      ∫ x in ball z (2*R), |q x| := by
    rw [show (fun x=>|w x|) = (fun x=>|v (x+z)|) from rfl,
      integral_ball_translate (fun x=>|v x|)]
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    exact congrArg abs (he (ball_subset_closedBall hx))
  have hmean' : (∫ x in ball (0:Plane) (2*R), |w x|) ≤ M := by
    rw [htrans]
    obtain ⟨u,hu,heu,_⟩ := exists_smooth_disk_extension
      (show 0<3*R by positivity) (show 3*R<4*R by linarith) hq
    have hqi : IntegrableOn (fun x=>|q x|) (ball (0:Plane) (3*R)) :=
      (continuous_integrableOn_ball hu.continuous.abs 0 _).congr_fun
        (fun x hx=>congrArg abs (heu (ball_subset_closedBall hx))) measurableSet_ball
    exact (setIntegral_mono_set hqi (Filter.Eventually.of_forall fun _=>abs_nonneg _)
      (Filter.Eventually.of_forall hbig)).trans hmean
  have hpos : 0<3*R^2/2 := by positivity
  have hb : (3*R^2/2)*(ell*m) - M ≤ (3*R^2/2)*(surfaceMass*q z) := by linarith
  apply (le_of_mul_le_mul_left ?_ hpos)
  change (3*R^2/2)*(-(M/(3*R^2/2))+ell*m) ≤ _
  rw [mul_add,mul_neg,mul_div_cancel₀ _ hpos.ne']
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
