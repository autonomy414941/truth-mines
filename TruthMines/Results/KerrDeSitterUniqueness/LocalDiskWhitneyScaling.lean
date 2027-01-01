/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskGradientMoments
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # Scale-invariant disk mean oscillation in dimension two

The existing local moment estimate is applied to the actual affine
unit rescaling. Haar measure scales by R² and the squared derivative
norm scales by the inverse area factor, giving the scale-invariant
Dirichlet energy. -/
@[expose] public noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff Pointwise ENNReal NNReal
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- The exact planar disk area. -/
theorem plane_ball_real_volume (c:Plane){R:ℝ}(hR:0≤R):
    (volume:Measure Plane).real (ball c R)=Real.pi*R^2:=by
  rw [measureReal_def,InnerProductSpace.volume_ball_of_dim_even (k:=1)
    (show Module.finrank ℝ Plane=2*1 by simp)]
  simp [ENNReal.toReal_ofReal,hR,Real.pi_nonneg,mul_comm]

/-- The actual affine change of variables for a disk integral. -/
theorem affineDiskIntegral (g:Plane→ℝ)(c:Plane){R:ℝ}(hR:0<R)(s:ℝ):
    (∫ x in ball (0:Plane) s,g (R • x+c))=
      (R^2)⁻¹*∫ x in ball c (R*s),g x:=by
  have h:=Measure.setIntegral_comp_smul_of_pos (μ:=(volume:Measure Plane))
    (fun x=>g (x+c)) (ball (0:Plane) s) hR
  rw [show Module.finrank ℝ Plane=2 by simp,smul_ball hR.ne',
    smul_zero,Real.norm_eq_abs,abs_of_pos hR,smul_eq_mul,integral_ball_translate g c] at h
  exact h

/-- Disk means are invariant under the actual affine unit rescaling. -/
theorem diskMean_affine (u:Plane→ℝ)(c:Plane){R:ℝ}(hR:0<R):
    diskMean (fun x=>u (R • x+c)) 0 1=diskMean u c R:=by
  unfold diskMean
  rw [affineDiskIntegral u c hR 1,mul_one,plane_ball_real_volume 0 zero_le_one,
    plane_ball_real_volume c hR.le]
  field_simp [Real.pi_ne_zero,hR.ne']

private theorem affine_fderiv (u:Plane→ℝ)(c:Plane)(R:ℝ){x:Plane}
    (hu:DifferentiableAt ℝ u (R • x+c)):
    fderiv ℝ (fun y=>u (R • y+c)) x=R • fderiv ℝ u (R • x+c):=by
  have hin:HasFDerivAt (fun y:Plane=>R • y+c) (R • ContinuousLinearMap.id ℝ Plane) x:=
    ((hasFDerivAt_id x).const_smul R).add_const c
  have h:=hu.hasFDerivAt.comp x hin
  change fderiv ℝ (u ∘ fun y:Plane=>R • y+c) x=_
  rw [h.fderiv]
  ext y
  simp

private theorem affine_ball_maps (c:Plane){R L:ℝ}(hR:0<R) :
    MapsTo (fun x:Plane=>R • x+c) (ball 0 L) (ball c (R*L)):=by
  intro x hx
  rw [mem_ball,dist_zero_right] at hx
  rw [mem_ball,dist_eq_norm,add_sub_cancel_right,norm_smul,Real.norm_eq_abs,abs_of_pos hR]
  exact mul_lt_mul_of_pos_left hx hR

/-- Uniform mean-square oscillation with the correct R² factor and
the actual energy on the concentric disk of radius 3R. -/
theorem diskMean_scaled_moment_two {u:Plane→ℝ}{R:ℝ}(hR:0<R)(c:Plane)
    (hu:ContDiffOn ℝ ∞ u (ball c (4*R))) :
    (∫ x in ball c R,|u x-diskMean u c R|^2)≤
      R^2*(diskMomentConstant 1*Real.sqrt 2*Real.sqrt (diskDirichletEnergy u c R))^2:=by
  let v:Plane→ℝ:=fun x=>u (R • x+c)
  have ha:ContDiff ℝ ∞ (fun x:Plane=>R • x+c):=
    ((show ContDiff ℝ ∞ (fun _:Plane=>R) from contDiff_const).smul
      (show ContDiff ℝ ∞ (fun x:Plane=>x) from contDiff_id)).add
      (show ContDiff ℝ ∞ (fun _:Plane=>c) from contDiff_const)
  have hv:ContDiffOn ℝ ∞ v (ball 0 4):=
    hu.comp ha.contDiffOn
      (by simpa [mul_comm] using affine_ball_maps c (L:=4) hR)
  have he:diskDirichletEnergy v 0 1=diskDirichletEnergy u c R:=by
    unfold diskDirichletEnergy gradientMagnitude
    rw [mul_one]
    have hvD (x:Plane)(hx:x∈ball 0 (3:ℝ)):
        ‖fderiv ℝ v x‖^2=R^2*‖fderiv ℝ u (R • x+c)‖^2:=by
      have hx':R • x+c∈ball c (4*R):=by
        have h:=affine_ball_maps c (L:=3) hR hx
        apply ball_subset_ball (show R*3≤4*R by linarith) h
      rw [affine_fderiv u c R ((hu.contDiffAt (isOpen_ball.mem_nhds hx')).differentiableAt (by simp)),
        norm_smul,Real.norm_eq_abs,abs_of_pos hR,mul_pow]
    rw [setIntegral_congr_fun measurableSet_ball hvD,integral_const_mul,
      affineDiskIntegral (fun x=>‖fderiv ℝ u x‖^2) c hR 3]
    rw [mul_comm R 3]
    field_simp [hR.ne']
  have h:=diskMean_local_moment_le (R:=1) (S:=4) zero_lt_one (by norm_num) 0 hv (k:=2) le_rfl
  rw [diskMean_affine u c hR,he] at h
  change (∫ x in ball (0:Plane) 1, |u (R • x+c)-diskMean u c R|^2)≤_ at h
  rw [affineDiskIntegral (fun x=>|u x-diskMean u c R|^2) c hR 1,mul_one] at h
  have h' := mul_le_mul_of_nonneg_left h (sq_nonneg R)
  rwa [←mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hR.ne'),one_mul] at h'

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
