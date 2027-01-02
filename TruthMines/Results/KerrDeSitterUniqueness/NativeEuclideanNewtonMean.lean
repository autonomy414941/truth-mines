/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenGradientScale
import Mathlib.Tactic

/-! # Positive Newton mean absorption in arbitrary dimension at least three

This is the dimension-dependent version of the existing four-dimensional
Newton mean estimate. The actual radial Green formula applies on every
smaller ball, and the local Newton source mass remains explicit.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function Metric MeasureTheory
open scoped Topology ContDiff ENNReal RealInnerProductSpace Laplacian
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

/-- Lower ordinary ball integral from the positive mean absorption
identity. The formulation avoids any division by the ball volume. -/
theorem positive_euclidean_newton_ball_lower {p:ℕ}(hp:0<p)
    {u V:Euclidean (p+2)→ℝ}{z:Euclidean (p+2)}{r R A:ℝ}
    (hr:0<r)(hrR:r<R)(hA:0≤A)(hu:ContDiffOn ℝ ∞ u (ball z R))
    (hpos:∀x∈ball z r,0≤u x ∧ 0≤V x ∧ Δ u x=-(V x*u x))
    (hbound:∀x∈ball z r,u x≤A)
    (hK:IntegrableOn (fun x=>(‖z-x‖^p)⁻¹*V x) (ball z r)):
    (euclideanSurfaceMass (p+2)*u z-
      A/(p:ℝ)*(∫ x in ball z r,(‖z-x‖^p)⁻¹*V x))*r^(p+2)/(p+2:ℕ)≤
      ∫ x in ball z r,u x:=by
  obtain ⟨v,hv,he,hlap⟩:=exists_smooth_ball_extension hr hrR hu
  let w:=fun x:Euclidean (p+2)=>v (x+z)
  let Q:=fun x:Euclidean (p+2)=>(‖x‖^p)⁻¹*V (x+z)
  let K:=∫ x in ball z r,(‖z-x‖^p)⁻¹*V x
  have hw:ContDiff ℝ ∞ w:=hv.comp (contDiff_id.add contDiff_const)
  have transBall(x:Euclidean (p+2))(hx:x∈ball (0:Euclidean (p+2)) r):x+z∈ball z r:=by
    simpa [mem_ball,dist_eq_norm] using hx
  have h0:w 0=u z:=by simpa [w] using he (mem_closedBall_self hr.le)
  have wEq(x:Euclidean (p+2))(hx:x∈ball 0 r):w x=u (x+z):=
    he (ball_subset_closedBall (transBall x hx))
  have wlap(x:Euclidean (p+2))(hx:x∈ball 0 r):Δ w x= -(V (x+z)*w x):=by
    rw [show Δ w x=Δ v (x+z) from euclidean_laplacian_translate v z x,hlap (transBall x hx),
      (hpos _ (transBall x hx)).2.2,wEq x hx]
  have Qeq(x:Euclidean (p+2)):Q x=(‖z-(x+z)‖^p)⁻¹*V (x+z):=by
    unfold Q
    rw [show z-(x+z)= -x by abel,norm_neg]
  have QE:Q=(fun x:Euclidean (p+2)=>(‖z-(x+z)‖^p)⁻¹*V (x+z)):=funext Qeq
  have Qi:IntegrableOn Q (ball 0 r):=by
    rw [QE]
    exact euclidean_integrableOn_ball_translate hK
  have Qval:(∫ x in ball (0:Euclidean (p+2)) r,Q x)=K:=by
    rw [QE]
    exact euclidean_integral_ball_translate (fun x=>(‖z-x‖^p)⁻¹*V x) z r
  have Qn(x:Euclidean (p+2))(hx:x∈ball 0 r):0≤Q x:=
    mul_nonneg (inv_nonneg.mpr (pow_nonneg (norm_nonneg _) _)) (hpos _ (transBall x hx)).2.1
  have hpR:0<(p:ℝ):=by exact_mod_cast hp
  have P(t:ℝ)(ht:t∈Ioo 0 r):
      euclideanSurfaceMass (p+2)*u z-A/(p:ℝ)*K≤sphereIntegral w t:=by
    have H:=euclidean_sphereIntegral_sub_center_eq_green hp hw ht.1
    rw [h0] at H
    have N':(∫ x in ball (0:Euclidean (p+2)) t,-(Δ w x*euclideanBallGreen p t x))≤(A/(p:ℝ))*K:=by
      have I:(∫ x in ball (0:Euclidean (p+2)) t,-(Δ w x*euclideanBallGreen p t x))≤
          (A/(p:ℝ))*∫ x in ball (0:Euclidean (p+2)) t,Q x:=by
        rw [←integral_const_mul]
        apply setIntegral_mono_on
          (continuous_mul_euclideanBallGreen_integrable hp ht.1 (euclidean_laplacian_smooth hw).continuous).neg
          ((Qi.mono_set (ball_subset_ball ht.2.le)).const_mul _) measurableSet_ball
        intro x hx
        have hy:=ball_subset_ball ht.2.le hx
        have hpx:=hpos _ (transBall x hy)
        change -(Δ w x*euclideanBallGreen p t x)≤(A/(p:ℝ))*Q x
        rw [wlap x hy,wEq x hy]
        calc _=V (x+z)*u (x+z)*euclideanBallGreen p t x:=by ring
          _≤V (x+z)*A*((‖x‖^p)⁻¹/(p:ℝ)):=
            mul_le_mul (mul_le_mul_of_nonneg_left (hbound _ (transBall x hy)) hpx.2.1)
              (euclideanBallGreen_le_inv hp ht.1 x) (euclideanBallGreen_nonneg hp ht.1 hx) (mul_nonneg hpx.2.1 hA)
          _=(A/(p:ℝ))*Q x:=by unfold Q;ring
      have M:(∫ x in ball (0:Euclidean (p+2)) t,Q x)≤K:=by
        rw [←Qval]
        apply setIntegral_mono_set Qi
        · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using Qn x hx
        · exact Eventually.of_forall (ball_subset_ball ht.2.le)
      exact I.trans (mul_le_mul_of_nonneg_left M (by positivity))
    rw [integral_neg] at N'
    linarith only [H,N']
  let B:=euclideanSurfaceMass (p+2)*u z-A/(p:ℝ)*K
  have H:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hr.le
    ((continuous_id.pow (p+1)).mul (continuous_const : Continuous (fun _:ℝ=>B))
      |>.intervalIntegrable 0 r)
    ((continuous_id.pow (p+1)).mul (continuous_sphereIntegral hw.continuous) |>.intervalIntegrable 0 r)
    (fun t ht=>mul_le_mul_of_nonneg_left (P t ht) (pow_nonneg ht.1.le _))
  have hb:=integral_ball_eq_interval (n:=p+2) (by omega) hw.continuous hr.le
  unfold sphereSurfaceIntegral at hb
  rw [show p+2-1=p+1 by omega] at hb
  change (∫ x in ball (0:Euclidean (p+2)) r,w x)=∫ t in 0..r,t^(p+1)*sphereIntegral w t at hb
  change (∫ t in 0..r,t^(p+1)*B)≤∫ t in 0..r,t^(p+1)*sphereIntegral w t at H
  have htrans:(∫ x in ball (0:Euclidean (p+2)) r,w x)=∫ x in ball z r,u x:=by
    rw [show w=(fun x=>v (x+z)) from rfl,euclidean_integral_ball_translate v]
    apply setIntegral_congr_fun measurableSet_ball
    exact fun x hx=>he (ball_subset_closedBall hx)
  rw [←hb,htrans,intervalIntegral.integral_mul_const,integral_pow] at H
  change B*r^(p+2)/(p+2:ℕ)≤∫ x in ball z r,u x
  convert H using 1
  push_cast
  ring

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
