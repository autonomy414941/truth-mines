/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeEuclideanGreenBall
import Mathlib.Tactic

/-! # Local arbitrary-center Green and superharmonic mean estimates

Smooth local functions are extended only on genuine smaller closed balls.
The value identity and sign estimates do not assume a global field,
and the center and the radius are arbitrary.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff ENNReal RealInnerProductSpace Laplacian
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson

variable {n:ℕ}

theorem euclidean_laplacian_translate (u:Euclidean n→ℝ)(z x:Euclidean n):
    Δ (fun y=>u (y+z)) x=Δ u (x+z):=by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin n) ℝ),iteratedFDeriv_comp_add_right]

theorem euclidean_integral_ball_translate (f:Euclidean n→ℝ)(z:Euclidean n)(R:ℝ):
    (∫ x in ball (0:Euclidean n) R,f (x+z))=∫ x in ball z R,f x:=by
  have H:=(measurePreserving_add_right (volume:Measure (Euclidean n)) z).integral_comp
    (Homeomorph.addRight z).measurableEmbedding ((ball z R).indicator f)
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
  convert H using 1
  apply integral_congr_ae
  filter_upwards with x
  simp [indicator,dist_eq_norm]

theorem euclidean_integrableOn_ball_translate {f:Euclidean n→ℝ}{z:Euclidean n}{R:ℝ}
    (hf:IntegrableOn f (ball z R)):
    IntegrableOn (fun x=>f (x+z)) (ball 0 R):=by
  rw [←integrable_indicator_iff measurableSet_ball] at hf ⊢
  have H:=(measurePreserving_add_right (volume:Measure (Euclidean n)) z).integrable_comp_of_integrable hf
  convert H using 1
  funext x
  simp [indicator,dist_eq_norm]

theorem exists_smooth_ball_extension {u:Euclidean n→ℝ}{z:Euclidean n}{r R:ℝ}
    (hr:0<r)(hrR:r<R)(hu:ContDiffOn ℝ ∞ u (ball z R)):
    ∃v:Euclidean n→ℝ,ContDiff ℝ ∞ v ∧ EqOn v u (closedBall z r) ∧ EqOn (Δ v) (Δ u) (ball z r):=by
  let χ:ContDiffBump z:=⟨r,(r+R)/2,hr,by linarith⟩
  let v:=fun x:Euclidean n=>χ x*u x
  have he:EqOn v u (closedBall z r):=by
    intro x hx
    simp [v,χ.one_of_mem_closedBall (show x∈closedBall z χ.rIn from hx)]
  refine ⟨v,?_,he,?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx:x∈ball z R
    · exact χ.contDiffAt.mul (hu.contDiffAt (isOpen_ball.mem_nhds hx))
    · have hnot:x∉tsupport χ:=by
        rw [χ.tsupport_eq]
        exact fun h=>hx (mem_ball.mpr ((mem_closedBall.mp h).trans_lt (by dsimp [χ];linarith)))
      apply (contDiffAt_const (c:=(0:ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hnot] with y hy
      have hχ:χ y=0:=by
        by_contra hn
        exact hy (subset_tsupport (χ:Euclidean n→ℝ) hn)
      simp [v,hχ]
  · intro x hx
    have hev:v=ᶠ[𝓝 x] u:=by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact he (ball_subset_closedBall hy)
    have hj:=(hev.iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin n) ℝ),hj]

theorem euclidean_local_green_value {p:ℕ}(hp:0<p){u:Euclidean (p+2)→ℝ}
    {c:Euclidean (p+2)} {r R:ℝ}(hr:0<r)(hrR:r<R)(hu:ContDiffOn ℝ ∞ u (ball c R)):
    (∫ w:UnitSphere (p+2),u (r•(w:Euclidean (p+2))+c) ∂surfaceMeasure (p+2))-
      euclideanSurfaceMass (p+2)*u c=
      ∫ x in ball c r,Δ u x*euclideanBallGreen p r (x-c):=by
  obtain ⟨v,hv,he,hlap⟩:=exists_smooth_ball_extension hr hrR hu
  let w:=fun x=>v (x+c)
  have hw:ContDiff ℝ ∞ w:=hv.comp (contDiff_id.add contDiff_const)
  have h0:w 0=u c:=by simpa [w] using he (mem_closedBall_self hr.le)
  have hs:sphereIntegral w r=
      ∫ vw:UnitSphere (p+2),u (r•(vw:Euclidean (p+2))+c) ∂surfaceMeasure (p+2):=by
    unfold sphereIntegral
    apply integral_congr_ae
    filter_upwards with vw
    apply he
    have hn:‖(vw:Euclidean (p+2))‖=1:=by simp
    simp [mem_closedBall,dist_eq_norm,norm_smul,Real.norm_eq_abs,abs_of_pos hr,hn]
  have H:=euclidean_sphereIntegral_sub_center_eq_green hp hw hr
  rw [hs,h0] at H
  rw [H]
  calc
    _=∫ x in ball (0:Euclidean (p+2)) r,
        Δ u (x+c)*euclideanBallGreen p r ((x+c)-c):=by
      apply setIntegral_congr_fun measurableSet_ball
      intro x hx
      have hxc:x+c∈ball c r:=by simpa [mem_ball,dist_eq_norm] using hx
      change Δ w x*euclideanBallGreen p r x=Δ u (x+c)*euclideanBallGreen p r ((x+c)-c)
      rw [show Δ w x=Δ v (x+c) from euclidean_laplacian_translate v c x,hlap hxc,add_sub_cancel_right]
    _=_:=euclidean_integral_ball_translate (fun x=>Δ u x*euclideanBallGreen p r (x-c)) c r

/-- The superharmonic mean inequality on any smaller ball, in terms
of the actual surface mass and radius. -/
theorem euclidean_superharmonic_ball_mean {p:ℕ}(hp:0<p){u:Euclidean (p+2)→ℝ}
    {c:Euclidean (p+2)}{r R:ℝ}(hr:0<r)(hrR:r<R)(hu:ContDiffOn ℝ ∞ u (ball c R))
    (hΔ:∀x∈ball c r,Δ u x≤0):
    (∫ x in ball c r,u x)≤euclideanSurfaceMass (p+2)*r^(p+2)/(p+2:ℕ)*u c:=by
  obtain ⟨v,hv,he,hlap⟩:=exists_smooth_ball_extension hr hrR hu
  let w:=fun x=>v (x+c)
  have hw:ContDiff ℝ ∞ w:=hv.comp (contDiff_id.add contDiff_const)
  have h0:w 0=u c:=by simpa [w] using he (mem_closedBall_self hr.le)
  have hΔw(x:Euclidean (p+2))(hx:x∈ball 0 r):Δ w x≤0:=by
    have hxc:x+c∈ball c r:=by simpa [mem_ball,dist_eq_norm] using hx
    rw [show Δ w x=Δ v (x+c) from euclidean_laplacian_translate v c x,hlap hxc]
    exact hΔ _ hxc
  have hS(t:ℝ)(ht:t∈Ioo (0:ℝ) r):
      sphereIntegral w t≤euclideanSurfaceMass (p+2)*u c:=by
    have H:=euclidean_sphereIntegral_sub_center_eq_green hp hw ht.1
    have N:(∫ x in ball (0:Euclidean (p+2)) t,Δ w x*euclideanBallGreen p t x)≤0:=
      setIntegral_nonpos measurableSet_ball fun x hx=>mul_nonpos_of_nonpos_of_nonneg
        (hΔw x (ball_subset_ball ht.2.le hx)) (euclideanBallGreen_nonneg hp ht.1 hx)
    rw [h0] at H
    linarith
  have H:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hr.le
    ((continuous_id.pow (p+1)).mul (continuous_sphereIntegral hw.continuous) |>.intervalIntegrable 0 r)
    ((continuous_id.pow (p+1)).mul continuous_const |>.intervalIntegrable 0 r)
    (fun t ht=>mul_le_mul_of_nonneg_left (hS t ht) (pow_nonneg ht.1.le _))
  have hb:=integral_ball_eq_interval (n:=p+2) (by omega) hw.continuous hr.le
  unfold sphereSurfaceIntegral at hb
  rw [show p+2-1=p+1 by omega] at hb
  change (∫ x in ball (0:Euclidean (p+2)) r,w x)=∫ t in 0..r,t^(p+1)*sphereIntegral w t at hb
  change (∫ t in 0..r,t^(p+1)*sphereIntegral w t)≤
    ∫ t in 0..r,t^(p+1)*(euclideanSurfaceMass (p+2)*u c) at H
  have htrans:(∫ x in ball (0:Euclidean (p+2)) r,w x)=∫ x in ball c r,u x:=by
    rw [show w=(fun x=>v (x+c)) from rfl,euclidean_integral_ball_translate v]
    apply setIntegral_congr_fun measurableSet_ball
    exact fun x hx=>he (ball_subset_closedBall hx)
  rw [←hb,htrans,intervalIntegral.integral_mul_const,integral_pow] at H
  convert H using 1
  push_cast
  ring

end TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
