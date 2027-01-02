/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonNewtonMean4
import Mathlib.Tactic

/-! Positive superharmonic means and the local Newton absorption
inequality on actual Euclidean four-balls. A compactly supported
smooth extension transports the global flux proof to each interior
ball; the prescribed small source mass is always an actual integral. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory Metric
open scoped Topology ContDiff Laplacian
open TruthMines.Core.MeasureTheory.SphereMeasure

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem laplacian4_translate (u:E₄→ℝ)(z x:E₄):
    Δ (fun y=>u (y+z)) x=Δ u (x+z):=by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 4) ℝ),iteratedFDeriv_comp_add_right]

theorem integral4_ball_translate (f:E₄→ℝ)(z:E₄)(R:ℝ):
    (∫ x in ball (0:E₄) R,f (x+z))=∫ x in ball z R,f x:=by
  have H:=(measurePreserving_add_right (volume:Measure E₄) z).integral_comp
    (Homeomorph.addRight z).measurableEmbedding ((ball z R).indicator f)
  rw [←integral_indicator measurableSet_ball,←integral_indicator measurableSet_ball]
  convert H using 1
  apply integral_congr_ae
  filter_upwards with x
  simp [indicator,dist_eq_norm]

theorem integrableOn4_ball_translate {f:E₄→ℝ}{z:E₄}{R:ℝ}
    (hf:IntegrableOn f (ball z R)):
    IntegrableOn (fun x=>f (x+z)) (ball 0 R):=by
  rw [←integrable_indicator_iff measurableSet_ball] at hf ⊢
  have H:=(measurePreserving_add_right (volume:Measure E₄) z).integrable_comp_of_integrable hf
  convert H using 1
  funext x
  simp [indicator,dist_eq_norm]

theorem exists_smooth_ball_extension4 {u:E₄→ℝ}{z:E₄}{r R:ℝ}
    (hr:0<r)(hrR:r<R)(hu:ContDiffOn ℝ ∞ u (ball z R)):
    ∃v:E₄→ℝ,ContDiff ℝ ∞ v ∧ EqOn v u (closedBall z r) ∧ EqOn (Δ v) (Δ u) (ball z r):=by
  let χ:ContDiffBump z:=⟨r,(r+R)/2,hr,by linarith⟩
  let v:=fun x:E₄=>χ x*u x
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
        exact hy (subset_tsupport (χ:E₄→ℝ) hn)
      simp [v,hχ]
  · intro x hx
    have hev:v=ᶠ[𝓝 x] u:=by
      filter_upwards [isOpen_ball.mem_nhds hx] with y hy
      exact he (ball_subset_closedBall hy)
    have hj:=(hev.iteratedFDeriv (𝕜:=ℝ) 2).eq_of_nhds
    simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
      (EuclideanSpace.basisFun (Fin 4) ℝ),hj]

private theorem ballIntegral4_between {u:E₄→ℝ}(hu:Continuous u){r:ℝ}(hr:0<r)
    (A B:ℝ)(h:∀t∈Ioo (0:ℝ) r,A≤sphereIntegral u t ∧ sphereIntegral u t≤B):
    A*r^4/4≤(∫ x in ball (0:E₄) r,u x) ∧
      (∫ x in ball (0:E₄) r,u x)≤B*r^4/4:=by
  have hc:=continuous_sphereIntegral hu
  have low:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hr.le
    ((continuous_id.pow 3).mul continuous_const |>.intervalIntegrable 0 r)
    ((continuous_id.pow 3).mul hc |>.intervalIntegrable 0 r)
    (fun t ht=>mul_le_mul_of_nonneg_left (h t ht).1 (pow_nonneg ht.1.le _))
  have high:=intervalIntegral.integral_mono_on_of_le_Ioo (μ:=volume) hr.le
    ((continuous_id.pow 3).mul hc |>.intervalIntegrable 0 r)
    ((continuous_id.pow 3).mul continuous_const |>.intervalIntegrable 0 r)
    (fun t ht=>mul_le_mul_of_nonneg_left (h t ht).2 (pow_nonneg ht.1.le _))
  have hb:=integral_ball_eq_interval (n:=4) (by decide) hu hr.le
  change (∫ x in ball (0:E₄) r,u x)=∫ t in 0..r,t^3*sphereIntegral u t at hb
  change (∫ t in 0..r,t^3*A)≤(∫ t in 0..r,t^3*sphereIntegral u t) at low
  change (∫ t in 0..r,t^3*sphereIntegral u t)≤(∫ t in 0..r,t^3*B) at high
  rw [←hb,intervalIntegral.integral_mul_const] at low high
  have hp:(∫ t in (0:ℝ)..r,t^3)=r^4/4:=by norm_num [integral_pow]
  rw [hp] at low high
  constructor <;> linarith only [low,high]

theorem superharmonic_ball_mean4 {u:E₄→ℝ}{z:E₄}{r R:ℝ}
    (hr:0<r)(hrR:r<R)(hu:ContDiffOn ℝ ∞ u (ball z R))
    (hneg:∀x∈ball z r,Δ u x≤0):
    (∫ x in ball z r,u x)≤surfaceMass4*r^4/4*u z:=by
  obtain ⟨v,hv,he,hlap⟩:=exists_smooth_ball_extension4 hr hrR hu
  let w:=fun x:E₄=>v (x+z)
  have hw:ContDiff ℝ ∞ w:=hv.comp (contDiff_id.add contDiff_const)
  have Hw (x:E₄)(hx:x∈ball 0 r):Δ w x≤0:=by
    rw [show Δ w x=Δ v (x+z) from laplacian4_translate v z x]
    have hx':x+z∈ball z r:=by simpa [mem_ball,dist_eq_norm] using hx
    rw [hlap hx']
    exact hneg _ hx'
  have h0:w 0=u z:=by simpa [w] using he (mem_closedBall_self hr.le)
  have P(t:ℝ)(ht:t∈Ioo 0 r):sphereIntegral w t≤surfaceMass4*u z:=by
    have H:=sphereIntegral4_sub_center_eq_green hw ht.1
    have N:(∫ x in ball (0:E₄) t,Δ w x*greenKernel4 t x)≤0:=by
      apply setIntegral_nonpos measurableSet_ball
      intro x hx
      exact mul_nonpos_of_nonpos_of_nonneg (Hw x (ball_subset_ball ht.2.le hx)) (greenKernel4_nonneg ht.1 hx)
    rw [h0] at H
    linarith
  have H:∫ t in 0..r,t^3*sphereIntegral w t≤∫ t in 0..r,t^3*(surfaceMass4*u z):=
    intervalIntegral.integral_mono_on_of_le_Ioo hr.le
      ((continuous_id.pow 3).mul (continuous_sphereIntegral hw.continuous) |>.intervalIntegrable 0 r)
      ((continuous_id.pow 3).mul continuous_const |>.intervalIntegrable 0 r)
      (fun t ht=>mul_le_mul_of_nonneg_left (P t ht) (pow_nonneg ht.1.le _))
  have hb:=integral_ball_eq_interval (n:=4) (by decide) hw.continuous hr.le
  change (∫ x in ball (0:E₄) r,w x)=∫ t in 0..r,t^3*sphereIntegral w t at hb
  have Htrans:(∫ x in ball (0:E₄) r,w x)=∫ x in ball z r,u x:=by
    rw [show w=(fun x=>v (x+z)) from rfl,integral4_ball_translate v]
    apply setIntegral_congr_fun measurableSet_ball
    exact fun x hx=>he (ball_subset_closedBall hx)
  rw [←hb,Htrans,intervalIntegral.integral_mul_const] at H
  have hp:(∫ t in (0:ℝ)..r,t^3)=r^4/4:=by norm_num [integral_pow]
  rw [hp] at H
  convert H using 1
  ring

/-- Local positive mean absorption on a genuine Euclidean four-ball. -/
theorem positive_newton_mean_bound4 {u V:E₄→ℝ}{z:E₄}{r R A:ℝ}
    (hr:0<r)(hrR:r<R)(hA:0≤A)(hu:ContDiffOn ℝ ∞ u (ball z R))
    (hpos:∀x∈ball z r,0≤u x ∧ 0≤V x ∧ Δ u x=-(V x*u x))
    (hbound:∀x∈ball z r,u x≤A)
    (hK:IntegrableOn (fun x=>(‖z-x‖^2)⁻¹*V x) (ball z r)):
    u z≤4/(surfaceMass4*r^4)*(∫ x in ball z r,u x)+
      A/(2*surfaceMass4)*(∫ x in ball z r,(‖z-x‖^2)⁻¹*V x):=by
  obtain ⟨v,hv,he,hlap⟩:=exists_smooth_ball_extension4 hr hrR hu
  let w:=fun x:E₄=>v (x+z)
  let Q:=fun x:E₄=>(‖x‖^2)⁻¹*V (x+z)
  let K:=∫ x in ball z r,(‖z-x‖^2)⁻¹*V x
  have hw:ContDiff ℝ ∞ w:=hv.comp (contDiff_id.add contDiff_const)
  have transBall(x:E₄)(hx:x∈ball (0:E₄) r):x+z∈ball z r:=by simpa [mem_ball,dist_eq_norm] using hx
  have h0:w 0=u z:=by simpa [w] using he (mem_closedBall_self hr.le)
  have wEq(x:E₄)(hx:x∈ball 0 r):w x=u (x+z):=he (ball_subset_closedBall (transBall x hx))
  have wlap(x:E₄)(hx:x∈ball 0 r):Δ w x= -(V (x+z)*w x):=by
    rw [show Δ w x=Δ v (x+z) from laplacian4_translate v z x,hlap (transBall x hx),
      (hpos _ (transBall x hx)).2.2,wEq x hx]
  have Qeq(x:E₄):Q x=(‖z-(x+z)‖^2)⁻¹*V (x+z):=by
    unfold Q
    rw [show z-(x+z)= -x by abel,norm_neg]
  have QE:Q=(fun x:E₄=>(‖z-(x+z)‖^2)⁻¹*V (x+z)):=funext Qeq
  have Qi:IntegrableOn Q (ball 0 r):=by
    rw [QE]
    exact integrableOn4_ball_translate hK
  have Qval:∫ x in ball (0:E₄) r,Q x=K:=by
    rw [QE]
    exact integral4_ball_translate (fun x=>(‖z-x‖^2)⁻¹*V x) z r
  have Qn(x:E₄)(hx:x∈ball 0 r):0≤Q x:=mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (hpos _ (transBall x hx)).2.1
  have P(t:ℝ)(ht:t∈Ioo 0 r):surfaceMass4*u z-A*K/2≤sphereIntegral w t ∧
      sphereIntegral w t≤surfaceMass4*u z:=by
    have H:=sphereIntegral4_sub_center_eq_green hw ht.1
    rw [h0] at H
    have N:(∫ x in ball (0:E₄) t,Δ w x*greenKernel4 t x)≤0:=by
      apply setIntegral_nonpos measurableSet_ball
      intro x hx
      have hy:=ball_subset_ball ht.2.le hx
      rw [wlap x hy,wEq x hy]
      exact mul_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.mpr (mul_nonneg (hpos _ (transBall x hy)).2.1 (hpos _ (transBall x hy)).1))
        (greenKernel4_nonneg ht.1 hx)
    have N':(∫ x in ball (0:E₄) t,-(Δ w x*greenKernel4 t x))≤(A/2)*K:=by
      have I:(∫ x in ball (0:E₄) t,-(Δ w x*greenKernel4 t x))≤(A/2)*∫ x in ball (0:E₄) t,Q x:=by
        rw [←integral_const_mul]
        apply setIntegral_mono_on
          (continuous_mul_greenKernel4_integrable ht.1 (laplacian4_continuous hw)).neg
          ((Qi.mono_set (ball_subset_ball ht.2.le)).const_mul _) measurableSet_ball
        intro x hx
        have hy:=ball_subset_ball ht.2.le hx
        have hp:=hpos _ (transBall x hy)
        change -(Δ w x*greenKernel4 t x)≤(A/2)*Q x
        rw [wlap x hy,wEq x hy]
        calc _=V (x+z)*u (x+z)*greenKernel4 t x:=by ring
          _≤V (x+z)*A*((‖x‖^2)⁻¹/2):=
            mul_le_mul (mul_le_mul_of_nonneg_left (hbound _ (transBall x hy)) hp.2.1)
              (greenKernel4_le_inv t x) (greenKernel4_nonneg ht.1 hx) (mul_nonneg hp.2.1 hA)
          _=(A/2)*Q x:=by unfold Q;ring
      have M:(∫ x in ball (0:E₄) t,Q x)≤K:=by
        rw [←Qval]
        apply setIntegral_mono_set Qi
        · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using Qn x hx
        · exact Eventually.of_forall (ball_subset_ball ht.2.le)
      exact I.trans (mul_le_mul_of_nonneg_left M (by positivity))
    rw [integral_neg] at N'
    constructor <;> linarith [H,N,N']
  have J:=(ballIntegral4_between hw.continuous hr _ _ P).1
  have Htrans:(∫ x in ball (0:E₄) r,w x)=∫ x in ball z r,u x:=by
    rw [show w=(fun x=>v (x+z)) from rfl,integral4_ball_translate v]
    apply setIntegral_congr_fun measurableSet_ball
    exact fun x hx=>he (ball_subset_closedBall hx)
  rw [Htrans] at J
  have hm:=surfaceMass4_pos
  apply (le_of_sub_nonpos)
  have D:0<surfaceMass4*r^4:=by positivity
  have E:surfaceMass4*r^4*(u z-(4/(surfaceMass4*r^4)*(∫ x in ball z r,u x)+
      A/(2*surfaceMass4)*K))≤0:=by
    have X:surfaceMass4*r^4*(u z-(4/(surfaceMass4*r^4)*(∫ x in ball z r,u x)+
        A/(2*surfaceMass4)*K))=4*((surfaceMass4*u z-A*K/2)*r^4/4-(∫ x in ball z r,u x)):=by
      field_simp [hm.ne',hr.ne']
      ring
    rw [X]
    linarith only [J]
  exact nonpos_of_mul_nonpos_right E D

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
