/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.SmallSpinHorizonFlux
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic

/-! The actual cumulative area latitude, with its strictly positive
regular derivative at both poles. Factoring the two quadratic
vanishings avoids using a singular inverse cosine at a pole. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real Filter MeasureTheory
open scoped ContDiff Interval Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison.Latitude

variable (g:ℝ→ℝ)

def density (y:ℝ):ℝ:=sin y*g y
def mass :ℝ:=∫ y in (0:ℝ)..π,density g y
def cum (y:ℝ):ℝ:=∫ s in (0:ℝ)..y,density g s
def A (y:ℝ):ℝ:=∫ t in (0:ℝ)..1,t*sinc (t*y)*g (t*y)
def B (y:ℝ):ℝ:=A (fun t=>g (π-t)) (π-y)
def ratio (y:ℝ):ℝ:=(sinc y+sinc (π-y))/π
def arg (y:ℝ):ℝ:=1-2*cum g y/mass g
def angle (y:ℝ):ℝ:=arccos (arg g y)
def rate (y:ℝ):ℝ:=ratio y*g y/sqrt (A g y*B g y)

theorem density_cont (hg:Continuous g):Continuous (density g):=continuous_sin.mul hg
theorem A_cont (hg:Continuous g):Continuous (A g):=by
  have c:Continuous (fun q:ℝ×ℝ=>q.2*sinc (q.2*q.1)*g (q.2*q.1)):=
    (continuous_snd.mul (continuous_sinc.comp (continuous_snd.mul continuous_fst))).mul
      (hg.comp (continuous_snd.mul continuous_fst))
  have H:=continuous_parametric_integral_of_continuous (μ:=volume) (f:=fun y t=>t*sinc (t*y)*g (t*y))
    c (isCompact_Icc (a:=(0:ℝ)) (b:=1))
  convert H using 1
  funext y
  rw [A,intervalIntegral.integral_of_le (by norm_num),integral_Icc_eq_integral_Ioc]
theorem B_cont (hg:Continuous g):Continuous (B g):=
  (A_cont _ (hg.comp (continuous_const.sub continuous_id))).comp (continuous_const.sub continuous_id)

theorem A_pos (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y){y:ℝ}(hy:y∈Icc 0 π):
    0<A g y:=by
  apply intervalIntegral.integral_pos (by norm_num : (0:ℝ)<1)
  · exact ((continuous_id.mul (continuous_sinc.comp (continuous_id.mul continuous_const))).mul
      (hg.comp (continuous_id.mul continuous_const))).continuousOn
  · intro t ht
    have tm: t*y∈Icc 0 π:=⟨mul_nonneg ht.1.le hy.1,(mul_le_of_le_one_left hy.1 ht.2).trans hy.2⟩
    have hs:0≤sinc (t*y):=by
      by_cases h:t*y=0
      · simp [h]
      · rw [sinc_of_ne_zero h]
        exact div_nonneg (sin_nonneg_of_nonneg_of_le_pi tm.1 tm.2) tm.1
    exact mul_nonneg (mul_nonneg ht.1.le hs) (gp _ tm).le
  · refine ⟨1/2,by norm_num,?_⟩
    have P:(1/2:ℝ)*y∈Icc 0 π:=⟨mul_nonneg (by norm_num) hy.1,by linarith [hy.1,hy.2]⟩
    have h:(|(1/2:ℝ)*y|)<π:=by rw [abs_of_nonneg P.1];linarith [hy.2,pi_pos]
    exact mul_pos (mul_pos (by norm_num) (sinc_pos h)) (gp _ P)

theorem B_pos (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y){y:ℝ}(hy:y∈Icc 0 π):
    0<B g y:=by
  unfold B
  exact A_pos _ (hg.comp (continuous_const.sub continuous_id))
    (fun t ht=>gp (π-t) ⟨by linarith [ht.2],by linarith [ht.1]⟩)
    ⟨by linarith [hy.2],by linarith [hy.1]⟩

theorem ratio_cont : Continuous ratio:=by
  unfold ratio
  exact (continuous_sinc.add (continuous_sinc.comp (continuous_const.sub continuous_id))).div_const _
theorem ratio_pos {y:ℝ}(hy:y∈Icc 0 π):0<ratio y:=by
  rcases eq_or_lt_of_le hy.1 with h|h
  · subst y; simp [ratio,sinc_of_ne_zero pi_ne_zero,pi_pos]
  rcases eq_or_lt_of_le hy.2 with h'|h'
  · subst y; simp [ratio,sinc_of_ne_zero pi_ne_zero,pi_pos]
  have a:=sinc_pos (show |y|<π by rwa [abs_of_pos h])
  have b:=sinc_pos (show |π-y|<π by rw [abs_of_pos (sub_pos.mpr h')];linarith)
  exact div_pos (add_pos a b) pi_pos

theorem ratio_eq {y:ℝ}(hy:y∈Ioo 0 π):
    ratio y=sin y/(y*(π-y)):=by
  unfold ratio
  rw [sinc_of_ne_zero hy.1.ne',sinc_of_ne_zero (sub_pos.mpr hy.2).ne',sin_pi_sub]
  field_simp [hy.1.ne',(sub_pos.mpr hy.2).ne',pi_ne_zero]
  ring

theorem cum_eq (y:ℝ):cum g y=y^2*A g y:=by
  by_cases h:y=0
  · subst y;simp [cum]
  have E:=intervalIntegral.integral_comp_mul_left (f:=density g) (a:=0) (b:=1) h
  have H:(fun t:ℝ=>density g (y*t))=fun t=>y*(t*sinc (t*y)*g (t*y)):=by
    funext t
    by_cases e:t*y=0
    · have t0:t=0:=(mul_eq_zero.mp e).resolve_right h
      simp [density,t0]
    · rw [sinc_of_ne_zero e]
      unfold density
      rw [mul_comm y t]
      field_simp [e,(mul_ne_zero_iff.mp e).1,h]
  rw [H,intervalIntegral.integral_const_mul] at E
  simp only [mul_zero,mul_one,smul_eq_mul] at E
  change y*A g y=y⁻¹*cum g y at E
  calc cum g y=y*(y⁻¹*cum g y):=by field_simp
       _=y^2*A g y:=by rw [←E];ring

theorem complement_eq (hg:Continuous g){y:ℝ}:
    mass g-cum g y=(π-y)^2*B g y:=by
  have E:mass g-cum g y =∫ t in y..π,density g t:=by
    have h1:IntervalIntegrable (density g) volume 0 y:=(density_cont g hg).intervalIntegrable _ _
    have h2:IntervalIntegrable (density g) volume y π:=(density_cont g hg).intervalIntegrable _ _
    have h:=intervalIntegral.integral_add_adjacent_intervals h1 h2
    unfold mass cum
    linarith
  have hF:(fun t:ℝ=>density g (π-t))=density (fun s=>g (π-s)):=by
    funext t; simp [density,sin_pi_sub]
  have J:=intervalIntegral.integral_comp_sub_left (f:=density g) (a:=0) (b:=π-y) π
  rw [hF] at J
  simp only [sub_zero,sub_sub_cancel] at J
  rw [E,←J]
  exact cum_eq _ _

theorem cum_cont (hg:Continuous g):Continuous (cum g):=by
  have E:cum g=fun y=>y^2*A g y:=funext (cum_eq g)
  rw [E]
  exact (continuous_id.pow 2).mul (A_cont g hg)
theorem arg_cont (hg:Continuous g):Continuous (arg g):=
  continuous_const.sub ((continuous_const.mul (cum_cont g hg)).div_const _)
theorem angle_cont (hg:Continuous g):Continuous (angle g):=
  continuous_arccos.comp (arg_cont g hg)
theorem mass_pos (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y):0<mass g:=by
  have E:=cum_eq g π
  change mass g=_ at E
  rw [E]
  exact mul_pos (sq_pos_of_pos pi_pos) (A_pos g hg gp ⟨pi_pos.le,le_rfl⟩)

theorem rate_contOn (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y):
    ContinuousOn (rate g) (Icc 0 π):=
  ((ratio_cont.mul hg).continuousOn.div
    (((A_cont g hg).mul (B_cont g hg)).sqrt.continuousOn)
      (fun _ hy=>(sqrt_pos.mpr (mul_pos (A_pos g hg gp hy) (B_pos g hg gp hy))).ne'))
theorem rate_pos (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y){y:ℝ}(hy:y∈Icc 0 π):
    0<rate g y:=div_pos (mul_pos (ratio_pos hy) (gp y hy))
      (sqrt_pos.mpr (mul_pos (A_pos g hg gp hy) (B_pos g hg gp hy)))

theorem arg_interior (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y){y:ℝ}(hy:y∈Ioo 0 π):
    arg g y∈Ioo (-1) 1:=by
  have a:0<cum g y:=by rw [cum_eq g];exact mul_pos (sq_pos_of_pos hy.1) (A_pos g hg gp (Ioo_subset_Icc_self hy))
  have b:0<mass g-cum g y:=by rw [complement_eq g hg (y:=y)]
                              exact mul_pos (sq_pos_of_pos (sub_pos.mpr hy.2)) (B_pos g hg gp (Ioo_subset_Icc_self hy))
  have m:=mass_pos g hg gp
  unfold arg
  constructor
  · apply lt_sub_iff_add_lt.mpr
    have D:(2*cum g y)/mass g < 2 :=(div_lt_iff₀ m).2 (by linarith)
    linarith
  · linarith [div_pos (mul_pos (by norm_num : (0:ℝ)<2) a) m]

theorem angle_interior (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y){y:ℝ}(hy:y∈Ioo 0 π):
    angle g y∈Ioo 0 π:=
  ⟨arccos_pos.mpr (arg_interior g hg gp hy).2,arccos_lt_pi.mpr (arg_interior g hg gp hy).1⟩
theorem angle_ends (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y):
    angle g 0=0 ∧ angle g π=π:=by
  have m:mass g≠0:=(mass_pos g hg gp).ne'
  constructor
  · simp [angle,arg,cum]
  · unfold angle arg
    change arccos (1-2*mass g/mass g)=π
    have E:1-2*mass g/mass g= -1:=by field_simp;norm_num
    simp [E]

theorem sine_angle (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y){y:ℝ}(hy:y∈Ioo 0 π):
    sin (angle g y)=2*y*(π-y)*sqrt (A g y*B g y)/mass g:=by
  have mp:=mass_pos g hg gp
  have hA:=A_pos g hg gp (Ioo_subset_Icc_self hy)
  have hB:=B_pos g hg gp (Ioo_subset_Icc_self hy)
  have c1:=cum_eq g y
  have c2:=complement_eq g hg (y:=y)
  have hL:0<sin (angle g y):=sin_pos_of_pos_of_lt_pi
    (angle_interior g hg gp hy).1 (angle_interior g hg gp hy).2
  have hR:0<2*y*(π-y)*sqrt (A g y*B g y)/mass g:=
    div_pos (mul_pos (mul_pos (mul_pos (by norm_num) hy.1) (sub_pos.mpr hy.2))
      (sqrt_pos.mpr (mul_pos hA hB))) mp
  have C:cos (angle g y)=arg g y:=cos_arccos
    (arg_interior g hg gp hy).1.le (arg_interior g hg gp hy).2.le
  have q1 : 4*cum g y*(mass g-cum g y) =
      (2*y*(π-y))^2*(A g y*B g y) := by rw [c2,c1];ring
  have q2 := sin_sq_add_cos_sq (angle g y)
  rw [C] at q2
  have q3 : (sin (angle g y))^2 = (2*y*(π-y)*sqrt (A g y*B g y)/mass g)^2 :=by
    unfold arg at q2
    rw [div_pow,mul_pow,sq_sqrt (mul_nonneg hA.le hB.le)]
    field_simp [mp.ne'] at q2 ⊢
    linear_combination (norm:=ring) q2 + q1
  exact (sq_eq_sq₀ hL.le hR.le).mp q3

theorem angle_rate (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y){y:ℝ}(hy:y∈Ioo 0 π):
    HasDerivAt (angle g) (rate g y) y:=by
  have mp:=mass_pos g hg gp
  have D := intervalIntegral.integral_hasDerivAt_right
    ((density_cont g hg).intervalIntegrable 0 y) ((density_cont g hg).stronglyMeasurable.stronglyMeasurableAtFilter) ((density_cont g hg).continuousAt)
  have da:HasDerivAt (arg g) (-(2*density g y/mass g)) y:=by
    unfold arg cum
    exact ((D.const_mul 2).div_const (mass g)).const_sub 1
  have h1:=arg_interior g hg gp hy
  have d:HasDerivAt (angle g) (-(1/sqrt (1-(arg g y)^2)) * -(2*density g y/mass g)) y:=
    (Real.hasDerivAt_arccos h1.1.ne' h1.2.ne).comp y da
  convert d using 1
  have hA:=A_pos g hg gp (Ioo_subset_Icc_self hy)
  have hB:=B_pos g hg gp (Ioo_subset_Icc_self hy)
  have C : sqrt (1-(arg g y)^2)=sin (angle g y):=by
    unfold angle
    rw [sin_arccos]
  rw [C,sine_angle g hg gp hy,rate,ratio_eq hy]
  unfold density
  field_simp [mp.ne',hy.1.ne',(sub_pos.mpr hy.2).ne',(sqrt_pos.mpr (mul_pos hA hB)).ne']

theorem integral_rate (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y){y:ℝ}(hy:y∈Icc 0 π):
    (∫ t in (0:ℝ)..y,rate g t)=angle g y ∧
      (∫ t in y..π,rate g t)=π-angle g y:=by
  have C:=rate_contOn g hg gp
  have E:=angle_ends g hg gp
  constructor
  · have h:ContinuousOn (rate g) (Icc 0 y):=C.mono (Icc_subset_Icc_right hy.2)
    have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.1
      (angle_cont g hg).continuousOn
      (fun t ht=>angle_rate g hg gp ⟨ht.1,ht.2.trans_le hy.2⟩) (h.intervalIntegrable_of_Icc hy.1)
    rwa [E.1,sub_zero] at J
  · have h:ContinuousOn (rate g) (Icc y π):=C.mono (Icc_subset_Icc_left hy.1)
    have J:=intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hy.2
      (angle_cont g hg).continuousOn
      (fun t ht=>angle_rate g hg gp ⟨hy.1.trans_lt ht.1,ht.2⟩) (h.intervalIntegrable_of_Icc hy.2)
    rwa [E.2] at J
theorem rate_integral_pi (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y):
    (∫ t in (0:ℝ)..π,rate g t)=π:=by
  rw [(integral_rate g hg gp ⟨pi_pos.le,le_rfl⟩).1,(angle_ends g hg gp).2]

theorem density_cancellation (hg:Continuous g)(gp:∀ y∈Icc 0 π,0<g y){y:ℝ}(hy:y∈Ioo 0 π):
    sin (angle g y)*rate g y=2*density g y/mass g:=by
  rw [sine_angle g hg gp hy,rate,ratio_eq hy]
  unfold density
  field_simp [hy.1.ne',(sub_pos.mpr hy.2).ne',(mass_pos g hg gp).ne',
    (sqrt_pos.mpr (mul_pos (A_pos g hg gp (Ioo_subset_Icc_self hy))
      (B_pos g hg gp (Ioo_subset_Icc_self hy)))).ne']

end TruthMines.Results.KerrDeSitterUniqueness.SmallSpinComparison.Latitude
