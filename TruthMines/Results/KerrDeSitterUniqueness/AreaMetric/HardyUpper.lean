module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.HardyRamp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic

/-! # Logarithmic Hardy comparison with the sharp finite taper

The test is a true globally smooth window, constructed as the
product of a normalized long rising ramp and a normalized short
falling ramp. The rising error tends to zero at the regular axis
and the falling quadratic integral tends to L/3. The result is
the exact 1/L + L/12 bound, with no lost constant from rounding. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Interval ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem logarithmic_hardy_taper_bound {h:ℝ→ℝ}{L:ℝ}(L0:0<L)
    (hreg:∀x≤0,ContDiffAt ℝ ∞ h x)(lim:Tendsto h atBot (𝓝 0))
    (index:∀a:ℝ,a<0→∀χ:ℝ→ℝ,ContDiff ℝ ∞ χ→χ a=0→χ 0=0→
      (∫x in a..(0:ℝ),((deriv h x)^2+deriv h x)*χ x^2)≤
        ∫x in a..(0:ℝ),(deriv χ x)^2):
    h (-L)≤1/L+L/12 := by
  apply le_of_forall_pos_le_add
  intro ε ε0
  let M:=6/ε
  have M0:0<M:=div_pos (by norm_num) ε0
  have leftRoom:2*(M/4)<M:=by linarith only [M0]
  have Lδ:ContinuousAt (fun δ:ℝ=>1/(L-2*δ)+L^3/(12*(L-2*δ)^2)) 0:=by
    exact (continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by simpa using L0.ne')).add
      (continuousAt_const.div (continuousAt_const.mul ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2)) (by simp [L0.ne']))
  have v0:1/(L-2*(0:ℝ))+L^3/(12*(L-2*(0:ℝ))^2)=1/L+L/12:=by
    simp only [mul_zero,sub_zero]
    field_simp [L0.ne']
  have Eδ:∀ᶠ δ in 𝓝[>] (0:ℝ),δ<L/2∧
      1/(L-2*δ)+L^3/(12*(L-2*δ)^2)<1/L+L/12+ε/3:=by
    refine (eventually_lt_nhds (half_pos L0)).filter_mono nhdsWithin_le_nhds |>.and ?_
    have E:=Lδ.tendsto.eventually (eventually_lt_nhds (show 1/(L-2*(0:ℝ))+L^3/(12*(L-2*(0:ℝ))^2) < 1/L+L/12+ε/3 by rw [v0];linarith only [ε0]))
    exact E.filter_mono nhdsWithin_le_nhds
  obtain ⟨δ,⟨δL,δE⟩,δ0⟩:=(Eδ.and (show ∀ᶠ δ in 𝓝[>] (0:ℝ),0<δ from self_mem_nhdsWithin)).exists
  have rightRoom:2*δ<L:=by linarith only [δL]
  have far:∀ᶠ x in atBot,|h x|<ε/3:=by
    have H:=lim.abs
    rw [abs_zero] at H
    exact H.eventually (eventually_lt_nhds (by linarith only [ε0]))
  obtain ⟨b₀,hb₀⟩:=eventually_atBot.mp far
  let b:=min b₀ (-L-1)
  let a:=b-M
  have ab:a<b:=by dsimp [a];linarith only [M0]
  have bL:b< -L:=(min_le_right _ _).trans_lt (by linarith)
  have a0:a<0:=ab.trans (bL.trans (neg_lt_zero.mpr L0))
  have small(x:ℝ)(hx:x≤b):|h x|≤ε/3:=(hb₀ x (hx.trans (min_le_left _ _))).le
  let R:=hardyRamp a b (M/4)
  let T:=hardyRamp (-L) 0 δ
  let mR:=hardyWindowMass a b (M/4)
  let mT:=hardyWindowMass (-L) 0 δ
  have LR:2*(M/4)<b-a:=by dsimp [a];linarith only [M0]
  have RT:2*δ<0-(-L):=by linarith only [rightRoom]
  have mR0:0<mR:=(show 0<b-a-2*(M/4) by linarith only [LR]).trans_le (hardy_window_mass_bounds (by positivity : 0<M/4) LR).1
  have mT0:0<mT:=(show 0<0-(-L)-2*δ by linarith only [RT]).trans_le (hardy_window_mass_bounds δ0 RT).1
  have Rreg:ContDiff ℝ ∞ R:=hardy_ramp_smooth mR0.ne'
  have Treg:ContDiff ℝ ∞ T:=hardy_ramp_smooth mT0.ne'
  let χ:=fun x=>R x*(1-T x)
  have χreg:ContDiff ℝ ∞ χ:=Rreg.mul (contDiff_const.sub Treg)
  have χa:χ a=0:=by
    have f:R a=0:=hardy_ramp_left (by positivity) le_rfl
    simp [χ,f]
  have χ0:χ 0=0:=by
    have f:T 0=1:=hardy_ramp_right δ0 mT0.ne' le_rfl
    simp [χ,f]
  have χL:χ (-L)=1:=by
    have f:R (-L)=1:=hardy_ramp_right (by positivity) mR0.ne' bL.le
    have g:T (-L)=0:=hardy_ramp_left δ0 le_rfl
    simp [χ,f,g]
  have first(x:ℝ)(hx:x∈Icc a b):χ x=R x∧deriv χ x=deriv R x:=by
    have e:χ=ᶠ[𝓝 x] R:=by
      filter_upwards [eventually_lt_nhds (hx.2.trans_lt bL)] with y hy
      have z:T y=0:=hardy_ramp_left δ0 hy.le
      simp [χ,z]
    exact ⟨e.self_of_nhds,e.deriv_eq⟩
  have last(x:ℝ)(hx:x∈Icc (-L) 0):χ x=1-T x ∧ deriv χ x= -deriv T x:=by
    have e:χ=ᶠ[𝓝 x] fun y=>1-T y:=by
      filter_upwards [eventually_gt_nhds (bL.trans_le hx.1)] with y hy
      have z:R y=1:=hardy_ramp_right (by positivity) mR0.ne' hy.le
      simp [χ,z]
    refine ⟨e.self_of_nhds,?_⟩
    rw [e.deriv_eq]
    exact (((Treg.differentiable (by simp) x).hasDerivAt).const_sub 1).deriv
  have mid(x:ℝ)(hx:x∈Icc b (-L)):χ x=1∧deriv χ x=0:=by
    have R1:R x=1:=hardy_ramp_right (by positivity) mR0.ne' hx.1
    have T0:T x=0:=hardy_ramp_left δ0 hx.2
    have dR:deriv R x=0:=by
      rw [(hardy_ramp_deriv mR0.ne' x).deriv,hardy_window_zero_right (by positivity) hx.1,zero_div]
    have dT:deriv T x=0:=by
      rw [(hardy_ramp_deriv mT0.ne' x).deriv,hardy_window_zero_left δ0 hx.2,zero_div]
    constructor
    · simp [χ,R1,T0]
    · have H:=((Rreg.differentiable (by simp) x).hasDerivAt.mul
        (((Treg.differentiable (by simp) x).hasDerivAt).const_sub 1)).deriv
      change deriv χ x=_ at H
      rw [H,dR,dT]
      ring
  have hc:ContinuousOn h (Icc a 0):=fun x hx=>(hreg x hx.2).continuousAt.continuousWithinAt
  have dc:ContinuousOn (deriv h) (Icc a 0):=fun x hx=>((hreg x hx.2).derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have cχ:Continuous χ:=χreg.continuous
  have dχ:Continuous (deriv χ):=χreg.continuous_deriv (by simp)
  let G:=fun x=>(deriv h x^2+deriv h x)*χ x^2
  have CG:ContinuousOn G (Icc a 0):=((dc.pow 2).add dc).mul (cχ.continuousOn.pow 2)
  have subs:Icc a (-L)⊆Icc a 0:=Icc_subset_Icc_right (neg_nonpos.mpr L0.le)
  have tail:Icc (-L) 0⊆Icc a 0:=Icc_subset_Icc_left (ab.trans bL).le
  let D:=fun x=>2*h x*χ x*deriv χ x
  have CD:ContinuousOn D (Icc a 0):=((continuousOn_const.mul hc).mul cχ.continuousOn).mul dχ.continuousOn
  have prodder(x:ℝ)(hx:x∈Icc a (-L)):
      HasDerivAt (fun y=>h y*χ y^2) (deriv h x*χ x^2+D x) x:=by
    have H:=(((hreg x (subs hx).2).differentiableAt (by simp)).hasDerivAt).mul
      (((χreg.differentiable (by simp) x).hasDerivAt).pow 2)
    convert H using 1
    dsimp [D]
    ring
  have Eder: (∫x in a.. -L,deriv h x*χ x^2)+(∫x in a.. -L,D x)=h (-L):=by
    have E:=intervalIntegral.integral_add (μ:=volume) ((dc.mul (cχ.continuousOn.pow 2)).mono subs |>.intervalIntegrable_of_Icc (ab.trans bL).le)
      ((CD.mono subs).intervalIntegrable_of_Icc (ab.trans bL).le)
    simp only [Pi.mul_apply,Pi.pow_apply,Pi.add_apply] at E
    rw [←E]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx=>prodder x (uIcc_of_le (ab.trans bL).le ▸ hx))
      ((((dc.mul (cχ.continuousOn.pow 2)).add CD).mono subs).intervalIntegrable_of_Icc (ab.trans bL).le)]
    simp [χa,χL]
  have cross: (∫x in a.. -L,D x)≤ε/3:=by
    have B(x:ℝ)(hx:x∈Icc a (-L)):D x≤(ε/3)*(2*χ x*deriv χ x):=by
      by_cases xb:x≤b
      · have ix:x∈Icc a b:=⟨hx.1,xb⟩
        obtain ⟨v,dv⟩:=first x ix
        have rr:=hardy_ramp_bounds (by positivity:0<M/4) LR ix
        have c0:0≤χ x:=by rw [v];exact rr.1
        have d0:0≤deriv χ x:=by rw [dv];exact rr.2.2.1
        have hh:h x≤ε/3:=(le_abs_self _).trans (small x xb)
        have H:=mul_le_mul_of_nonneg_right hh (show 0≤2*χ x*deriv χ x by positivity)
        dsimp [D]
        nlinarith only [H]
      · have H:=mid x ⟨(not_le.mp xb).le,hx.2⟩
        simp [D,H.2]
    have CI:Continuous (fun x=>2*χ x*deriv χ x):=(continuous_const.mul cχ).mul dχ
    have Q:=intervalIntegral.integral_mono_on (μ:=volume) (ab.trans bL).le
      ((CD.mono subs).intervalIntegrable_of_Icc (ab.trans bL).le)
      ((continuous_const.mul CI).intervalIntegrable _ _) B
    change (∫x in a.. -L,D x)≤∫x in a.. -L,(ε/3)*(2*χ x*deriv χ x) at Q
    rw [intervalIntegral.integral_const_mul] at Q
    have z:(∫x in a.. -L,2*χ x*deriv χ x)=1:=by
      have d(x:ℝ):HasDerivAt (fun y=>χ y^2) (2*χ x*deriv χ x) x:=by
        convert ((χreg.differentiable (by simp) x).hasDerivAt.pow 2) using 1
        norm_num
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _=>d x) (CI.intervalIntegrable _ _)]
      simp [χa,χL]
    rw [z,mul_one] at Q
    exact Q
  have lhs:(∫x in a.. -L,G x)≥h (-L)-ε/3:=by
    have h₁:(∫x in a.. -L,deriv h x*χ x^2)≤∫x in a.. -L,G x:=by
      apply intervalIntegral.integral_mono_on (ab.trans bL).le
        (((dc.mul (cχ.continuousOn.pow 2)).mono subs).intervalIntegrable_of_Icc (ab.trans bL).le)
        ((CG.mono subs).intervalIntegrable_of_Icc (ab.trans bL).le)
      intro x _
      dsimp [G]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) (sq_nonneg _)
    linarith only [h₁,Eder,cross]
  have tailL: (∫x in -L..(0:ℝ),G x)≥ -(L^3/(12*mT^2)):=by
    have B(x:ℝ)(hx:x∈Icc (-L) (0:ℝ)):-(x^2/(4*mT^2))≤G x:=by
      have R:=hardy_ramp_bounds δ0 RT hx
      have v:χ x=1-T x:=(last x hx).1
      have z:0≤χ x:=by rw [v];linarith only [R.2.1]
      have e:χ x≤(-x)/mT:=by rw [v];simpa using R.2.2.2
      have sq:χ x^2≤((-x)/mT)^2:=pow_le_pow_left₀ z e 2
      rw [div_pow,neg_sq] at sq
      have h:=mul_le_mul_of_nonneg_right (show -(1/4:ℝ)≤deriv h x^2+deriv h x by nlinarith only [sq_nonneg (deriv h x+1/2)]) (sq_nonneg (χ x))
      dsimp [G]
      rw [show -(x^2/(4*mT^2))=-(1/4:ℝ)*(x^2/mT^2) by ring]
      nlinarith only [sq,h]
    have H:=intervalIntegral.integral_mono_on (μ:=volume) (neg_nonpos.mpr L0.le)
      ((continuous_id.pow 2 |>.div_const (4*mT^2) |>.neg).intervalIntegrable _ _)
      ((CG.mono tail).intervalIntegrable_of_Icc (neg_nonpos.mpr L0.le)) B
    change (∫x in -L..(0:ℝ),-(x^2/(4*mT^2)))≤∫x in -L..(0:ℝ),G x at H
    rw [intervalIntegral.integral_neg,intervalIntegral.integral_div,integral_pow] at H
    norm_num at H
    convert H using 1
    field_simp [mT0.ne']
    ring
  have energy:(∫x in a..(0:ℝ),(deriv χ x)^2)≤1/mR+1/mT:=by
    have e1:∀x∈uIcc a b,(deriv χ x)^2=(deriv R x)^2:=fun x hx=>by rw [(first x (uIcc_of_le ab.le ▸ hx)).2]
    have e2:∀x∈uIcc b (-L),(deriv χ x)^2=0:=fun x hx=>by rw [(mid x (uIcc_of_le bL.le ▸ hx)).2] <;> norm_num
    have e3:∀x∈uIcc (-L) (0:ℝ),(deriv χ x)^2=(deriv T x)^2:=fun x hx=>by rw [(last x (uIcc_of_le (neg_nonpos.mpr L0.le) ▸ hx)).2,neg_sq]
    have I(s t:ℝ):IntervalIntegrable (fun x=>(deriv χ x)^2) volume s t:=dχ.pow 2 |>.intervalIntegrable _ _
    rw [←intervalIntegral.integral_add_adjacent_intervals (I a (-L)) (I (-L) 0),
      ←intervalIntegral.integral_add_adjacent_intervals (I a b) (I b (-L)),
      intervalIntegral.integral_congr e1,intervalIntegral.integral_congr e2,intervalIntegral.integral_congr e3,
      intervalIntegral.integral_zero,add_zero]
    exact add_le_add (hardy_ramp_energy (by positivity) LR) (hardy_ramp_energy δ0 RT)
  have H:=index a a0 χ χreg χa χ0
  change (∫x in a..(0:ℝ),G x)≤_ at H
  rw [←intervalIntegral.integral_add_adjacent_intervals
    ((CG.mono subs).intervalIntegrable_of_Icc (ab.trans bL).le)
    ((CG.mono tail).intervalIntegrable_of_Icc (neg_nonpos.mpr L0.le))] at H
  have bound:h (-L)≤ε/3+1/mR+1/mT+L^3/(12*mT^2):=by linarith only [H,lhs,tailL,energy]
  have massR:M/2≤mR:=by
    have h:=(hardy_window_mass_bounds (by positivity:0<M/4) LR).1
    dsimp [a,mR] at *
    linarith only [h]
  have invR:1/mR≤ε/3:=by
    calc 1/mR≤1/(M/2):=one_div_le_one_div_of_le (half_pos M0) massR
         _=ε/3:=by dsimp [M];field_simp [ε0.ne'] <;> ring
  have massT:L-2*δ≤mT:=by simpa [mT] using (hardy_window_mass_bounds δ0 RT).1
  have posT:0<L-2*δ:=by linarith only [rightRoom]
  have invT:1/mT≤1/(L-2*δ):=one_div_le_one_div_of_le posT massT
  have tailT:L^3/(12*mT^2)≤L^3/(12*(L-2*δ)^2):=
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ posT.le massT 2) (by norm_num))
  linarith only [bound,invR,invT,tailT,δE]

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
