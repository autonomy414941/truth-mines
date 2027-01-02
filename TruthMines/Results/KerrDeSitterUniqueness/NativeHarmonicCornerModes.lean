/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeWeightedLineODE
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ScalarIntervalDerivative
public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.CyclicJets
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Positive harmonic strip sine projections

The smooth harmonic Dirichlet strip has two nonnegative first-mode
coefficients. Every higher mode vanishes by the pointwise sine
comparison and the exact ordinary differential equation. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
open Set Filter Function MeasureTheory
open scoped ContDiff Topology Interval
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness

/-- The normalized sine coefficient on the closed angular interval. -/
def harmonicCornerSineMode (R:OrbitPlane→ℝ) (k:ℕ) (t:ℝ):ℝ:=
  (4/Real.pi)*(∫θ in (0:ℝ)..Real.pi/2,R (t,θ)*Real.sin (2*(k:ℝ)*θ))

theorem harmonicCornerSineMode_hasDerivAt {R:OrbitPlane→ℝ}(hR:ContDiff ℝ ∞ R) (k:ℕ) (t:ℝ):
    HasDerivAt (harmonicCornerSineMode R k) (harmonicCornerSineMode (orbD 0 R) k t) t:=by
  have hc:Continuous (fun θ:ℝ=>Real.sin (2*(k:ℝ)*θ)):=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hF:Continuous (fun p:ℝ×ℝ=>R p*Real.sin (2*(k:ℝ)*p.2)):=
    hR.continuous.mul (hc.comp continuous_snd)
  have hG:Continuous (fun p:ℝ×ℝ=>orbD 0 R p*Real.sin (2*(k:ℝ)*p.2)):=
    (orbD_smooth hR 0).continuous.mul (hc.comp continuous_snd)
  have D:=compactInterval_deriv (U:=univ) isOpen_univ (mem_univ t)
    (by positivity:0≤Real.pi/2) hF.continuousOn hG.continuousOn
    (fun y _ θ _=>(sliceX_hasDeriv hR y θ).mul_const (Real.sin (2*(k:ℝ)*θ)))
  exact D.const_mul _

/-- The two Dirichlet endpoints remove the boundary terms of both
integrations by parts; no periodic differentiability is assumed. -/
theorem harmonicCornerSineMode_equation {R:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ R)
    (h0:∀t,R (t,0)=0) (hL:∀t,R (t,Real.pi/2)=0)
    (hLap:∀t θ,θ∈Icc 0 (Real.pi/2)→lap 1 R (t,θ)=0) (k:ℕ) (t:ℝ):
    HasDerivAt (harmonicCornerSineMode (orbD 0 R) k)
      ((2*(k:ℝ))^2*harmonicCornerSineMode R k t) t:=by
  let ℓ:=Real.pi/2
  let m:ℝ:=2*(k:ℝ)
  let w:=fun θ=>Real.sin (m*θ)
  let w' :=fun θ=>m*Real.cos (m*θ)
  let F:=fun θ=>R (t,θ)
  let Fy:=fun θ=>orbD 1 R (t,θ)
  let Fyy:=fun θ=>orbD 1 (orbD 1 R) (t,θ)
  have hw:Continuous w:=Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have hw':Continuous w':=continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have dh (θ:ℝ):HasDerivAt w (w' θ) θ:=by
    have H:=(Real.hasDerivAt_sin (m*θ)).comp θ ((hasDerivAt_id θ).const_mul m)
    convert H using 1
    · rfl
    · unfold w'
      ring
  have ddh (θ:ℝ):HasDerivAt w' (-m^2*w θ) θ:=by
    have H:=((Real.hasDerivAt_cos (m*θ)).comp θ ((hasDerivAt_id θ).const_mul m)).const_mul m
    convert H using 1
    · rfl
    · unfold w
      ring
  have hF:Continuous F:=hs.continuous.comp (continuous_const.prodMk continuous_id)
  have hFy:Continuous Fy:=(orbD_smooth hs 1).continuous.comp (continuous_const.prodMk continuous_id)
  have hFyy:Continuous Fyy:=(orbD_smooth (orbD_smooth hs 1) 1).continuous.comp
    (continuous_const.prodMk continuous_id)
  have hwL:w ℓ=0:=by
    change Real.sin (2*(k:ℝ)*(Real.pi/2))=0
    rw [show 2*(k:ℝ)*(Real.pi/2)=(k:ℝ)*Real.pi by ring,Real.sin_nat_mul_pi]
  have hw0:w 0=0:=by simp [w]
  have I1:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=w) (v:=Fy) (u':=w') (v':=Fyy) (a:=0) (b:=ℓ)
    hw.continuousOn hFy.continuousOn (fun θ _=>dh θ)
    (fun θ _=>sliceY_hasDeriv (orbD_smooth hs 1) t θ)
    (hw'.intervalIntegrable _ _) (hFyy.intervalIntegrable _ _)
  rw [hwL,hw0,zero_mul,zero_mul,sub_self,zero_sub] at I1
  have I2:=intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u:=w') (v:=F) (u':=fun θ=> -m^2*w θ) (v':=Fy) (a:=0) (b:=ℓ)
    hw'.continuousOn hF.continuousOn (fun θ _=>ddh θ)
    (fun θ _=>sliceY_hasDeriv hs t θ)
    ((continuous_const.mul hw).intervalIntegrable _ _) (hFy.intervalIntegrable _ _)
  have hFL:F ℓ=0:=hL t
  have hF0:F 0=0:=h0 t
  rw [hFL,hF0,mul_zero,mul_zero,sub_self,zero_sub] at I2
  have IL:(∫θ in (0:ℝ)..ℓ,w θ*orbD 0 (orbD 0 R) (t,θ))=-(∫θ in (0:ℝ)..ℓ,w θ*Fyy θ):=by
    rw [←intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro θ hθ
    have H:=hLap t θ (by simpa [uIcc_of_le (by positivity : 0≤ℓ),ℓ] using hθ)
    change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 R) (t,θ)+Fyy θ=0 at H
    norm_num at H
    change w θ*orbD 0 (orbD 0 R) (t,θ)= -(w θ*Fyy θ)
    rw [show orbD 0 (orbD 0 R) (t,θ)= -Fyy θ by linarith]
    ring
  have HI:(∫θ in (0:ℝ)..ℓ,w θ*orbD 0 (orbD 0 R) (t,θ))=
      m^2*(∫θ in (0:ℝ)..ℓ,w θ*R (t,θ)):=by
    rw [IL,I1,I2]
    have E:(fun θ=> -m^2*w θ*F θ)=fun θ=> -m^2*(w θ*R (t,θ)):=by
      funext θ
      unfold F
      ring
    rw [E,intervalIntegral.integral_const_mul]
    ring
  have H:=harmonicCornerSineMode_hasDerivAt (orbD_smooth hs 0) k t
  suffices E:harmonicCornerSineMode (orbD 0 (orbD 0 R)) k t=m^2*harmonicCornerSineMode R k t by
    rwa [E] at H
  unfold harmonicCornerSineMode
  simp only [mul_comm (orbD 0 (orbD 0 R) _),mul_comm (R _)]
  change (4/Real.pi)*(∫θ in (0:ℝ)..ℓ,w θ*orbD 0 (orbD 0 R) (t,θ))=
    m^2*((4/Real.pi)*(∫θ in (0:ℝ)..ℓ,w θ*R (t,θ)))
  rw [HI]
  ring

private theorem sin_nat_abs_le (k:ℕ){x:ℝ}(hx:0≤Real.sin x):
    |Real.sin ((k:ℝ)*x)|≤(k:ℝ)*Real.sin x:=by
  induction k with
  | zero => simp
  | succ k IH =>
    rw [Nat.cast_succ,add_mul,one_mul,Real.sin_add]
    calc
      _≤|Real.sin ((k:ℝ)*x)*Real.cos x| +|Real.cos ((k:ℝ)*x)*Real.sin x|:=abs_add_le _ _
      _=|Real.sin ((k:ℝ)*x)| *|Real.cos x| +|Real.cos ((k:ℝ)*x)| *Real.sin x:=by
        rw [abs_mul,abs_mul,abs_of_nonneg hx]
      _≤|Real.sin ((k:ℝ)*x)| +Real.sin x:=add_le_add
        (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_left hx (Real.abs_cos_le_one _))
      _≤_:=by linarith

private theorem corner_sin_nonneg {θ:ℝ}(hθ:θ∈Icc 0 (Real.pi/2)):0≤Real.sin (2*θ):=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2])

/-- Positivity of the first mode, and absolute domination of every
mode by its frequency times the first mode, on the whole time line. -/
theorem positive_harmonic_corner_mode_domination {R:OrbitPlane→ℝ}(hs:Continuous R)
    (h0:∀t,R (t,0)=0) (hL:∀t,R (t,Real.pi/2)=0)
    (hpos:∀t θ,θ∈Ioo 0 (Real.pi/2)→0<R (t,θ)) (k:ℕ) (t:ℝ):
    0<harmonicCornerSineMode R 1 t∧
      |harmonicCornerSineMode R k t|≤(k:ℝ)*harmonicCornerSineMode R 1 t:=by
  let ℓ:=Real.pi/2
  let f:=fun θ=>R (t,θ)*Real.sin (2*θ)
  let g:=fun θ=>R (t,θ)*Real.sin (2*(k:ℝ)*θ)
  have hc:Continuous (fun θ:ℝ=>R (t,θ)):=hs.comp (continuous_const.prodMk continuous_id)
  have hf:Continuous f:=hc.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hg:Continuous g:=hc.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hr (θ:ℝ) (hθ:θ∈Icc 0 ℓ):0≤R (t,θ):=by
    rcases eq_or_lt_of_le hθ.1 with h|h
    · rw [←h,h0]
    rcases eq_or_lt_of_le hθ.2 with h'|h'
    · rw [h',hL]
    exact (hpos t θ ⟨h,h'⟩).le
  have hfi:0<∫θ in (0:ℝ)..ℓ,f θ:=by
    apply intervalIntegral.integral_pos (by positivity:0<ℓ) hf.continuousOn
    · intro θ hθ
      exact mul_nonneg (hr θ (Ioc_subset_Icc_self hθ)) (corner_sin_nonneg (Ioc_subset_Icc_self hθ))
    · have hmid:Real.pi/4∈Ioo 0 ℓ:=⟨by positivity,by dsimp [ℓ];linarith [Real.pi_pos]⟩
      refine ⟨Real.pi/4,Ioo_subset_Icc_self hmid,?_⟩
      exact mul_pos (hpos t _ hmid) (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos]))
  have hpoint (θ:ℝ) (hθ:θ∈Icc 0 ℓ):|g θ|≤(k:ℝ)*f θ:=by
    have hs':=sin_nat_abs_le k (corner_sin_nonneg hθ)
    rw [show (k:ℝ)*(2*θ)=2*(k:ℝ)*θ by ring] at hs'
    unfold g f
    rw [abs_mul,abs_of_nonneg (hr θ hθ)]
    calc
      _≤R (t,θ)*((k:ℝ)*Real.sin (2*θ)):=mul_le_mul_of_nonneg_left hs' (hr θ hθ)
      _=_:=by ring
  have H:|∫θ in (0:ℝ)..ℓ,g θ|≤(k:ℝ)*(∫θ in (0:ℝ)..ℓ,f θ):=by
    rw [←intervalIntegral.integral_const_mul]
    calc
      _≤∫θ in (0:ℝ)..ℓ,|g θ|:=by
        simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm (f:=g) (by positivity : 0≤ℓ)
      _≤_:=intervalIntegral.integral_mono_on (by positivity) (hg.abs.intervalIntegrable _ _)
        ((continuous_const.mul hf).intervalIntegrable _ _) hpoint
  have hC:0<4/Real.pi:=by positivity
  unfold harmonicCornerSineMode
  simp only [Nat.cast_one,mul_one]
  change 0<(4/Real.pi)*(∫θ in (0:ℝ)..ℓ,f θ)∧
    |(4/Real.pi)*(∫θ in (0:ℝ)..ℓ,g θ)|≤(k:ℝ)*((4/Real.pi)*(∫θ in (0:ℝ)..ℓ,f θ))
  refine ⟨mul_pos hC hfi,?_⟩
  rw [abs_mul,abs_of_pos hC]
  nlinarith only [mul_le_mul_of_nonneg_left H hC.le]

private theorem exp_mul_decay {m:ℝ}(hm:0<m):
    Tendsto (fun t:ℝ=>Real.exp (-m*t)) atTop (𝓝 0):=by
  have H:=Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_const_mul_atTop_of_pos hm).2 tendsto_id)
  change Tendsto (fun t:ℝ=>Real.exp (-(m*t))) atTop (𝓝 0) at H
  simpa only [neg_mul] using H

private theorem exp_mode_scale_limit {g:ℝ→ℝ}{m A B:ℝ}(hm:0<m)
    (hg:∀t,g t=A*Real.exp (m*t)+B*Real.exp (-m*t)):
    Tendsto (fun t=>Real.exp (-m*t)*g t) atTop (𝓝 A):=by
  have H:=tendsto_const_nhds (x:=A) |>.add ((exp_mul_decay (show 0<2*m by positivity)).const_mul B)
  have E:(fun t:ℝ=>Real.exp (-m*t)*g t)=fun t=>A+B*Real.exp (-(2*m)*t):=by
    funext t
    rw [hg,mul_add]
    calc
      _=A*Real.exp (-m*t+m*t)+B*Real.exp (-m*t+ -m*t):=by rw [Real.exp_add,Real.exp_add];ring
      _=_:=by rw [show -m*t+m*t=0 by ring,Real.exp_zero,mul_one,show -m*t+ -m*t= -(2*m)*t by ring]
  rw [E]
  simpa only [mul_zero,add_zero] using H

private theorem positive_exp_coeff {g:ℝ→ℝ}{m A B:ℝ}(hm:0<m)
    (hg:∀t,g t=A*Real.exp (m*t)+B*Real.exp (-m*t)) (hp:∀t,0<g t):0≤A∧0≤B:=by
  have hA:0≤A:=ge_of_tendsto' (exp_mode_scale_limit hm hg) (fun t=>mul_nonneg (Real.exp_nonneg _) (hp t).le)
  have hg':∀t,g (-t)=B*Real.exp (m*t)+A*Real.exp (-m*t):=by
    intro t
    rw [hg,show m*(-t)= -m*t by ring,show -m*(-t)=m*t by ring,add_comm]
  exact ⟨hA,ge_of_tendsto' (exp_mode_scale_limit hm hg') (fun t=>mul_nonneg (Real.exp_nonneg _) (hp (-t)).le)⟩

private theorem dominated_higher_exp_zero {g f:ℝ→ℝ}{m n A B C D K:ℝ}
    (hm:0<m) (hmn:n>m)
    (hg:∀t,g t=A*Real.exp (n*t)+B*Real.exp (-n*t))
    (hf:∀t,f t=C*Real.exp (m*t)+D*Real.exp (-m*t))
    (hdom:∀t,|g t|≤K*f t):∀t,g t=0:=by
  have hn:0<n:=hm.trans hmn
  have hlim:Tendsto (fun t=>Real.exp (-n*t)*K*f t) atTop (𝓝 0):=by
    have H:=((exp_mul_decay (sub_pos.mpr hmn)).const_mul (K*C)).add
      ((exp_mul_decay (show 0<n+m by positivity)).const_mul (K*D))
    have E:(fun t=>Real.exp (-n*t)*K*f t)=fun t=>K*C*Real.exp (-(n-m)*t)+K*D*Real.exp (-(n+m)*t):=by
      funext t
      rw [hf]
      rw [show -(n-m)*t= -n*t+m*t by ring,show -(n+m)*t= -n*t+ -m*t by ring,Real.exp_add,Real.exp_add]
      ring
    rw [E]
    simpa only [mul_zero,zero_add] using H
  have hlimG: Tendsto (fun t=>Real.exp (-n*t)*|g t|) atTop (𝓝 |A|):=by
    have H:=(exp_mode_scale_limit hn hg).abs
    simpa only [abs_mul,abs_of_nonneg (Real.exp_nonneg _)] using H
  have hA: A=0:=abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto hlimG hlim
    (Eventually.of_forall fun t=>by nlinarith only [mul_le_mul_of_nonneg_left (hdom t) (Real.exp_nonneg (-n*t))])) (abs_nonneg _))
  have hf':∀t,f (-t)=D*Real.exp (m*t)+C*Real.exp (-m*t):=by
    intro t
    rw [hf,show m*(-t)= -m*t by ring,show -m*(-t)=m*t by ring,add_comm]
  have hg':∀t,g (-t)=B*Real.exp (n*t)+A*Real.exp (-n*t):=by
    intro t
    rw [hg,show n*(-t)= -n*t by ring,show -n*(-t)=n*t by ring,add_comm]
  have hlim':Tendsto (fun t=>Real.exp (-n*t)*K*f (-t)) atTop (𝓝 0):=by
    have H:=((exp_mul_decay (sub_pos.mpr hmn)).const_mul (K*D)).add
      ((exp_mul_decay (show 0<n+m by positivity)).const_mul (K*C))
    have E:(fun t=>Real.exp (-n*t)*K*f (-t))=fun t=>K*D*Real.exp (-(n-m)*t)+K*C*Real.exp (-(n+m)*t):=by
      funext t
      rw [hf']
      rw [show -(n-m)*t= -n*t+m*t by ring,show -(n+m)*t= -n*t+ -m*t by ring,Real.exp_add,Real.exp_add]
      ring
    rw [E]
    simpa only [mul_zero,zero_add] using H
  have hlimG':Tendsto (fun t=>Real.exp (-n*t)*|g (-t)|) atTop (𝓝 |B|):=by
    simpa only [abs_mul,abs_of_nonneg (Real.exp_nonneg _)] using (exp_mode_scale_limit hn hg').abs
  have hB:B=0:=abs_eq_zero.mp (le_antisymm (le_of_tendsto_of_tendsto hlimG' hlim'
    (Eventually.of_forall fun t=>by nlinarith only [mul_le_mul_of_nonneg_left (hdom (-t)) (Real.exp_nonneg (-n*t))])) (abs_nonneg _))
  intro t
  rw [hg,hA,hB,zero_mul,zero_mul,zero_add]

/-- Actual sine-mode classification of a positive smooth harmonic
Dirichlet strip on the full time line. Higher coefficients vanish. -/
theorem positive_harmonic_corner_modes {R:OrbitPlane→ℝ}(hs:ContDiff ℝ ∞ R)
    (h0:∀t,R (t,0)=0) (hL:∀t,R (t,Real.pi/2)=0)
    (hpos:∀t θ,θ∈Ioo 0 (Real.pi/2)→0<R (t,θ))
    (hLap:∀t θ,θ∈Ioo 0 (Real.pi/2)→lap 1 R (t,θ)=0):
    ∃A≥0,∃B≥0,0<A+B∧
      (∀t,harmonicCornerSineMode R 1 t=A*Real.exp (2*t)+B*Real.exp (-2*t))∧
      ∀k:ℕ,2≤k→∀t,harmonicCornerSineMode R k t=0:=by
  have hClosed:∀t θ,θ∈Icc 0 (Real.pi/2)→lap 1 R (t,θ)=0:=by
    intro t θ hθ
    have hC:Continuous (fun θ:ℝ=>lap 1 R (t,θ)):=by
      change Continuous (fun θ:ℝ=>(1:ℝ)⁻¹^2*orbD 0 (orbD 0 R) (t,θ)+orbD 1 (orbD 1 R) (t,θ))
      exact (continuous_const.mul ((orbD_smooth (orbD_smooth hs 0) 0).continuous.comp
        (continuous_const.prodMk continuous_id))).add ((orbD_smooth (orbD_smooth hs 1) 1).continuous.comp
        (continuous_const.prodMk continuous_id))
    have he:EqOn (fun θ=>lap 1 R (t,θ)) (fun _=>0) (Ioo 0 (Real.pi/2)):=hLap t
    have hE:=he.closure hC continuous_const
    rw [closure_Ioo (by positivity : 0<Real.pi/2).ne] at hE
    exact hE hθ
  have hex (k:ℕ) (hk:0<k):∃A B:ℝ,∀t,harmonicCornerSineMode R k t=A*Real.exp (2*(k:ℝ)*t)+B*Real.exp (-(2*(k:ℝ))*t):=
    line_second_mul_expansion (show 0<2*(k:ℝ) by positivity)
      (harmonicCornerSineMode_hasDerivAt hs k) (harmonicCornerSineMode_equation hs h0 hL hClosed k)
  obtain ⟨A,B,H⟩:=hex 1 (by norm_num)
  have H':∀t,harmonicCornerSineMode R 1 t=A*Real.exp (2*t)+B*Real.exp (-2*t):=by
    simpa only [Nat.cast_one,mul_one] using H
  have hp:=fun t=>(positive_harmonic_corner_mode_domination hs.continuous h0 hL hpos 1 t).1
  obtain ⟨hA,hB⟩:=positive_exp_coeff (by norm_num : (0:ℝ)<2) H' hp
  refine ⟨A,hA,B,hB,?_,H',?_⟩
  · have h:=H' 0
    simp at h
    linarith [hp 0]
  intro k hk
  obtain ⟨C,D,Hk⟩:=hex k (by omega)
  exact dominated_higher_exp_zero (by norm_num : (0:ℝ)<2) (show 2*(k:ℝ)>2 by exact_mod_cast (show 2*k>2 by omega)) Hk H'
    (fun t=>(positive_harmonic_corner_mode_domination hs.continuous h0 hL hpos k t).2)

end TruthMines.Results.KerrDeSitterUniqueness
end
