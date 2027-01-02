module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.WarpedLapseIndex
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LapseNumericalConstants
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-! # Universal lower lapse from the true sine index test

The lower lapse bound only needs a minimizing segment toward the
nearest axis. On this segment, the already-proved interior
logarithmic gradient controls the lapse; the weighted sine index
test then gives the numerical Myers constant without a global
completeness assertion about the degenerate metric. -/
@[expose] public noncomputable section
open Set MeasureTheory Real
open scoped Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

theorem logarithmic_segment_upper {d t c:ℝ}(d0:0<d)(t0:0<t)(t1:t<1)(c0:0≤c)
    {V w:ℝ→ℝ}
    (vc:ContinuousOn V (Icc 0 (t*d)))(positive:∀s∈Icc 0 (t*d),0<V s)
    (logd:∀s∈Ioo 0 (t*d),HasDerivAt (fun s=>Real.log (V s)) (w s) s)
    (grad:∀s∈Ioo 0 (t*d),w s≤c/(d-s)):
    ∀s∈Icc 0 (t*d),V s≤V 0*(1-t)^(-c) := by
  have R:0≤t*d:=mul_nonneg t0.le d0.le
  have den(s:ℝ)(hs:s∈Icc 0 (t*d)):0<d-s:=by
    have h:=mul_lt_mul_of_pos_right t1 d0
    linarith only [hs.2,h]
  let G:=fun s=>Real.log (V s)+c*Real.log (d-s)
  have cs:ContinuousOn (fun s:ℝ=>d-s) (Icc 0 (t*d)):=continuous_const.sub continuous_id |>.continuousOn
  have C:ContinuousOn G (Icc 0 (t*d)):=
    (vc.log (fun s hs=>(positive s hs).ne')).add
      (continuousOn_const.mul (cs.log (fun s hs=>(den s hs).ne')))
  have anti:AntitoneOn G (Icc 0 (t*d)):=by
    have dG(s:ℝ)(hs:s∈Ioo 0 (t*d)):HasDerivAt G (w s+c*((-1)/(d-s))) s:=
      (logd s hs).add ((((hasDerivAt_id s).const_sub d).log (den s (Ioo_subset_Icc_self hs)).ne').const_mul c)
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) C
    · intro s hs
      rw [interior_Icc] at hs
      exact (dG s hs).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      rw [(dG s hs).deriv]
      calc _ = w s-c/(d-s):=by ring
           _≤0:=sub_nonpos.mpr (grad s hs)
  intro s hs
  have z0:(0:ℝ)∈Icc 0 (t*d):=⟨le_rfl,R⟩
  have I:=anti z0 hs hs.1
  change Real.log (V s)+c*Real.log (d-s)≤Real.log (V 0)+c*Real.log (d-0) at I
  rw [sub_zero] at I
  have p:1-t>0:=sub_pos.mpr t1
  have sden:d*(1-t)≤d-s:=by nlinarith only [hs.2]
  have cL:=mul_le_mul_of_nonneg_left (Real.strictMonoOn_log.monotoneOn
    (show d*(1-t)∈Ioi (0:ℝ) from mul_pos d0 p) (den s hs) sden) c0
  rw [Real.log_mul d0.ne' p.ne'] at cL
  have L:Real.log (V s)≤Real.log (V 0)+(-c)*Real.log (1-t):=by linarith only [I,cL]
  have E:=Real.exp_le_exp.mpr L
  rw [Real.exp_log (positive s hs),Real.exp_add,Real.exp_log (positive 0 z0)] at E
  rw [Real.rpow_def_of_pos p]
  simpa [mul_comm (-c)] using E

/-- Both integrals are exact, not numerical quadrature. -/
theorem sine_index_integrals {r:ℝ}(r0:0<r):
    (∫s in (0:ℝ)..r,Real.sin (Real.pi/r*s)^2)=r/2 ∧
    (∫s in (0:ℝ)..r,(Real.pi/r*Real.cos (Real.pi/r*s))^2)=Real.pi^2/(2*r) := by
  let k:=Real.pi/r
  have k0:0<k:=div_pos Real.pi_pos r0
  have kr:k*r=Real.pi:=by dsimp [k];field_simp [r0.ne']
  have Ic:(∫s in (0:ℝ)..r,Real.cos (k*s)^2)=r/2:=by
    have h:=intervalIntegral.smul_integral_comp_mul_left
      (f:=fun u=>Real.cos u^2) (c:=k) (a:=(0:ℝ)) (b:=r)
    rw [mul_zero,kr,integral_cos_sq] at h
    simp [Real.sin_pi,Real.sin_zero,Real.cos_zero,Real.cos_pi,smul_eq_mul] at h
    change k*(∫s in (0:ℝ)..r,Real.cos (k*s)^2)=Real.pi/2 at h
    apply (mul_left_cancel₀ k0.ne')
    rw [h]
    linarith only [kr]
  have Is:(∫s in (0:ℝ)..r,Real.sin (k*s)^2)=r/2:=by
    have h:=intervalIntegral.smul_integral_comp_mul_left
      (f:=fun u=>Real.sin u^2) (c:=k) (a:=(0:ℝ)) (b:=r)
    rw [mul_zero,kr,integral_sin_sq] at h
    simp [Real.sin_pi,Real.sin_zero,Real.cos_zero,Real.cos_pi,smul_eq_mul] at h
    change k*(∫s in (0:ℝ)..r,Real.sin (k*s)^2)=Real.pi/2 at h
    apply (mul_left_cancel₀ k0.ne')
    rw [h]
    linarith only [kr]
  constructor
  · exact Is
  · change ∫s in (0:ℝ)..r,(k*Real.cos (k*s))^2=_
    simp_rw [mul_pow]
    rw [intervalIntegral.integral_const_mul,Ic]
    dsimp [k]
    field_simp [r0.ne']

theorem sine_index_lapse_lower {Λ r M:ℝ}(Λ0:0<Λ)(r0:0<r)(M0:0<M)
    {V w:ℝ→ℝ}
    (V0:∀s∈Icc 0 r,0<V s)(Vupper:∀s∈Icc 0 r,V s≤M)
    (vC:ContinuousOn V (Icc 0 r))(wC:ContinuousOn w (Icc 0 r))
    (index:(∫s in (0:ℝ)..r,(w s^2+Λ/(V s)^2)*Real.sin (Real.pi/r*s)^2)≤
      ∫s in (0:ℝ)..r,(Real.pi/r*Real.cos (Real.pi/r*s))^2):
    Real.sqrt Λ*r/Real.pi≤M := by
  let f:=fun s=>Real.sin (Real.pi/r*s)^2
  have cf:ContinuousOn f (Icc 0 r):=((Real.continuous_sin.comp (continuous_const.mul continuous_id)).pow 2).continuousOn
  have CG:ContinuousOn (fun s=>(w s^2+Λ/(V s)^2)*f s) (Icc 0 r):=
    (((wC.pow 2).add (continuousOn_const.div (vC.pow 2) (fun s hs=>pow_ne_zero _ (V0 s hs).ne'))).mul cf)
  have I: (∫s in (0:ℝ)..r,(Λ/M^2)*f s)≤∫s in (0:ℝ)..r,(w s^2+Λ/(V s)^2)*f s :=by
    apply intervalIntegral.integral_mono_on r0.le ((cf.const_mul _).intervalIntegrable_of_Icc r0.le) (CG.intervalIntegrable_of_Icc r0.le)
    intro s hs
    have h:(V s)^2≤M^2:=pow_le_pow_left₀ (V0 s hs).le (Vupper s hs) 2
    have a:Λ/M^2≤Λ/(V s)^2:=div_le_div_of_nonneg_left Λ0.le (sq_pos_of_pos (V0 s hs)) h
    exact mul_le_mul_of_nonneg_right (a.trans (le_add_of_nonneg_left (sq_nonneg (w s)))) (sq_nonneg _)
  obtain ⟨Is,Ic⟩:=sine_index_integrals r0
  rw [intervalIntegral.integral_const_mul,show (∫s in (0:ℝ)..r,f s)=r/2 from Is] at I
  rw [Ic] at index
  have H:=I.trans index
  have J:Λ*r^2≤M^2*Real.pi^2:=by
    calc Λ*r^2=(Λ/M^2*(r/2))*(2*r*M^2):=by field_simp [M0.ne']
         _≤(Real.pi^2/(2*r))*(2*r*M^2):=mul_le_mul_of_nonneg_right H (by positivity)
         _=M^2*Real.pi^2:=by field_simp [r0.ne']
  have S:Real.sqrt Λ*r≤M*Real.pi:=by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,Real.sq_sqrt Λ0.le,mul_pow]
    exact J
  exact (div_le_iff₀ Real.pi_pos).mpr S

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
