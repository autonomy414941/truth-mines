module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.HardyUpper
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.AxisLapseNormalization
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.LapseNumericalConstants
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic

/-! # Logarithmic change of variables in the actual minimizing index.

For a positive axial radius V along a regular part of a minimizing
area meridian, the index inequality for w=log V is transported by
s=d exp x, with test phi(s)=sqrt(s) chi(log(s/d)). The endpoint term
integrates to zero exactly. The strut-free asymptotic and the
previous smooth Hardy taper then give the explicit global upper
constant. -/
@[expose] public noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Interval
namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

def logAxisProfile (V:ℝ→ℝ)(d:ℝ)(x:ℝ):ℝ:=
  Real.log (V (d*Real.exp x))-(1/2)*Real.log (2*(d*Real.exp x))

theorem logarithmic_index_change {V:ℝ→ℝ}{D d a:ℝ}(d0:0<d)(dD:d<D)(a0:a<0)
    (positive:∀s∈Ioo 0 D,0<V s)(smooth:∀s∈Ioo 0 D,ContDiffAt ℝ ∞ V s)
    (idx:∀ (l r:ℝ), 0 < l → l ≤ r → r < D → ∀ (φ:ℝ→ℝ), ContDiffOn ℝ ∞ φ (Ioo 0 D) →
      φ l=0→φ r=0→(∫s in l..r,(deriv (fun s=>Real.log (V s)) s)^2*φ s^2)≤
        ∫s in l..r,(deriv φ s)^2)
    {χ:ℝ→ℝ}(χs:ContDiff ℝ ∞ χ)(χa:χ a=0)(χ0:χ 0=0):
    (∫x in a..(0:ℝ),((deriv (logAxisProfile V d) x)^2+
      deriv (logAxisProfile V d) x)*χ x^2)≤∫x in a..(0:ℝ),(deriv χ x)^2 := by
  let f:=fun x:ℝ=>d*Real.exp x
  let w:=fun s:ℝ=>Real.log (V s)
  let h:=logAxisProfile V d
  let φ:=fun s:ℝ=>Real.sqrt s*χ (Real.log (s/d))
  have f0(x:ℝ):0<f x:=mul_pos d0 (Real.exp_pos _)
  have df(x:ℝ):HasDerivAt f (f x) x:=by simpa only [f,mul_one] using (Real.hasDerivAt_exp x).const_mul d
  have f1:f 0=d:=by simp [f]
  have fm(x:ℝ)(hx:x∈Icc a 0):f x∈Icc (f a) d:=by
    refine ⟨mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx.1) d0.le,?_⟩
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hx.2) d0.le).trans_eq (mul_one _)
  have sf(s:ℝ)(hs:s∈Icc (f a) d):s∈Ioo 0 D:=⟨(f0 a).trans_le hs.1,hs.2.trans_lt dD⟩
  have wreg(s:ℝ)(hs:s∈Icc (f a) d):ContDiffAt ℝ ∞ w s:=(smooth _ (sf s hs)).log (positive _ (sf s hs)).ne'
  have wc:ContinuousOn (deriv w) (Icc (f a) d):=fun s hs=>
    ((wreg s hs).derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have φreg(s:ℝ)(hs:s∈Icc (f a) d):ContDiffAt ℝ ∞ φ s:=by
    have s0:= (sf s hs).1
    have t0:0<s/d:=div_pos s0 d0
    exact (Real.contDiffAt_sqrt s0.ne').mul (χs.contDiffAt.comp s ((contDiffAt_id.div_const d).log t0.ne'))
  have φc:ContinuousOn (deriv φ) (Icc (f a) d):=fun s hs=>
    ((φreg s hs).derivWithin (m:=∞) (by simp)).continuousAt.continuousWithinAt
  have logf(x:ℝ):Real.log (f x/d)=x:=by rw [show f x/d=Real.exp x by dsimp [f];field_simp [d0.ne'],Real.log_exp]
  have φf(x:ℝ):φ (f x)=Real.sqrt (f x)*χ x:=by simp only [φ,logf]
  have φa:φ (f a)=0:=by rw [φf,χa,mul_zero]
  have φd:φ d=0:=by rw [←f1,φf,χ0,mul_zero]
  have fAD:f a≤d:=(fm a ⟨le_rfl,a0.le⟩).2
  have φsmooth:ContDiffOn ℝ ∞ φ (Ioo 0 D):=by
    intro s hs
    have s0:0<s:=hs.1
    have t0:0<s/d:=div_pos s0 d0
    exact ((Real.contDiffAt_sqrt s0.ne').mul (χs.contDiffAt.comp s ((contDiffAt_id.div_const d).log t0.ne'))).contDiffWithinAt
  have I:=idx (f a) d (f0 a) fAD dD φ φsmooth φa φd
  have dφ(s:ℝ)(hs:s∈Icc (f a) d):
      deriv φ s=(deriv χ (Real.log (s/d))+χ (Real.log (s/d))/2)/Real.sqrt s:=by
    have s0:0<s:=(sf s hs).1
    have den:Real.sqrt s≠0:=(Real.sqrt_pos.2 s0).ne'
    have H:HasDerivAt (fun s:ℝ=>Real.log (s/d)) s⁻¹ s:=by
      convert (((hasDerivAt_id s).div_const d).log (div_ne_zero s0.ne' d0.ne')) using 1
      simp only [id_eq]
      field_simp [s0.ne',d0.ne']
      rfl
    have dχ:=((χs.differentiable (by simp) _).hasDerivAt.comp s H)
    have d:= (Real.hasDerivAt_sqrt s0.ne').mul dχ
    change HasDerivAt φ _ s at d
    rw [d.deriv]
    simp only [Function.comp_apply]
    field_simp [s0.ne',den]
    rw [Real.sq_sqrt s0.le]
    ring
  have dh(x:ℝ)(hx:x∈Icc a 0):deriv h x=f x*deriv w (f x)-1/2:=by
    have dW:=((wreg _ (fm x hx)).differentiableAt (by simp)).hasDerivAt.comp x (df x)
    have dl:HasDerivAt (fun x=>Real.log (2*f x)) 1 x:=by
      convert (((df x).const_mul 2).log (mul_ne_zero (by norm_num) (f0 x).ne')) using 1
      field_simp [(f0 x).ne']
    have E:=dW.sub (dl.const_mul (1/2))
    change HasDerivAt h _ x at E
    rw [E.deriv];ring
  have fu:∀x∈uIcc a 0,HasDerivAt f (f x) x:=fun x _=>df x
  have fc:ContinuousOn f (uIcc a 0):=(continuous_const.mul Real.continuous_exp).continuousOn
  have img:f '' uIcc a 0⊆Icc (f a) d:=by
    rintro s ⟨x,hx,rfl⟩
    rw [uIcc_of_le a0.le] at hx
    exact fm x hx
  have φC:ContinuousOn φ (Icc (f a) d):=fun s hs=>(φreg s hs).continuousAt.continuousWithinAt
  have A:=intervalIntegral.integral_comp_mul_deriv' fu fc (((wc.pow 2).mul (φC.pow 2)).mono img)
  have B:=intervalIntegral.integral_comp_mul_deriv' fu fc ((φc.pow 2).mono img)
  rw [f1] at A B
  change (∫s in f a..d,((deriv w)^2*φ^2) s)≤∫s in f a..d,((deriv φ)^2) s at I
  rw [←A,←B] at I
  have L(x:ℝ)(hx:x∈uIcc a 0):
      ((fun s=>(deriv w s)^2*φ s^2) ∘ f) x*f x=
        (deriv h x+1/2)^2*χ x^2:=by
    have hx':x∈Icc a 0:=by rwa [uIcc_of_le a0.le] at hx
    dsimp only [Function.comp_apply]
    rw [φf,dh x hx',mul_pow,Real.sq_sqrt (f0 x).le]
    ring
  have R(x:ℝ)(hx:x∈uIcc a 0):
      (((fun s=>(deriv φ s)^2) ∘ f) x)*f x=(deriv χ x+χ x/2)^2:=by
    have hx':x∈Icc a 0:=by rwa [uIcc_of_le a0.le] at hx
    dsimp only [Function.comp_apply]
    rw [dφ _ (fm x hx'),logf,div_pow,Real.sq_sqrt (f0 x).le]
    field_simp [(f0 x).ne']
  change (∫x in a..(0:ℝ),((fun s=>(deriv w s)^2*φ s^2) ∘ f) x*f x)≤
    ∫x in a..(0:ℝ),((fun s=>(deriv φ s)^2) ∘ f) x*f x at I
  rw [intervalIntegral.integral_congr L,intervalIntegral.integral_congr R] at I
  have hC:ContinuousOn (deriv h) (Icc a 0):=by
    have E:ContinuousOn (fun x=>f x*deriv w (f x)-1/2) (Icc a 0):=
      ((continuous_const.mul Real.continuous_exp).continuousOn.mul
        (wc.comp (continuous_const.mul Real.continuous_exp).continuousOn fm)).sub continuousOn_const
    exact E.congr fun x hx=>dh x hx
  have χC:ContinuousOn (deriv χ) (Icc a 0):=
    (χs.continuous_deriv (by simp)).continuousOn
  let A₀:=fun x=>((deriv h x)^2+deriv h x)*χ x^2
  let B₀:=fun x=>(1/4)*χ x^2
  let C₀:=fun x=>(deriv χ x)^2
  let X₀:=fun x=>χ x*deriv χ x
  have AC:ContinuousOn A₀ (Icc a 0):=((hC.pow 2).add hC).mul (χs.continuous.continuousOn.pow 2)
  have BC:ContinuousOn B₀ (Icc a 0):=(χs.continuous.continuousOn.pow 2).const_mul _
  have CC:ContinuousOn C₀ (Icc a 0):=χC.pow 2
  have XC:ContinuousOn X₀ (Icc a 0):=χs.continuous.continuousOn.mul χC
  have XZ:(∫x in a..(0:ℝ),X₀ x)=0:=by
    have E:=intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f:=fun x=>χ x^2/2) (f':=X₀)
      (fun x hx=>by
        have h:=((χs.differentiable (by simp) x).hasDerivAt.pow 2).div_const 2
        convert h using 1;dsimp [X₀];ring)
      (XC.intervalIntegrable_of_Icc a0.le)
    rwa [χ0,χa,zero_pow (by norm_num:2≠0),zero_div,sub_zero] at E
  have E₁:(∫x in a..(0:ℝ),(deriv h x+1/2)^2*χ x^2)=
      (∫x in a..(0:ℝ),A₀ x)+(∫x in a..(0:ℝ),B₀ x):=by
    rw [←intervalIntegral.integral_add (AC.intervalIntegrable_of_Icc a0.le) (BC.intervalIntegrable_of_Icc a0.le)]
    apply intervalIntegral.integral_congr;intro x hx;dsimp [A₀,B₀];ring
  have E₂:(∫x in a..(0:ℝ),(deriv χ x+χ x/2)^2)=
      (∫x in a..(0:ℝ),C₀ x)+(∫x in a..(0:ℝ),B₀ x)+(∫x in a..(0:ℝ),X₀ x):=by
    rw [←intervalIntegral.integral_add (CC.intervalIntegrable_of_Icc a0.le) (BC.intervalIntegrable_of_Icc a0.le)]
    change (∫x in a..(0:ℝ),(deriv χ x+χ x/2)^2)=
      (∫x in a..(0:ℝ),(C₀+B₀) x)+(∫x in a..(0:ℝ),X₀ x)
    rw [←intervalIntegral.integral_add ((CC.add BC).intervalIntegrable_of_Icc a0.le) (XC.intervalIntegrable_of_Icc a0.le)]
    apply intervalIntegral.integral_congr;intro x hx;dsimp [C₀,B₀,X₀];ring
  rw [E₁,E₂,XZ,add_zero] at I
  exact le_of_add_le_add_right I

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
