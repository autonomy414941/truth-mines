/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonGraphStability
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonJacobiKernel
public import TruthMines.Results.KerrDeSitterUniqueness.NativeAreaOpticalTensor
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.ScalarIntervalDerivative
import Mathlib.Tactic

/-! # Genuine horizon-cap graph length and its second variation

The graph is an actual arc of the completed area metric, with the
same smooth density and Jacobi kernel as the entire horizon.
Restricting the integral to any compact polar interval retains its
literal first and second variations. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
namespace TruthMines.Results.KerrDeSitterUniqueness

def horizonCapGraphLength (S:Space)(x a b:ℝ)(d:ℝ→ℝ)(t:ℝ):ℝ:=
  ∫ y in a..b,graphKernel S x d (t,y)

def horizonCapIndex (S:Space)(x a b:ℝ)(d:ℝ→ℝ):ℝ:=
  ∫ y in a..b,meridianDensity S (x,y)*(deriv d y)^2+graphJacobiPotential S x y*(d y)^2

theorem horizonCapGraphLength_zero (S:Space)(x a b:ℝ)(d:ℝ→ℝ):
    horizonCapGraphLength S x a b d 0=∫y in a..b,meridianDensity S (x,y):=by
  simp [horizonCapGraphLength,graphKernel]

theorem horizonCapGraphLength_continuous (S:Space)(x a b:ℝ){d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d):
    Continuous (horizonCapGraphLength S x a b d):=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (μ:=volume) (f:=fun t y=>graphKernel S x d (t,y))
    (graphKernel_smooth S x hd).continuous a b

theorem horizonCapGraphLength_reflected (S:Space){x:ℝ}(hx:x=0∨x=Real.pi)
    (a b:ℝ)(d:ℝ→ℝ)(t:ℝ):
    horizonCapGraphLength S x a b d (-t)=horizonCapGraphLength S x a b d t:=by
  unfold horizonCapGraphLength
  apply intervalIntegral.integral_congr
  intro y _
  have V:meridianDensity S (x+(-t)*d y/S.μ,y)=meridianDensity S (x+t*d y/S.μ,y):=by
    unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
    change Real.sin y*S.v₀ (x+(-t)*d y/S.μ,y)*Real.exp (S.a (x+(-t)*d y/S.μ,y))=_
    rcases hx with e|e
    · subst x
      rw [show 0+(-t)*d y/S.μ=-(0+t*d y/S.μ) by ring,
        (S.v₀_reflected _ y).1,(S.a_reflected _ y).1]
    · subst x
      rw [show Real.pi+(-t)*d y/S.μ=2*Real.pi-(Real.pi+t*d y/S.μ) by ring,
        (S.v₀_reflected _ y).2.1,(S.a_reflected _ y).2.1]
  simp only [graphKernel]
  rw [V,neg_sq]

theorem horizonCapGraphLength_second_variation (S:Space)(x:ℝ){a b:ℝ}(hab:a≤b)
    {d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d):
    deriv (deriv (horizonCapGraphLength S x a b d)) 0=horizonCapIndex S x a b d:=by
  let K:=graphKernel S x d
  have hs:=graphKernel_smooth S x hd
  have hD (t:ℝ):HasDerivAt (horizonCapGraphLength S x a b d)
      (∫y in a..b,orbD 0 K (t,y)) t:=
    compactInterval_deriv isOpen_univ (mem_univ t) hab hs.continuous.continuousOn
      (orbD_smooth hs 0).continuous.continuousOn
      (fun r _ y _=>sliceX_hasDeriv hs r y)
  have hDD:HasDerivAt (fun t=>∫y in a..b,orbD 0 K (t,y))
      (∫y in a..b,orbD 0 (orbD 0 K) (0,y)) 0:=
    compactInterval_deriv isOpen_univ (mem_univ 0) hab
      (orbD_smooth hs 0).continuous.continuousOn
      (orbD_smooth (orbD_smooth hs 0) 0).continuous.continuousOn
      (fun r _ y _=>sliceX_hasDeriv (orbD_smooth hs 0) r y)
  rw [show deriv (horizonCapGraphLength S x a b d)=
    fun t=>∫y in a..b,orbD 0 K (t,y) from funext fun t=>(hD t).deriv,hDD.deriv]
  unfold horizonCapIndex
  apply intervalIntegral.integral_congr
  intro y _
  exact graphKernel_x_second_zero S x hd y

private theorem capDensity_nonneg (S:Space){p:OrbitPlane}(hp:p∈closedOrbitRect2):
    0≤meridianDensity S p:=by
  unfold meridianDensity TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  exact mul_nonneg (mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2)
    (vProfile_pos S p).le) (Real.exp_nonneg _)

/-- Actual graph arc on any ordered polar interval, without an
assumed intrinsic minimizing geodesic or a proxy for its length. -/
theorem horizonCapGraphDistance_le (S:Space)(T:GlobalTwist S)(x t:ℝ){a b:ℝ}
    (ha:0≤a)(hab:a≤b)(hb:b≤Real.pi){d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d)
    (hin:∀y∈Icc a b,x+t*d y/S.μ∈Icc 0 Real.pi):
    finiteAreaDistance S.μ (nativeAreaFields S T) closedOrbitRect2
      (x+t*d a/S.μ,a) (x+t*d b/S.μ,b)≤horizonCapGraphLength S x a b d t:=by
  let F:=nativeAreaFields S T
  let D:=closedOrbitRect2
  let len:=b-a
  have hl:0≤len:=sub_nonneg.mpr hab
  have eq:completionDensity F=meridianDensity S:=rfl
  have WC:ContinuousOn (completionDensity F) D:=by rw [eq];exact (meridianDensity_smooth S).continuous.continuousOn
  let η:=fun s:ℝ=>a+len*s
  let γ:=fun s:ℝ=>(x+t*d (η s)/S.μ,η s)
  have ηs:ContDiff ℝ ∞ η:=contDiff_const.add (contDiff_const.mul contDiff_id)
  have γs:ContDiff ℝ ∞ γ:=
    (contDiff_const.add ((contDiff_const.mul (hd.comp ηs)).div_const _)).prodMk ηs
  have gy(s:ℝ)(hs:s∈Icc (0:ℝ) 1):η s∈Icc a b:=by
    have H:=mul_nonneg hl hs.1
    have H':=mul_le_mul_of_nonneg_left hs.2 hl
    dsimp [η,len] at H H' ⊢
    constructor <;> linarith
  have γD:MapsTo γ (Icc 0 1) D:=fun s hs=>⟨hin _ (gy s hs),
    ha.trans (gy s hs).1,(gy s hs).2.trans hb⟩
  have reg:∀s∈Icc (0:ℝ) 1,ContDiffAt ℝ 1 γ s:=
    fun s _=>γs.contDiffAt.of_le (by simp)
  have γd(s:ℝ):HasDerivAt γ (t*(deriv d (η s)*len)/S.μ,len) s:=by
    have h1:HasDerivAt η len s:=by
      simpa [η] using ((hasDerivAt_id s).const_mul len).const_add a
    have h2:HasDerivAt (fun r:ℝ=>d (η r)) (deriv d (η s)*len) s:=
      ((hd.differentiable (by simp) (η s)).hasDerivAt).comp s h1
    exact (((h2.const_mul t).div_const S.μ).const_add x).prodMk h1
  have speed(s:ℝ)(hs:s∈Icc (0:ℝ) 1):
      areaSpeed S.μ F (γ s) (deriv γ s)=len*graphKernel S x d (t,η s):=by
    rw [(γd s).deriv]
    unfold areaSpeed
    rw [eq,abs_of_nonneg (capDensity_nonneg S (γD hs))]
    dsimp only [γ,graphKernel]
    have E:S.μ*(t*(deriv d (η s)*len)/S.μ)=len*(t*deriv d (η s)):=by
      field_simp [S.μ_pos.ne']
    rw [E,show (len*(t*deriv d (η s)))^2+len^2=
      len^2*(1+t^2*(deriv d (η s))^2) by ring,
      Real.sqrt_mul (sq_nonneg len),Real.sqrt_sq hl]
    ring
  have A:areaArcLength S.μ F γ=ENNReal.ofReal (horizonCapGraphLength S x a b d t):=by
    have J:(∫ s in (0:ℝ)..1,areaSpeed S.μ F (γ s) (deriv γ s)) =
        ∫s in (0:ℝ)..1,len*graphKernel S x d (t,η s):=
      intervalIntegral.integral_congr (fun s hs=>speed s (by simpa [uIcc_of_le (zero_le_one: (0:ℝ)≤1)] using hs))
    rw [areaArcLength_eq_integral S.μ F WC reg γD,J,intervalIntegral.integral_const_mul]
    congr 1
    unfold horizonCapGraphLength
    have H:=intervalIntegral.smul_integral_comp_mul_left
      (a:=0) (b:=1) (fun y=>graphKernel S x d (t,a+y)) len
    simp only [mul_zero,mul_one,smul_eq_mul] at H
    have H2:=intervalIntegral.integral_comp_add_left (f:=fun y=>graphKernel S x d (t,y))
      (a:=0) (b:=len) a
    have E:a+len=b:=by dsimp [len];ring
    simpa [η,E] using H.trans H2
  have n:0≤horizonCapGraphLength S x a b d t:=by
    unfold horizonCapGraphLength
    apply intervalIntegral.integral_nonneg hab
    intro y hy
    exact mul_nonneg (capDensity_nonneg S ⟨hin y hy,ha.trans hy.1,hy.2.trans hb⟩)
      (Real.sqrt_nonneg _)
  have hlen:=areaDistance_le (HasAreaChain.arc (μ:=S.μ) (F:=F) γ reg γD)
  rw [A] at hlen
  have dlen:finiteAreaDistance S.μ F D (γ 0) (γ 1)≤horizonCapGraphLength S x a b d t:=by
    simpa only [finiteAreaDistance, ENNReal.toReal_ofReal n] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen
  have hγ0:γ 0=(x+t*d a/S.μ,a):=by simp [γ,η]
  have hγ1:γ 1=(x+t*d b/S.μ,b):=by
    have E:a+len=b:=by dsimp [len];ring
    simp [γ,η,E]
  simpa only [hγ0,hγ1] using dlen

theorem horizonCapIndex_split (S:Space)(x y:ℝ){d:ℝ→ℝ}(hd:ContDiff ℝ ∞ d):
    horizonCapIndex S x 0 y d+horizonCapIndex S x y Real.pi d=horizonGraphIndex S x d:=by
  let F:=fun z=>meridianDensity S (x,z)*(deriv d z)^2+graphJacobiPotential S x z*(d z)^2
  have hF:Continuous F:=
    (((meridianDensity_smooth S).continuous.comp (continuous_const.prodMk continuous_id)).mul
      ((contDiff_infty_iff_deriv.mp hd).2.continuous.pow 2)).add
        ((graphJacobiPotential_smooth S x).continuous.mul (hd.continuous.pow 2))
  exact intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable 0 y)
    (hF.intervalIntegrable y Real.pi)

end TruthMines.Results.KerrDeSitterUniqueness
end
