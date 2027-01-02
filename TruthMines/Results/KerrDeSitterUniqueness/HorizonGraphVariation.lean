/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
public import TruthMines.Core.MeasureTheory.CompactKernelDerivative
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-! # Native horizon graph length and its quadratic variation

The actual weighted orbit metric has meridian length density
`V * exp a`. The graph `x + t*d(y)/μ` has precisely the flat arclength
factor below; no abstract Jacobi form is substituted for the metric.
The expression with the second derivative of the regular density
is valid even at the polar endpoints. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped ContDiff Interval Topology
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness

def meridianDensity (S : Space) (p : OrbitPlane) : ℝ :=
  S.V p * Real.exp (S.a p)

theorem meridianDensity_smooth (S : Space) : ContDiff ℝ ∞ (meridianDensity S) :=
  (V_smooth S).mul (Real.contDiff_exp.comp S.a_smooth)

def graphKernel (S : Space) (x : ℝ) (d : ℝ→ℝ) (q : OrbitPlane) : ℝ :=
  meridianDensity S (x+q.1*d q.2/S.μ,q.2) *
    Real.sqrt (1+q.1^2*(deriv d q.2)^2)

def graphArea (S : Space) (x : ℝ) (d : ℝ→ℝ) (t : ℝ) : ℝ :=
  2*Real.pi * ∫ y in (0:ℝ)..Real.pi, graphKernel S x d (t,y)

/-- Second variation divided by the axial period; the derivative of
the smooth density, rather than the singular logarithmic potential,
gives its closed-interval form. -/
def horizonGraphIndex (S : Space) (x : ℝ) (d : ℝ→ℝ) : ℝ :=
  ∫ y in (0:ℝ)..Real.pi,
    meridianDensity S (x,y)*(deriv d y)^2 +
      S.μ⁻¹^2*orbD 0 (orbD 0 (meridianDensity S)) (x,y)*(d y)^2

theorem graphKernel_smooth (S : Space) (x : ℝ) {d : ℝ→ℝ}
    (hd : ContDiff ℝ ∞ d) : ContDiff ℝ ∞ (graphKernel S x d) := by
  have hd1 : ContDiff ℝ ∞ (deriv d) := (contDiff_infty_iff_deriv.mp hd).2
  have h1 : ContDiff ℝ ∞ (fun q:OrbitPlane => (x+q.1*d q.2/S.μ,q.2)) :=
    (contDiff_const.add ((contDiff_fst.mul (hd.comp contDiff_snd)).div_const _)).prodMk contDiff_snd
  have h2 : ContDiff ℝ ∞ (fun q:OrbitPlane => 1+q.1^2*(deriv d q.2)^2) :=
    contDiff_const.add ((contDiff_fst.pow 2).mul ((hd1.comp contDiff_snd).pow 2))
  exact ((meridianDensity_smooth S).comp h1).mul
    (h2.sqrt fun q => ne_of_gt (by positivity))

private theorem graphKernel_x_first (S : Space) (x : ℝ) (d : ℝ→ℝ)
    (t y : ℝ) :
    HasDerivAt (fun s => graphKernel S x d (s,y))
      ((orbD 0 (meridianDensity S) (x+t*d y/S.μ,y))*(d y/S.μ)*
        Real.sqrt (1+t^2*(deriv d y)^2) +
        meridianDensity S (x+t*d y/S.μ,y)*
          (t*(deriv d y)^2 / Real.sqrt (1+t^2*(deriv d y)^2))) t := by
  have hlin : HasDerivAt (fun s:ℝ=>x+s*d y/S.μ) (d y/S.μ) t := by
    convert ((hasDerivAt_id t).mul_const (d y/S.μ)).const_add x using 1
    · funext s
      simp
      ring
    · simp
  have hW := (sliceX_hasDeriv (meridianDensity_smooth S) (x+t*d y/S.μ) y).comp t hlin
  have h2 := (((hasDerivAt_id t).pow 2).mul_const ((deriv d y)^2)).const_add 1
  have hpos : 0 < 1+t^2*(deriv d y)^2 := by positivity
  have hroot := (Real.hasDerivAt_sqrt hpos.ne').comp t h2
  have H := hW.mul hroot
  convert H using 1
  · rfl
  · simp only [Function.comp_apply, Pi.pow_apply, id_eq, Nat.reduceSub, pow_one,
      Nat.cast_ofNat, mul_one]
    field_simp [(Real.sqrt_pos.2 hpos).ne']

theorem graphKernel_x_second_zero (S : Space) (x : ℝ) {d : ℝ→ℝ}
    (hd : ContDiff ℝ ∞ d) (y : ℝ) :
    orbD 0 (orbD 0 (graphKernel S x d)) (0,y) =
      meridianDensity S (x,y)*(deriv d y)^2 +
        S.μ⁻¹^2*orbD 0 (orbD 0 (meridianDensity S)) (x,y)*(d y)^2 := by
  let W:=meridianDensity S
  let b:=d y/S.μ
  let c:ℝ:=(deriv d y)^2
  let R:=fun t:ℝ=>Real.sqrt (1+t^2*c)
  have Rc(t:ℝ):0<R t := Real.sqrt_pos.2 (by dsimp [R,c]; positivity)
  have hR(t:ℝ):HasDerivAt R (t*c/R t) t := by
    have h:= (Real.hasDerivAt_sqrt (show 1+t^2*c≠0 by dsimp [c];positivity)).comp t
      ((((hasDerivAt_id t).pow 2).mul_const c).const_add 1)
    convert h using 1
    · funext s
      simp [R,Function.comp_apply,Pi.pow_apply]
    · simp only [R, id_eq, Nat.reduceSub, pow_one,Nat.cast_ofNat,mul_one]
      field_simp [(Real.sqrt_pos.2 (show 0<1+t^2*c by dsimp [c];positivity)).ne']
  have hlin(t:ℝ):HasDerivAt (fun s:ℝ=>x+s*b) b t := by
    simpa only [id_eq,one_mul] using ((hasDerivAt_id t).mul_const b).const_add x
  have dW(t:ℝ):HasDerivAt (fun s:ℝ=>W (x+s*b,y))
      (orbD 0 W (x+t*b,y)*b) t :=
    by
      have H := (sliceX_hasDeriv (meridianDensity_smooth S) (x+t*b) y).comp t (hlin t)
      exact H
  have dW1(t:ℝ):HasDerivAt (fun s:ℝ=>orbD 0 W (x+s*b,y))
      (orbD 0 (orbD 0 W) (x+t*b,y)*b) t :=
    by
      have H := (sliceX_hasDeriv (orbD_smooth (meridianDensity_smooth S) 0) (x+t*b) y).comp t (hlin t)
      exact H
  have firstEq(t:ℝ) :
      orbD 0 (graphKernel S x d) (t,y) =
        orbD 0 W (x+t*b,y)*b*R t + W (x+t*b,y)*(t*c/R t):=by
    have H := (sliceX_hasDeriv (graphKernel_smooth S x hd) t y).unique
      (graphKernel_x_first S x d t y)
    dsimp [W,b,c,R]
    simpa only [mul_div_assoc] using H
  have eq : (fun t=>orbD 0 (graphKernel S x d) (t,y)) =
      fun t=>orbD 0 W (x+t*b,y)*b*R t + W (x+t*b,y)*(t*c/R t) := funext firstEq
  have hrc := ((hasDerivAt_id (0:ℝ)).mul_const c).div (hR 0) (Rc 0).ne'
  have h2 := (((dW1 0).mul_const b).mul (hR 0)).add ((dW 0).mul hrc)
  have h1 := sliceX_hasDeriv (orbD_smooth (graphKernel_smooth S x hd) 0) 0 y
  rw [eq] at h1
  have H := h1.unique h2
  have R0:R 0=1 := by simp [R]
  rw [R0] at H
  simp only [zero_mul,add_zero,mul_one,one_pow,div_one] at H
  dsimp [W,b,c] at H
  rw [H]
  field_simp [S.μ_pos.ne']
  ring

private theorem interval_derivative {K:OrbitPlane→ℝ} (hK:ContDiff ℝ ∞ K) (t:ℝ) :
    HasDerivAt (fun r=>∫ y in (0:ℝ)..Real.pi,K (r,y))
      (∫ y in (0:ℝ)..Real.pi,orbD 0 K (t,y)) t := by
  let I := Icc (0:ℝ) Real.pi
  let : CompactSpace I := isCompact_iff_compactSpace.mp (show IsCompact I from isCompact_Icc)
  let μI : Measure I := volume.comap Subtype.val
  have hw : Integrable (fun _ : I => (1:ℝ)) μI := by
    have H : IntegrableOn (fun _ : ℝ => (1:ℝ)) I volume :=
      integrableOn_const (show volume I ≠ ⊤ from (show IsCompact I from isCompact_Icc).measure_lt_top.ne)
    exact (integrableOn_iff_comap_subtypeVal (show MeasurableSet I from measurableSet_Icc)).mp H
  let g : ℝ×I→ℝ:=fun q=>K (q.1,q.2.val)
  let D : ℝ×I→ℝ:=fun q=>orbD 0 K (q.1,q.2.val)
  have cg:Continuous g := hK.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have cd:Continuous D := (orbD_smooth hK 0).continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have H:=TruthMines.Core.MeasureTheory.integral_weightedKernel_hasDerivAt
    hw g D cg cd (fun r y=>sliceX_hasDeriv hK r y.val) t
  simp only [one_mul,g,D] at H
  have A(r:ℝ): (∫ y:I,K (r,y.val) ∂μI)= ∫ y in (0:ℝ)..Real.pi,K (r,y):=by
    dsimp [μI,I]
    exact (integral_subtype_comap measurableSet_Icc (fun y:ℝ=>K (r,y))).trans
      (by rw [intervalIntegral.integral_of_le Real.pi_pos.le,integral_Icc_eq_integral_Ioc])
  have B(r:ℝ): (∫ y:I,orbD 0 K (r,y.val) ∂μI)= ∫ y in (0:ℝ)..Real.pi,orbD 0 K (r,y):=by
    dsimp [μI,I]
    exact (integral_subtype_comap measurableSet_Icc (fun y:ℝ=>orbD 0 K (r,y))).trans
      (by rw [intervalIntegral.integral_of_le Real.pi_pos.le,integral_Icc_eq_integral_Ioc])
  rw [show (fun r=>∫y:I,K (r,y.val) ∂μI)=fun r=>∫y in (0:ℝ)..Real.pi,K (r,y) from funext A,B] at H
  exact H

theorem graphArea_second_variation (S : Space) (x : ℝ) {d:ℝ→ℝ} (hd:ContDiff ℝ ∞ d) :
    deriv (deriv (graphArea S x d)) 0 = 2*Real.pi*horizonGraphIndex S x d:=by
  have hs := graphKernel_smooth S x hd
  have E : deriv (graphArea S x d)=fun t=>2*Real.pi*∫y in (0:ℝ)..Real.pi,
      orbD 0 (graphKernel S x d) (t,y):=by
    funext t
    exact ((interval_derivative hs t).const_mul (2*Real.pi)).deriv
  rw [E,((interval_derivative (orbD_smooth hs 0) 0).const_mul (2*Real.pi)).deriv]
  congr 1
  apply intervalIntegral.integral_congr
  intro y _
  exact graphKernel_x_second_zero S x hd y

end TruthMines.Results.KerrDeSitterUniqueness
