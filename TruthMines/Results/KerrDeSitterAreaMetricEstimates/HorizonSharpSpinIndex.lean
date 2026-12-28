module

public import TruthMines.Results.KerrDeSitterAreaMetricEstimates.LocalMinimumSecond
public import TruthMines.Results.AxisymmetricHorizonBound.Meridian
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic

/-! # Sharp angular momentum bound from the complete horizon index form

The normalized cumulative area is used directly in the original angular
coordinate, including at both poles. The trial functions are positive
and smooth, and the exact derivative identity retains the twist term. -/
@[expose] public noncomputable section
open Set MeasureTheory
open scoped ContDiff Interval
namespace TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison

def horizonIndex (V a H : ℝ → ℝ) (Λ : ℝ) (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  V y*Real.exp (-a y)*(deriv f y-deriv a y*f y)^2 -
    Real.exp (-a y)*(deriv (deriv V) y+V y*deriv (deriv a) y+V y^3*H y^2/4+
      Λ*Real.exp (2*a y)*V y)*f y^2

private theorem smooth_deriv {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (deriv f) := (contDiff_infty_iff_deriv.mp hf).2

set_option maxRecDepth 4000 in
/-- Analytic index-form estimate on a closed meridian. No inverse coordinate
or division by the axial radius is needed at a pole. -/
theorem horizon_index_sharp_spin {V a H Y : ℝ → ℝ} {Λ J A : ℝ}
    (_hΛ : 0 < Λ) (hA : 0 < A)
    (vS : ContDiff ℝ ∞ V) (aS : ContDiff ℝ ∞ a) (hS : ContDiff ℝ ∞ H)
    (yS : ContDiff ℝ ∞ Y)
    (vN : ∀ y ∈ Icc (0:ℝ) Real.pi, 0 ≤ V y)
    (v0 : V 0 = 0) (vπ : V Real.pi = 0)
    (g0 : Real.exp (-a 0)*deriv V 0=1)
    (gπ : Real.exp (-a Real.pi)*deriv V Real.pi= -1)
    (y0 : Y 0= -4*J) (yπ : Y Real.pi=4*J)
    (twist : ∀ y ∈ Icc (0:ℝ) Real.pi, deriv Y y=V y^3*H y)
    (area : (∫ y in (0:ℝ)..Real.pi, V y*Real.exp (a y))=2*A)
    (stability : ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → (∀ y, 0<f y) →
      0≤∫ y in (0:ℝ)..Real.pi, horizonIndex V a H Λ f y) :
    Λ*A≤1 ∧ 4*J^2≤A^2*(1-Λ*A)*(1-Λ*A/3) := by
  let w := fun y => V y*Real.exp (a y)
  have wS : ContDiff ℝ ∞ w := vS.mul aS.exp
  let s := fun y : ℝ => -1+(∫ t in (0:ℝ)..y,w t)/A
  have sD (y:ℝ) : HasDerivAt s (w y/A) y := by
    have I := intervalIntegral.integral_hasDerivAt_right
      (wS.continuous.intervalIntegrable 0 y)
      wS.continuous.stronglyMeasurable.stronglyMeasurableAtFilter wS.continuous.continuousAt
    exact (I.div_const A).const_add (-1)
  have sS : ContDiff ℝ ∞ s := by
    refine contDiff_infty_iff_deriv.mpr ⟨fun y=>(sD y).differentiableAt,?_⟩
    rw [show deriv s=(fun y=>w y/A) from funext fun y=>(sD y).deriv]
    exact wS.div_const A
  have s0 : s 0= -1 := by simp [s]
  have sπ : s Real.pi=1 := by
    change -1+(∫ y in (0:ℝ)..Real.pi,V y*Real.exp (a y))/A=1
    rw [area];field_simp [hA.ne'];ring
  have quad (k:ℝ) : 0≤A-Λ*A^2-4*k*J+k^2*(A-Λ*A^2/3) := by
    let F := fun y => 1+k^2*s y^2
    let f := fun y=>Real.sqrt (F y)
    have Fp (y:ℝ) : 0<F y := by dsimp [F];positivity
    have fP (y:ℝ) : 0<f y := Real.sqrt_pos.2 (Fp y)
    have fSq (y:ℝ) : f y^2=F y := Real.sq_sqrt (Fp y).le
    have FD (y:ℝ) : HasDerivAt F (k^2*(2*s y*(w y/A))) y :=
      by
        have D := (((sD y).pow 2).const_mul (k^2)).const_add 1
        change HasDerivAt F _ y at D
        convert D using 1
        norm_num
    have FS : ContDiff ℝ ∞ F := contDiff_const.add (contDiff_const.mul (sS.pow 2))
    have fS : ContDiff ℝ ∞ f := FS.sqrt (fun y=>(Fp y).ne')
    have fD (y:ℝ) : deriv f y=k^2*s y*w y/(A*f y) := by
      rw [((FD y).sqrt (Fp y).ne').deriv]
      change _ / (2 * f y) = _
      field_simp [(fP y).ne',hA.ne']
    let G := fun y => Real.exp (-a y)*deriv V y*F y -
      (k^2/A)*s y*V y^2+V y*Real.exp (-a y)*deriv a y*F y+
        Λ*A*(s y+k^2*s y^3/3)
    have GS : ContDiff ℝ ∞ G :=
      ((((aS.neg.exp.mul (smooth_deriv vS)).mul FS).sub
        ((contDiff_const.mul sS).mul (vS.pow 2))).add
          (((vS.mul aS.neg.exp).mul (smooth_deriv aS)).mul FS)).add
            (contDiff_const.mul (sS.add ((contDiff_const.mul (sS.pow 3)).div_const 3)))
    have Jn : 0≤∫ y in (0:ℝ)..Real.pi,horizonIndex V a H Λ f y := stability f fS fP
    have point (y:ℝ)(hy:y∈Icc (0:ℝ) Real.pi):
        horizonIndex V a H Λ f y≤ -deriv G y-(k/A)*deriv Y y := by
      have dv : HasDerivAt V (deriv V y) y := (vS.differentiable (by simp) y).hasDerivAt
      have da : HasDerivAt a (deriv a y) y := (aS.differentiable (by simp) y).hasDerivAt
      have dv' : HasDerivAt (deriv V) (deriv (deriv V) y) y :=
        ((smooth_deriv vS).differentiable (by simp) y).hasDerivAt
      have da' : HasDerivAt (deriv a) (deriv (deriv a) y) y :=
        ((smooth_deriv aS).differentiable (by simp) y).hasDerivAt
      have Gd := ((((da.neg.exp.mul dv').mul (FD y)).sub
        (((sD y).const_mul (k^2/A)).mul (dv.pow 2))).add
          (((dv.mul da.neg.exp).mul da').mul (FD y))).add
            (((sD y).add ((((sD y).pow 3).const_mul (k^2)).div_const 3)).const_mul (Λ*A))
      have Gde := Gd.deriv
      change deriv G y=_ at Gde
      have exp2 : Real.exp (2*a y)=Real.exp (a y)^2 := by rw [show 2*a y=a y+a y by ring,Real.exp_add];ring
      have P : horizonIndex V a H Λ f y + deriv G y =
          -(k^2*V y^3*Real.exp (a y)/(A^2*F y)+V y^3*H y^2*Real.exp (-a y)*F y/4) := by
        have E : (deriv f y-deriv a y*f y)^2 =
            (k^2*s y*w y/A)^2/F y-2*deriv a y*(k^2*s y*w y/A)+deriv a y^2*F y := by
          rw [fD,←fSq y]
          have ff: f y≠0:=(fP y).ne'
          have EE:k^2*s y*w y/(A*f y)=(k^2*s y*w y/A)/f y:=by field_simp [hA.ne',ff]
          rw [EE]
          generalize k^2*s y*w y/A=t
          generalize deriv a y=d
          generalize f y=r at ff ⊢
          field_simp [ff]
          ring
        rw [horizonIndex,E,fSq,Gde,exp2]
        simp only [Pi.mul_apply,Pi.pow_apply,Pi.neg_apply,w]
        rw [Real.exp_neg]
        have FId : F y=1+k^2*s y^2:=rfl
        have ff: F y≠0:=(Fp y).ne'
        generalize V y=v0
        generalize deriv V y=v1
        generalize deriv (deriv V) y=v2
        generalize deriv a y=a1
        generalize deriv (deriv a) y=a2
        generalize H y=h
        generalize he:Real.exp (a y)=ee
        generalize s y=s0 at FId ⊢
        generalize F y=ff0 at FId ff ⊢
        have e0:ee≠0:=he ▸ (Real.exp_pos (a y)).ne'
        rw [FId] at ff ⊢
        field_simp [hA.ne',ff,e0]
        ring
      have square : 0≤V y^3*Real.exp (-a y)/F y*(k*Real.exp (a y)/A-F y*H y/2)^2 := by
        exact mul_nonneg (div_nonneg (mul_nonneg (pow_nonneg (vN y hy) _) (Real.exp_nonneg _)) (Fp y).le) (sq_nonneg _)
      have squareEq :
          V y^3*Real.exp (-a y)/F y*(k*Real.exp (a y)/A-F y*H y/2)^2 =
          k^2*V y^3*Real.exp (a y)/(A^2*F y)+V y^3*H y^2*Real.exp (-a y)*F y/4-
            (k/A)*deriv Y y := by
        rw [twist y hy,Real.exp_neg]
        field_simp [hA.ne',(Fp y).ne',(Real.exp_pos (a y)).ne']
        ring
      rw [squareEq] at square
      linarith only [P,square]
    have Jc : Continuous (horizonIndex V a H Λ f) := by
      unfold horizonIndex
      exact (vS.continuous.mul aS.neg.exp.continuous |>.mul
        (((smooth_deriv fS).continuous.sub ((smooth_deriv aS).continuous.mul fS.continuous)).pow 2)).sub
        (aS.neg.exp.continuous.mul ((((smooth_deriv (smooth_deriv vS)).continuous.add
          (vS.continuous.mul (smooth_deriv (smooth_deriv aS)).continuous)).add
            (((vS.continuous.pow 3).mul (hS.continuous.pow 2)).div_const 4)).add
              ((((contDiff_const (c:=(2:ℝ))).mul aS).exp.continuous.const_mul Λ).mul vS.continuous)) |>.mul (fS.continuous.pow 2))
    have GC := (smooth_deriv GS).continuous
    have YC := (smooth_deriv yS).continuous
    have bound := intervalIntegral.integral_mono_on (μ:=volume) Real.pi_pos.le
      (Jc.intervalIntegrable 0 Real.pi)
      ((GC.neg.sub (YC.const_mul (k/A))).intervalIntegrable 0 Real.pi) point
    change (∫ y in (0:ℝ)..Real.pi,horizonIndex V a H Λ f y)≤
      ∫ y in (0:ℝ)..Real.pi,-deriv G y-(k/A)*deriv Y y at bound
    have IG : IntervalIntegrable (fun y:ℝ=> -deriv G y) volume 0 Real.pi:=GC.neg.intervalIntegrable _ _
    have IY : IntervalIntegrable (fun y:ℝ=>(k/A)*deriv Y y) volume 0 Real.pi:=(YC.const_mul _).intervalIntegrable _ _
    have split := intervalIntegral.integral_sub IG IY
    rw [split,intervalIntegral.integral_neg,intervalIntegral.integral_const_mul] at bound
    have GInt : (∫y in (0:ℝ)..Real.pi,deriv G y)=G Real.pi-G 0:=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _=>(GS.differentiable (by simp) y).hasDerivAt) (GC.intervalIntegrable _ _)
    have YInt : (∫y in (0:ℝ)..Real.pi,deriv Y y)=Y Real.pi-Y 0:=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun y _=>(yS.differentiable (by simp) y).hasDerivAt) (YC.intervalIntegrable _ _)
    rw [GInt,YInt] at bound
    have G0 : G 0=1+k^2-Λ*A*(1+k^2/3) := by
      dsimp only [G,F];rw [g0,v0,s0];ring
    have Gπ : G Real.pi= -(1+k^2)+Λ*A*(1+k^2/3) := by
      dsimp only [G,F];rw [gπ,vπ,sπ];ring
    rw [G0,Gπ,y0,yπ] at bound
    have B := mul_nonneg hA.le (Jn.trans bound)
    field_simp [hA.ne'] at B
    nlinarith only [B]
  have zero := quad 0
  simp only [zero_mul,zero_pow (by norm_num : 2 ≠ 0),add_zero] at zero
  have L : Λ*A≤1 := by
    by_contra! hn
    have := mul_pos hA (sub_pos.mpr hn)
    nlinarith only [zero,this]
  have bound:=TruthMines.Results.AxisymmetricHorizonBound.minimize A Λ 0 J hA le_rfl
    (fun k=>by linarith only [quad k])
  exact ⟨L,by simpa [mul_assoc] using bound⟩

end TruthMines.Results.KerrDeSitterAreaMetricEstimates.Comparison
