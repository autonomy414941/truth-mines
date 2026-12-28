module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic

/-! # Coefficient comparison without inverse coordinates

A polynomial identity in two smooth variables with nonvanishing
derivatives on open intervals determines the independent cubic
and quadratic coefficients by successive differentiation. -/

@[expose] public noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

private theorem derivative_zero_on_open {f:ℝ→ℝ}{x d:ℝ}(hx:x∈Ioo 0 Real.pi)
    (hd:HasDerivAt f d x)(hz:∀t∈Ioo 0 Real.pi,f t=0):d=0:=by
  have e:f=ᶠ[𝓝 x] fun _=>0:=by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht using hz t ht
  exact hd.unique ((hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq e)

theorem carter_polynomial_coefficients {r s:ℝ→ℝ}
    (hr:ContDiff ℝ ∞ r)(hs:ContDiff ℝ ∞ s)
    (rn:∀x∈Ioo 0 Real.pi,deriv r x≠0)(sn:∀y∈Ioo 0 Real.pi,deriv s y≠0)
    {a b c:ℝ}
    (h:∀x∈Ioo 0 Real.pi,∀y∈Ioo 0 Real.pi,
      a*(r x^3-3*r x*(s y)^2)-b*(3*r x^2*s y-(s y)^3)-c*((s y)^2-(r x)^2)=0):
    a=0∧b=0∧c=0:=by
  have dR(x:ℝ):HasDerivAt r (deriv r x) x:=(hr.differentiable (by simp) x).hasDerivAt
  have dS(y:ℝ):HasDerivAt s (deriv s y) y:=(hs.differentiable (by simp) y).hasDerivAt
  have h1(x:ℝ)(hx:x∈Ioo 0 Real.pi)(y:ℝ)(hy:y∈Ioo 0 Real.pi):
      3*a*(r x)^2-3*a*(s y)^2-6*b*r x*s y+2*c*r x=0:=by
    let f:=fun x=>a*(r x^3-3*r x*(s y)^2)-b*(3*r x^2*s y-(s y)^3)-c*((s y)^2-(r x)^2)
    have df:HasDerivAt f (deriv r x*(3*a*(r x)^2-3*a*(s y)^2-6*b*r x*s y+2*c*r x)) x:=by
      have A1:HasDerivAt (fun t=>r t^3-3*r t*(s y)^2)
          (3*r x^2*deriv r x-3*deriv r x*(s y)^2) x:=by
        convert ((dR x).pow 3).sub (((dR x).const_mul 3).mul_const ((s y)^2)) using 1
      have B1:HasDerivAt (fun t=>3*r t^2*s y-(s y)^3)
          (6*r x*deriv r x*s y) x:=by
        convert ((((dR x).pow 2).const_mul 3).mul_const (s y)).sub_const ((s y)^3) using 1
        norm_num
        ring <;> tauto
      have C1:HasDerivAt (fun t=>(s y)^2-r t^2) (-(2*r x*deriv r x)) x:=by
        convert ((dR x).pow 2).const_sub ((s y)^2) using 1
        norm_num
      unfold f
      convert ((A1.const_mul a).sub (B1.const_mul b)).sub (C1.const_mul c) using 1
      ring
    have z:=derivative_zero_on_open hx df (fun t ht=>h t ht y hy)
    exact (mul_eq_zero.mp z).resolve_left (rn x hx)
  have h2(x:ℝ)(hx:x∈Ioo 0 Real.pi)(y:ℝ)(hy:y∈Ioo 0 Real.pi):
      6*a*r x-6*b*s y+2*c=0:=by
    let f:=fun x=>3*a*(r x)^2-3*a*(s y)^2-6*b*r x*s y+2*c*r x
    have df:HasDerivAt f (deriv r x*(6*a*r x-6*b*s y+2*c)) x:=by
      have A:HasDerivAt (fun t=>3*a*r t^2-3*a*(s y)^2)
          (3*a*(2*r x*deriv r x)) x:=by
        convert (((dR x).pow 2).const_mul (3*a)).sub_const (3*a*(s y)^2) using 1
        norm_num
      have B:=((dR x).const_mul (6*b)).mul_const (s y)
      have C:=(dR x).const_mul (2*c)
      unfold f
      convert (A.sub B).add C using 1
      ring
    have z:=derivative_zero_on_open hx df (fun t ht=>h1 t ht y hy)
    exact (mul_eq_zero.mp z).resolve_left (rn x hx)
  let x0:=Real.pi/2
  have xh:x0∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have a0:a=0:=by
    have df:HasDerivAt (fun x=>6*a*r x-6*b*s x0+2*c) (6*a*deriv r x0) x0:=
      (((dR x0).const_mul (6*a)).sub_const (6*b*s x0)).add_const (2*c)
    have z:=derivative_zero_on_open xh df (fun t ht=>h2 t ht x0 xh)
    have e:6*a=0:=(mul_eq_zero.mp z).resolve_right (rn x0 xh)
    linarith
  have b0:b=0:=by
    have df:HasDerivAt (fun y=>6*a*r x0-6*b*s y+2*c) (-(6*b*deriv s x0)) x0:=by
      have d:HasDerivAt (fun y=>6*a*r x0-6*b*s y) (-(6*b*deriv s x0)) x0:=
        ((dS x0).const_mul (6*b)).const_sub (6*a*r x0)
      exact d.add_const (2*c)
    have z:=derivative_zero_on_open xh df (fun t ht=>h2 x0 xh t ht)
    have e:6*b=0:=(mul_eq_zero.mp (neg_eq_zero.mp z)).resolve_right (sn x0 xh)
    linarith
  have c0:=h2 x0 xh x0 xh
  rw [a0,b0] at c0
  exact ⟨a0,b0,by linarith⟩

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
