/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.FlatBochner
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
import Mathlib.Tactic

/-! The exact local drift and divergence algebra after division
by either genuine polar normal coordinate. The two flags select
the unweighted planar, single radial or double radial equations.
Only true interior regularity and positive divided density enter;
no analytic estimate or boundary regularity is assumed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def flatRadialFactorX (i:Bool)(p:OrbitPlane):ℝ:=if i then p.1 else 1
def flatRadialFactorY (j:Bool)(p:OrbitPlane):ℝ:=if j then p.2 else 1

def flatRadialWeight (i j:Bool)(p:OrbitPlane):ℝ:=flatRadialFactorX i p*flatRadialFactorY j p

def flatRadialCoefficientX (i:Bool)(p:OrbitPlane):ℝ:=if i then p.1⁻¹ else 0
def flatRadialCoefficientY (j:Bool)(p:OrbitPlane):ℝ:=if j then p.2⁻¹ else 0

def flatRadialLaplacian (i j:Bool)(f:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  conformalLaplacian 1 f p+flatRadialCoefficientX i p*orbD 0 f p+
    flatRadialCoefficientY j p*orbD 1 f p

def flatRadialDivGradient (i j:Bool)(v q:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  orbD 0 (fun z=>v z*orbD 0 q z) p+
    orbD 1 (fun z=>v z*orbD 1 q z) p+
    flatRadialCoefficientX i p*v p*orbD 0 q p+
    flatRadialCoefficientY j p*v p*orbD 1 q p

theorem flatRadialFactorX_smooth (i:Bool):ContDiff ℝ ∞ (flatRadialFactorX i):=by
  cases i
  · exact contDiff_const
  · exact contDiff_fst

theorem flatRadialFactorY_smooth (j:Bool):ContDiff ℝ ∞ (flatRadialFactorY j):=by
  cases j
  · exact contDiff_const
  · exact contDiff_snd

theorem flatRadialWeight_smooth (i j:Bool):ContDiff ℝ ∞ (flatRadialWeight i j):=
  (flatRadialFactorX_smooth i).mul (flatRadialFactorY_smooth j)

theorem flatRadialWeight_pos (i j:Bool){p:OrbitPlane}
    (hx:i=true→0<p.1)(hy:j=true→0<p.2):0<flatRadialWeight i j p:=by
  unfold flatRadialWeight flatRadialFactorX flatRadialFactorY
  exact mul_pos (by split <;> simp_all) (by split <;> simp_all)

private theorem factorX_D0 (i:Bool)(p:OrbitPlane):
    orbD 0 (flatRadialFactorX i) p=if i then 1 else 0:=by
  cases i
  · change orbD 0 (fun _:OrbitPlane=>1) p=0
    simp [orbD]
  · exact congrFun density_coordD0 p

private theorem factorX_D1 (i:Bool)(p:OrbitPlane):
    orbD 1 (flatRadialFactorX i) p=0:=by
  cases i
  · change orbD 1 (fun _:OrbitPlane=>1) p=0
    simp [orbD]
  · exact congrFun density_coordD1 p

private theorem factorY_D0 (j:Bool)(p:OrbitPlane):
    orbD 0 (flatRadialFactorY j) p=0:=by
  cases j
  · change orbD 0 (fun _:OrbitPlane=>1) p=0
    simp [orbD]
  · exact congrFun coordSndD0 p

private theorem factorY_D1 (j:Bool)(p:OrbitPlane):
    orbD 1 (flatRadialFactorY j) p=if j then 1 else 0:=by
  cases j
  · change orbD 1 (fun _:OrbitPlane=>1) p=0
    simp [orbD]
  · exact congrFun coordSndD1 p

theorem flatRadialWeight_rateX (i j:Bool){p:OrbitPlane}(hx:i=true→0<p.1):
    orbD 0 (flatRadialWeight i j) p=flatRadialCoefficientX i p*flatRadialWeight i j p:=by
  unfold flatRadialWeight
  rw [orbD_mul (flatRadialFactorX_smooth i) (flatRadialFactorY_smooth j),factorX_D0,factorY_D0,mul_zero,add_zero]
  cases i
  · simp [flatRadialCoefficientX]
  · simp only [ite_true,one_mul,flatRadialCoefficientX,flatRadialFactorX]
    field_simp [(hx rfl).ne']

theorem flatRadialWeight_rateY (i j:Bool){p:OrbitPlane}(hy:j=true→0<p.2):
    orbD 1 (flatRadialWeight i j) p=flatRadialCoefficientY j p*flatRadialWeight i j p:=by
  unfold flatRadialWeight
  rw [orbD_mul (flatRadialFactorX_smooth i) (flatRadialFactorY_smooth j),factorX_D1,factorY_D1,zero_mul,zero_add]
  cases j
  · simp [flatRadialCoefficientY]
  · simp only [ite_true,mul_one,flatRadialCoefficientY,flatRadialFactorY]
    field_simp [(hy rfl).ne']

private theorem flatDot1 (f g:OrbitPlane→ℝ)(p:OrbitPlane):
    conformalDot 1 f g p=orbD 0 f p*orbD 0 g p+orbD 1 f p*orbD 1 g p:=by
  unfold conformalDot
  change (1:ℝ)⁻¹^2*(orbD 0 f p*orbD 0 g p)+orbD 1 f p*orbD 1 g p=_
  simp

/-- The original density drift of a smooth regular scalar is the
flat radial drift plus the true divided-density log derivative. -/
theorem flatRadialWeight_drift (i j:Bool){q v:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:DifferentiableAt ℝ q p)(hq:0<q p)(hx:i=true→0<p.1)(hy:j=true→0<p.2):
    drift 1 (fun z=>flatRadialWeight i j z*q z) v p=
      flatRadialLaplacian i j v p+conformalDot 1 q v p/q p:=by
  let w:=flatRadialWeight i j
  let ρ:=fun z=>w z*q z
  have wp:0<w p:=flatRadialWeight_pos i j hx hy
  have ws:ContDiff ℝ ∞ w:=flatRadialWeight_smooth i j
  have H0:orbD 0 ρ p/ρ p=orbD 0 q p/q p+flatRadialCoefficientX i p:=by
    have D:orbD 0 ρ p=orbD 0 w p*q p+w p*orbD 0 q p:=
      directional_mul_real (planarBasis 0) (ws.differentiable (by simp) p) qs
    rw [D,flatRadialWeight_rateX i j hx]
    change (flatRadialCoefficientX i p*w p*q p+w p*orbD 0 q p)/(w p*q p)=_
    field_simp [wp.ne',hq.ne']; ring
  have H1:orbD 1 ρ p/ρ p=orbD 1 q p/q p+flatRadialCoefficientY j p:=by
    have D:orbD 1 ρ p=orbD 1 w p*q p+w p*orbD 1 q p:=
      directional_mul_real (planarBasis 1) (ws.differentiable (by simp) p) qs
    rw [D,flatRadialWeight_rateY i j hy]
    change (flatRadialCoefficientY j p*w p*q p+w p*orbD 1 q p)/(w p*q p)=_
    field_simp [wp.ne',hq.ne']; ring
  change drift 1 ρ v p=_
  unfold drift flatRadialLaplacian
  rw [flatDot1,flatDot1]
  calc _=conformalLaplacian 1 v p+(orbD 0 ρ p/ρ p)*orbD 0 v p+(orbD 1 ρ p/ρ p)*orbD 1 v p:=by ring
    _=_:=by rw [H0,H1];ring

private theorem logX_drift (j:Bool){q:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:DifferentiableAt ℝ q p)(hq:0<q p)(hx:0<p.1)(hy:j=true→0<p.2):
    drift 1 (fun z=>flatRadialWeight true j z*q z) (fun z=>Real.log z.1) p=
      orbD 0 q p/(p.1*q p):=by
  let ρ:=fun z=>flatRadialWeight true j z*q z
  have hl:∀ᶠ x in 𝓝 p.1,HasDerivAt Real.log x⁻¹ x:=by
    filter_upwards [eventually_ne_nhds hx.ne'] with x h
    exact Real.hasDerivAt_log h
  have H:=drift_chain 1 ρ (f:=Prod.fst) (φ':=fun x:ℝ=>x⁻¹)
    contDiff_fst.contDiffAt hl (hasDerivAt_inv hx.ne')
  change drift 1 ρ (fun z=>Real.log z.1) p=_
  rw [H,flatRadialWeight_drift true j qs hq (fun _=>hx) hy]
  unfold flatRadialLaplacian
  rw [flatDot1,flatDot1,density_coordD0,density_coordD1]
  change (-(p.1^2)⁻¹)*(1*1+0*0)+p.1⁻¹*
    ((conformalLaplacian 1 Prod.fst p+flatRadialCoefficientX true p*1+
      flatRadialCoefficientY j p*0)+(orbD 0 q p*1+orbD 1 q p*0)/q p)=_
  have E:conformalLaplacian 1 (Prod.fst:OrbitPlane→ℝ) p=0:=by
    change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 Prod.fst) p+orbD 1 (orbD 1 Prod.fst) p=_
    rw [density_coordD0,density_coordD1]
    simp [orbD]
  rw [E]
  simp only [flatRadialCoefficientX,ite_true,mul_zero,mul_one,add_zero,zero_add]
  field_simp [hx.ne',hq.ne']; ring

private theorem logY_drift (i:Bool){q:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:DifferentiableAt ℝ q p)(hq:0<q p)(hx:i=true→0<p.1)(hy:0<p.2):
    drift 1 (fun z=>flatRadialWeight i true z*q z) (fun z=>Real.log z.2) p=
      orbD 1 q p/(p.2*q p):=by
  let ρ:=fun z=>flatRadialWeight i true z*q z
  have hl:∀ᶠ x in 𝓝 p.2,HasDerivAt Real.log x⁻¹ x:=by
    filter_upwards [eventually_ne_nhds hy.ne'] with x h
    exact Real.hasDerivAt_log h
  have H:=drift_chain 1 ρ (f:=Prod.snd) (φ':=fun x:ℝ=>x⁻¹)
    contDiff_snd.contDiffAt hl (hasDerivAt_inv hy.ne')
  change drift 1 ρ (fun z=>Real.log z.2) p=_
  rw [H,flatRadialWeight_drift i true qs hq hx (fun _=>hy)]
  unfold flatRadialLaplacian
  rw [flatDot1,flatDot1,coordSndD0,coordSndD1]
  change (-(p.2^2)⁻¹)*(0*0+1*1)+p.2⁻¹*
    ((conformalLaplacian 1 Prod.snd p+flatRadialCoefficientX i p*0+
      flatRadialCoefficientY true p*1)+(orbD 0 q p*0+orbD 1 q p*1)/q p)=_
  have E:conformalLaplacian 1 (Prod.snd:OrbitPlane→ℝ) p=0:=by
    change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 Prod.snd) p+orbD 1 (orbD 1 Prod.snd) p=_
    rw [coordSndD0,coordSndD1]
    simp [orbD]
  rw [E]
  simp only [flatRadialCoefficientY,ite_true,mul_zero,mul_one,add_zero,zero_add]
  field_simp [hy.ne',hq.ne']; ring

/-- Removal of the true axial logarithmic pole from the density
drift. This identity is independent of the eventual PDE source. -/
theorem flatRadialWeight_axialLog_drift (i j:Bool){q v:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:DifferentiableAt ℝ q p)(vs:ContDiffAt ℝ 2 v p)
    (hq:0<q p)(hx:i=true→0<p.1)(hy:j=true→0<p.2):
    drift 1 (fun z=>flatRadialWeight i j z*q z) (fun z=>v z+(if j then Real.log z.2 else 0)) p=
      flatRadialLaplacian i j v p+conformalDot 1 q v p/q p+
      (if j then orbD 1 q p/(p.2*q p) else 0):=by
  cases j
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    exact flatRadialWeight_drift i false qs hq hx hy
  · simp only [ite_true]
    let ρ:=fun z=>flatRadialWeight i true z*q z
    have ls:ContDiffAt ℝ 2 (fun z:OrbitPlane=>Real.log z.2) p:=
      contDiff_snd.contDiffAt.log (hy rfl).ne'
    have H:=drift_linear 1 1 ρ vs ls
    simp only [one_mul] at H
    change drift 1 ρ (fun z=>v z+Real.log z.2) p=_
    rw [H,flatRadialWeight_drift i true qs hq hx hy,logY_drift i qs hq hx (hy rfl)]

theorem flatRadialWeight_lapseLog_drift (i j:Bool){q v:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:DifferentiableAt ℝ q p)(vs:ContDiffAt ℝ 2 v p)
    (hq:0<q p)(hx:i=true→0<p.1)(hy:j=true→0<p.2):
    drift 1 (fun z=>flatRadialWeight i j z*q z) (fun z=>v z+(if i then Real.log z.1 else 0)) p=
      flatRadialLaplacian i j v p+conformalDot 1 q v p/q p+
      (if i then orbD 0 q p/(p.1*q p) else 0):=by
  cases i
  · simp only [Bool.false_eq_true,ite_false,add_zero]
    exact flatRadialWeight_drift false j qs hq hx hy
  · simp only [ite_true]
    let ρ:=fun z=>flatRadialWeight true j z*q z
    have ls:ContDiffAt ℝ 2 (fun z:OrbitPlane=>Real.log z.1) p:=
      contDiff_fst.contDiffAt.log (hx rfl).ne'
    have H:=drift_linear 1 1 ρ vs ls
    simp only [one_mul] at H
    change drift 1 ρ (fun z=>v z+Real.log z.1) p=_
    rw [H,flatRadialWeight_drift true j qs hq hx hy,logX_drift j qs hq (hx rfl) hy]

theorem flatRadialLaplacian_product (i j:Bool){q v:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:ContDiffAt ℝ 2 q p)(vs:ContDiffAt ℝ 2 v p):
    flatRadialLaplacian i j (fun z=>q z*v z) p=
      v p*flatRadialLaplacian i j q p+q p*flatRadialLaplacian i j v p+
      2*conformalDot 1 q v p:=by
  unfold flatRadialLaplacian
  have D(k:Fin 2):orbD k (fun z=>q z*v z) p=orbD k q p*v p+q p*orbD k v p:=
    directional_mul_real (planarBasis k) (qs.differentiableAt (by norm_num)) (vs.differentiableAt (by norm_num))
  rw [lap_mul 1 qs vs,D 0,D 1]
  ring

theorem flatRadialDivGradient_eq (i j:Bool){q v:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:ContDiffAt ℝ 2 q p)(vs:DifferentiableAt ℝ v p):
    flatRadialDivGradient i j v q p=v p*flatRadialLaplacian i j q p+conformalDot 1 q v p:=by
  unfold flatRadialDivGradient flatRadialLaplacian
  have D(k:Fin 2):orbD k (fun z=>v z*orbD k q z) p=
      orbD k v p*orbD k q p+v p*orbD k (orbD k q) p:=
    directional_mul_real (planarBasis k) vs ((directional_contDiffAt (n:=1) (planarBasis k) qs).differentiableAt (by simp))
  rw [D 0,D 1,flatDot1]
  change _=v p*((1:ℝ)⁻¹^2*orbD 0 (orbD 0 q) p+orbD 1 (orbD 1 q) p+
    flatRadialCoefficientX i p*orbD 0 q p+flatRadialCoefficientY j p*orbD 1 q p)+
    (orbD 0 q p*orbD 0 v p+orbD 1 q p*orbD 1 v p)
  norm_num
  ring

/-- The true radial axial equation and its exact product form
from the original density drift equation. -/
theorem flatRadial_axial_equations (i j:Bool){q v:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:ContDiffAt ℝ 2 q p)(vs:ContDiffAt ℝ 2 v p)
    (hq:0<q p)(hx:i=true→0<p.1)(hy:j=true→0<p.2)(Q T:ℝ)
    (hEq:drift 1 (fun z=>flatRadialWeight i j z*q z) (fun z=>v z+(if j then Real.log z.2 else 0)) p=
      -Q/2-2*T):
    flatRadialLaplacian i j v p+conformalDot 1 q v p/q p=
      -Q/2-2*T-(if j then orbD 1 q p/(p.2*q p) else 0) ∧
    flatRadialLaplacian i j (fun z=>q z*v z) p=
      flatRadialDivGradient i j v q p-q p*Q/2-2*q p*T-flatRadialCoefficientY j p*orbD 1 q p:=by
  rw [flatRadialWeight_axialLog_drift i j (qs.differentiableAt (by norm_num)) vs hq hx hy] at hEq
  refine ⟨by linarith only [hEq],?_⟩
  rw [flatRadialLaplacian_product i j qs vs,flatRadialDivGradient_eq i j qs (vs.differentiableAt (by norm_num))]
  have E:q p*(if j then orbD 1 q p/(p.2*q p) else 0)=flatRadialCoefficientY j p*orbD 1 q p:=by
    cases j
    · simp [flatRadialCoefficientY]
    · simp only [ite_true,flatRadialCoefficientY]
      field_simp [(hy rfl).ne',hq.ne']
  have H:q p*flatRadialLaplacian i j v p+conformalDot 1 q v p+
      q p*(if j then orbD 1 q p/(p.2*q p) else 0)=q p*(-Q/2-2*T):=by
    calc
      _=q p*(flatRadialLaplacian i j v p+conformalDot 1 q v p/q p+
          (if j then orbD 1 q p/(p.2*q p) else 0)):=by
        field_simp [hq.ne']
      _=_:=congrArg (fun z:ℝ=>q p*z) hEq
  rw [E] at H
  linear_combination H

theorem flatRadial_lapse_equation (i j:Bool){q v:OrbitPlane→ℝ}{p:OrbitPlane}
    (qs:DifferentiableAt ℝ q p)(vs:ContDiffAt ℝ 2 v p)
    (hq:0<q p)(hx:i=true→0<p.1)(hy:j=true→0<p.2)(Q T:ℝ)
    (hEq:drift 1 (fun z=>flatRadialWeight i j z*q z) (fun z=>v z+(if i then Real.log z.1 else 0)) p=
      -Q/2+2*T):
    flatRadialLaplacian i j v p+conformalDot 1 q v p/q p=
      -Q/2+2*T-(if i then orbD 0 q p/(p.1*q p) else 0):=by
  rw [flatRadialWeight_lapseLog_drift i j qs vs hq hx hy] at hEq
  linarith only [hEq]

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
