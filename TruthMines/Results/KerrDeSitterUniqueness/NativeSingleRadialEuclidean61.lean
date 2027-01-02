/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeSingleRadialAxialProduct3
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
import Mathlib.Tactic

/-! The actual six-dimensional normal radial lift with one signed
tangent coordinate. Its regular trace has six normal contributions
and an ordinary tangent second derivative. -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian BigOperators RealInnerProductSpace
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift
local notation "E₆" => EuclideanSpace ℝ (Fin 6)
local notation "E₇" => EuclideanSpace ℝ (Fin 7)

private theorem sum_fin_seven (f:Fin 7→ℝ):
    (∑ i:Fin 7,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6:=by
  rw [Fin.sum_univ_succ,Fin.sum_univ_six]
  change f 0+(f 1+f 2+f 3+f 4+f 5+f 6)=_
  ring

def radialProj61:E₇→L[ℝ]E₆:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,z 1,z 2,z 3,z 4,z 5]
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro c x;ext i;fin_cases i <;> rfl}:E₇→ₗ[ℝ]E₆).toContinuousLinearMap

theorem radialProj61_apply (z:E₇)(i:Fin 6):radialProj61 z i=z (Fin.castAdd 1 i):=by
  fin_cases i <;> rfl

def radialSplit61:E₇→L[ℝ](E₆×ℝ):=radialProj61.prod (EuclideanSpace.proj (6:Fin 7))
def radialPoint61 (z:E₇):OrbitPlane:=(‖radialProj61 z‖,z 6)

theorem radialPoint61_continuous:Continuous radialPoint61:=
  radialProj61.continuous.norm.prodMk (EuclideanSpace.proj (6:Fin 7)).continuous

theorem radialProj61_norm_sq (z:E₇):‖radialProj61 z‖^2=z 0^2+z 1^2+z 2^2+z 3^2+z 4^2+z 5^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_six]
  simp [radialProj61_apply,Real.norm_eq_abs,sq_abs]

private theorem radialInner61_basis (z:E₇)(i:Fin 7):
    (innerSL ℝ (radialProj61 z)) (radialProj61 (stdBasis i))=if i=6 then 0 else z i:=by
  rw [innerSL_apply_apply,PiLp.inner_apply,Fin.sum_univ_six]
  fin_cases i <;> simp [radialProj61_apply,stdBasis]

def lift61 (f:OrbitPlane→ℝ)(z:E₇):ℝ:=f (radialPoint61 z)
theorem lift61_eq (f:OrbitPlane→ℝ):lift61 f=lift f∘radialSplit61:=rfl

theorem lift61_smooth {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:∀x y,f (-x,y)=f (x,y)):
    ContDiff ℝ ∞ (lift61 f):=by
  rw [lift61_eq]
  exact (even_lift_contDiff fs fe).comp radialSplit61.contDiff

theorem lift61_partial_regular {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (hg:∀p,orbD 0 f p=p.1*g p)(z:E₇)(i:Fin 7):
    partialDeriv i (lift61 f) z=
      if i=6 then orbD 1 f (radialPoint61 z) else z i*g (radialPoint61 z):=by
  have H:HasFDerivAt (lift61 f) ((liftDerivative g (orbD 1 f) (radialSplit61 z)).comp radialSplit61) z:=by
    rw [lift61_eq]
    exact (lift_hasFDerivAt fs hg (radialSplit61 z)).comp z radialSplit61.hasFDerivAt
  unfold partialDeriv
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  change g (radialPoint61 z)*((innerSL ℝ (radialProj61 z)) (radialProj61 (stdBasis i)))+
    orbD 1 f (radialPoint61 z)*stdBasis i 6=_
  rw [radialInner61_basis]
  fin_cases i <;> simp [stdBasis,mul_comm]

private theorem lift61_coord_product (i j:Fin 7){f:E₇→ℝ}{z:E₇}
    (hf:DifferentiableAt ℝ f z):
    partialDeriv i (fun x=>x j*f x) z=(stdBasis i j)*f z+z j*partialDeriv i f z:=by
  have H:=((EuclideanSpace.proj j).hasFDerivAt (x:=z)).mul hf.hasFDerivAt
  unfold partialDeriv
  change fderiv ℝ ((⇑(EuclideanSpace.proj j : E₇→L[ℝ]ℝ))*f) z (stdBasis i)=_
  rw [H.fderiv]
  simp [mul_comm,add_comm]

private theorem lift61_lap_sum {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (fe:∀x y,f (-x,y)=f (x,y))(z:E₇):
    Δ (lift61 f) z=∑ i:Fin 7,partialDeriv i (partialDeriv i (lift61 f)) z:=by
  have hq:=lift61_smooth fs fe
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (lift61 f) (EuclideanSpace.basisFun (Fin 7) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
  unfold partialDeriv
  rw [fderiv_clm_apply ((hq.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z)
    (differentiableAt_const (stdBasis i))]
  simp [ContinuousLinearMap.flip_apply]

def regularLift61Trace (f g:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  6*g p+p.1*orbD 0 g p+orbD 1 (orbD 1 f) p

theorem regularLift61Trace_continuous {f g:OrbitPlane→ℝ}
    (fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g):Continuous (regularLift61Trace f g):=
  ((continuous_const.mul gs.continuous).add (continuous_fst.mul
    (orbD_smooth gs 0).continuous)).add (orbD_smooth (orbD_smooth fs 1) 1).continuous

theorem lift61_laplacian_regular {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (fe:∀x y,f (-x,y)=f (x,y))(gs:ContDiff ℝ ∞ g)(ge:∀x y,g (-x,y)=g (x,y))
    (hg:∀p,orbD 0 f p=p.1*g p)(z:E₇):
    Δ (lift61 f) z=regularLift61Trace f g (radialPoint61 z):=by
  obtain ⟨a,_,_,ha⟩:=even_normal_derivative_quotient gs ge
  obtain ⟨b,_,_,hb⟩:=even_normal_derivative_quotient (orbD_smooth fs 1) (even_angular_derivative fs fe)
  have D(i:Fin 7):partialDeriv i (lift61 f)=
      if i=6 then lift61 (orbD 1 f) else fun x=>x i*lift61 g x:=by
    funext x
    rw [lift61_partial_regular fs hg]
    split <;> rfl
  have J(i:Fin 7)(hi:i≠6):partialDeriv i (partialDeriv i (lift61 f)) z=
      g (radialPoint61 z)+z i^2*a (radialPoint61 z):=by
    rw [D,ite_eq_right hi,lift61_coord_product i i ((lift61_smooth gs ge).differentiable (by simp) z),
      lift61_partial_regular gs ha,ite_eq_right hi]
    simp [stdBasis,lift61]
    ring
  have K:partialDeriv 6 (partialDeriv 6 (lift61 f)) z=orbD 1 (orbD 1 f) (radialPoint61 z):=by
    rw [D,ite_eq_left rfl,lift61_partial_regular (orbD_smooth fs 1) hb,ite_eq_left rfl]
  rw [lift61_lap_sum fs fe,sum_fin_seven,J 0 (by decide),J 1 (by decide),J 2 (by decide),J 3 (by decide),J 4 (by decide),J 5 (by decide),K,regularLift61Trace,ha]
  change _=6*g (radialPoint61 z)+‖radialProj61 z‖*(‖radialProj61 z‖*a (radialPoint61 z))+
    orbD 1 (orbD 1 f) (radialPoint61 z)
  linear_combination -a (radialPoint61 z)*radialProj61_norm_sq z

theorem lift61_laplacian_offAxis {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (fe:∀x y,f (-x,y)=f (x,y)){z:E₇}(hy:0<(radialPoint61 z).1):
    Δ (lift61 f) z=conformalLaplacian 1 f (radialPoint61 z)+
      5*orbD 0 f (radialPoint61 z)/(radialPoint61 z).1:=by
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient fs fe
  let p:=radialPoint61 z
  have gx:orbD 0 (orbD 0 f) p=g p+p.1*orbD 0 g p:=by
    rw [show orbD 0 f=fun p=>p.1*g p from funext hg,
      orbD_mul contDiff_fst gs,density_coordD0,one_mul]
  rw [lift61_laplacian_regular fs fe gs ge hg]
  change 6*g p+p.1*orbD 0 g p+orbD 1 (orbD 1 f) p=
    (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p+5*orbD 0 f p/p.1
  rw [gx,hg]
  have h:p.1≠0:=hy.ne'
  norm_num
  field_simp [h]
  ring

theorem lift61_gradientDot_regular {f q:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (fe:∀x y,f (-x,y)=f (x,y))(qs:ContDiff ℝ ∞ q)(qe:∀x y,q (-x,y)=q (x,y))(z:E₇):
    ∑ i:Fin 7,partialDeriv i (lift61 f) z*partialDeriv i (lift61 q) z=
      orbD 0 f (radialPoint61 z)*orbD 0 q (radialPoint61 z)+
      orbD 1 f (radialPoint61 z)*orbD 1 q (radialPoint61 z):=by
  obtain ⟨g,_,_,hg⟩:=even_normal_derivative_quotient fs fe
  obtain ⟨h,_,_,hh⟩:=even_normal_derivative_quotient qs qe
  rw [sum_fin_seven]
  simp only [lift61_partial_regular fs hg,lift61_partial_regular qs hh,
    show (0:Fin 7)≠6 by decide,show (1:Fin 7)≠6 by decide,show (2:Fin 7)≠6 by decide,show (3:Fin 7)≠6 by decide,show (4:Fin 7)≠6 by decide,show (5:Fin 7)≠6 by decide,ite_false,ite_true,hg,hh]
  let p:=radialPoint61 z
  change (z 0*g p*(z 0*h p)+z 1*g p*(z 1*h p)+z 2*g p*(z 2*h p)+z 3*g p*(z 3*h p)+z 4*g p*(z 4*h p)+z 5*g p*(z 5*h p)+
    orbD 1 f p*orbD 1 q p)=(‖radialProj61 z‖*g p)*(‖radialProj61 z‖*h p)+orbD 1 f p*orbD 1 q p
  linear_combination -g p*h p*radialProj61_norm_sq z

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
