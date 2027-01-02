/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalAxialProduct22
public import TruthMines.Results.KerrDeSitterUniqueness.NativeRadialOffAxisCalculus
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
import Mathlib.Tactic

/-! Exact one-radius Euclidean three-dimensional product equation,
with the normal coordinate first. The axis values are obtained
from the true smooth normal derivative quotient, not a divided
expression evaluated at radius zero. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function
open scoped Topology ContDiff Laplacian RealInnerProductSpace BigOperators
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

theorem lift3_partial_regular {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (hg:∀p,orbD 0 f p=p.1*g p)(z:E₃)(i:Fin 3):
    partialDeriv i (lift3 f) z=
      if i=2 then orbD 1 f (radialPoint z) else z i*g (radialPoint z):=by
  have H:HasFDerivAt (lift3 f) ((liftDerivative g (orbD 1 f) (radialSplit z)).comp radialSplit) z:=by
    rw [lift3_eq]
    exact (lift_hasFDerivAt fs hg (radialSplit z)).comp z radialSplit.hasFDerivAt
  unfold partialDeriv
  rw [H.fderiv,ContinuousLinearMap.comp_apply]
  change g (radialPoint z)*((innerSL ℝ (radialProj z)) (radialProj (stdBasis i)))+
    orbD 1 f (radialPoint z)*stdBasis i 2=_
  rw [radialInner_basis]
  fin_cases i <;> simp [stdBasis,mul_comm]

private theorem lift3_lap_sum {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (fe:∀x y,f (-x,y)=f (x,y))(z:E₃):
    Δ (lift3 f) z=∑ i:Fin 3,partialDeriv i (partialDeriv i (lift3 f)) z:=by
  have hq:=lift3_smooth fs fe
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
    (lift3 f) (EuclideanSpace.basisFun (Fin 3) ℝ)]
  apply Finset.sum_congr rfl
  intro i _
  rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
  unfold partialDeriv
  rw [fderiv_clm_apply ((hq.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z)
    (differentiableAt_const (stdBasis i))]
  simp [ContinuousLinearMap.flip_apply]

def regularLift3Trace (f g:OrbitPlane→ℝ)(p:OrbitPlane):ℝ:=
  2*g p+p.1*orbD 0 g p+orbD 1 (orbD 1 f) p

theorem regularLift3Trace_continuous {f g:OrbitPlane→ℝ}
    (fs:ContDiff ℝ ∞ f)(gs:ContDiff ℝ ∞ g):Continuous (regularLift3Trace f g):=
  ((continuous_const.mul gs.continuous).add (continuous_fst.mul
    (orbD_smooth gs 0).continuous)).add (orbD_smooth (orbD_smooth fs 1) 1).continuous

theorem lift3_laplacian_regular {f g:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (fe:∀x y,f (-x,y)=f (x,y))(gs:ContDiff ℝ ∞ g)(ge:∀x y,g (-x,y)=g (x,y))
    (hg:∀p,orbD 0 f p=p.1*g p)(z:E₃):
    Δ (lift3 f) z=regularLift3Trace f g (radialPoint z):=by
  obtain ⟨a,_,_,ha⟩:=even_normal_derivative_quotient gs ge
  obtain ⟨b,_,_,hb⟩:=even_normal_derivative_quotient (orbD_smooth fs 1) (even_angular_derivative fs fe)
  have D(i:Fin 3):partialDeriv i (lift3 f)=
      if i=2 then lift3 (orbD 1 f) else fun x=>x i*lift3 g x:=by
    funext x
    rw [lift3_partial_regular fs hg]
    split <;> rfl
  rw [lift3_lap_sum fs fe,Fin.sum_univ_three,D 0,D 1,D 2]
  simp only [show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,ite_false,ite_true]
  rw [partial_coordinate_product 0 0 ((lift3_smooth gs ge).differentiable (by simp) z),
    partial_coordinate_product 1 1 ((lift3_smooth gs ge).differentiable (by simp) z),
    lift3_partial_regular gs ha,lift3_partial_regular gs ha,
    lift3_partial_regular (orbD_smooth fs 1) hb]
  simp [stdBasis,lift3,regularLift3Trace]
  change g (radialPoint z)+z 0*(z 0*a (radialPoint z))+
    (g (radialPoint z)+z 1*(z 1*a (radialPoint z)))=_
  rw [ha]
  change _=2*g (radialPoint z)+‖radialProj z‖*(‖radialProj z‖*a (radialPoint z))
  linear_combination -a (radialPoint z)*radialNorm_sq z

theorem regularLift3Trace_eq {f g:OrbitPlane→ℝ}
    (gs:ContDiff ℝ ∞ g)(hg:∀p,orbD 0 f p=p.1*g p)
    {p:OrbitPlane}(hx:0<p.1):
    flatRadialLaplacian true false f p=regularLift3Trace f g p:=by
  have gx:orbD 0 (orbD 0 f) p=g p+p.1*orbD 0 g p:=by
    rw [show orbD 0 f=fun p=>p.1*g p from funext hg,
      orbD_mul contDiff_fst gs,density_coordD0,one_mul]
  unfold flatRadialLaplacian conformalLaplacian regularLift3Trace
  change (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p+
    flatRadialCoefficientX true p*orbD 0 f p+flatRadialCoefficientY false p*orbD 1 f p=_
  rw [gx,hg]
  simp only [inv_one,one_pow,one_mul,flatRadialCoefficientX,flatRadialCoefficientY,ite_true,Bool.false_eq_true,ite_false,zero_mul,add_zero]
  field_simp [hx.ne']
  ring

theorem lift3_gradientDot_regular {f q:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (fe:∀x y,f (-x,y)=f (x,y))(qs:ContDiff ℝ ∞ q)(qe:∀x y,q (-x,y)=q (x,y))(z:E₃):
    ∑ i:Fin 3,partialDeriv i (lift3 f) z*partialDeriv i (lift3 q) z=
      orbD 0 f (radialPoint z)*orbD 0 q (radialPoint z)+
      orbD 1 f (radialPoint z)*orbD 1 q (radialPoint z):=by
  obtain ⟨g,_,_,hg⟩:=even_normal_derivative_quotient fs fe
  obtain ⟨h,_,_,hh⟩:=even_normal_derivative_quotient qs qe
  rw [Fin.sum_univ_three]
  simp only [lift3_partial_regular fs hg,lift3_partial_regular qs hh,
    show (0:Fin 3)≠2 by decide,show (1:Fin 3)≠2 by decide,ite_false,ite_true,hg,hh]
  change _=(‖radialProj z‖*g (radialPoint z))*(‖radialProj z‖*h (radialPoint z))+
    orbD 1 f (radialPoint z)*orbD 1 q (radialPoint z)
  linear_combination -g (radialPoint z)*h (radialPoint z)*radialNorm_sq z

theorem lift3_divGradient_regular {v q:OrbitPlane→ℝ}(vs:ContDiff ℝ ∞ v)
    (ve:∀x y,v (-x,y)=v (x,y))(qs:ContDiff ℝ ∞ q)
    (qe:∀x y,q (-x,y)=q (x,y))(z:E₃):
    conductivityDiv (lift3 v) (lift3 q) z=
      lift3 v z*Δ (lift3 q) z+
        (orbD 0 v (radialPoint z)*orbD 0 q (radialPoint z)+
          orbD 1 v (radialPoint z)*orbD 1 q (radialPoint z)):=by
  have hq:=lift3_smooth qs qe
  have hv:=lift3_smooth vs ve
  have D(i:Fin 3):DifferentiableAt ℝ (partialDeriv i (lift3 q)) z:=by
    exact ((hq.fderiv_right (m:=∞) (by simp)).contDiffAt.clm_apply contDiffAt_const).differentiableAt (by simp)
  have E(i:Fin 3):partialDeriv i (fun w=>lift3 v w*partialDeriv i (lift3 q) w) z=
      partialDeriv i (lift3 v) z*partialDeriv i (lift3 q) z+
        lift3 v z*partialDeriv i (partialDeriv i (lift3 q)) z:=by
    have H:=((hv.differentiable (by simp) z).hasFDerivAt.mul (D i).hasFDerivAt)
    unfold partialDeriv
    change (fderiv ℝ ((lift3 v)*(partialDeriv i (lift3 q))) z) (stdBasis i)=_
    rw [H.fderiv]
    simp [add_comm]
    unfold partialDeriv
    ring
  unfold conductivityDiv
  simp_rw [E,Finset.sum_add_distrib,←Finset.mul_sum]
  rw [←lift3_lap_sum qs qe,lift3_gradientDot_regular vs ve qs qe]
  ring

/-- Exact regular product transfer on a real closed meridian box,
using only the positive-radius equation and continuity. -/
theorem singleRadialProduct_lift3 {q v Q T N:OrbitPlane→ℝ}
    (qs:ContDiff ℝ ∞ q)(qe:∀x y,q (-x,y)=q (x,y))
    (vs:ContDiff ℝ ∞ v)(ve:∀x y,v (-x,y)=v (x,y))
    (Qc:Continuous Q)(Tc:Continuous T)(Nc:Continuous N)
    {X a b:ℝ}(hX:0<X)(hab:a<b)
    (hEq:∀p∈Ioo (0:ℝ) X×ˢIoo a b,
      flatRadialLaplacian true false (fun p=>q p*v p) p=
        flatRadialDivGradient true false v q p-q p*Q p/2-2*q p*T p-N p):
    ∀z:E₃,(radialPoint z).1≤X→(radialPoint z).2∈Icc a b→
      Δ (lift3 (fun p=>q p*v p)) z=
        conductivityDiv (lift3 v) (lift3 q) z-
        lift3 q z*Q (radialPoint z)/2-2*lift3 q z*T (radialPoint z)-N (radialPoint z):=by
  have ps:ContDiff ℝ ∞ (fun p=>q p*v p):=qs.mul vs
  have pe:∀x y,(fun p=>q p*v p) (-x,y)=(fun p=>q p*v p) (x,y):=
    fun x y=>by simp [qe,ve]
  obtain ⟨g,gs,ge,hg⟩:=even_normal_derivative_quotient qs qe
  obtain ⟨h,hs,he,hh⟩:=even_normal_derivative_quotient ps pe
  let L:=regularLift3Trace (fun p=>q p*v p) h
  let R:=fun p:OrbitPlane=>v p*regularLift3Trace q g p+
    (orbD 0 v p*orbD 0 q p+orbD 1 v p*orbD 1 q p)-q p*Q p/2-2*q p*T p-N p
  have Lc:=regularLift3Trace_continuous ps hs
  have Rc:Continuous R:=((((vs.continuous.mul (regularLift3Trace_continuous qs gs)).add
    (((orbD_smooth vs 0).continuous.mul (orbD_smooth qs 0).continuous).add
      ((orbD_smooth vs 1).continuous.mul (orbD_smooth qs 1).continuous))).sub
    ((qs.continuous.mul Qc).div_const _)).sub ((continuous_const.mul qs.continuous).mul Tc)).sub Nc
  have HH:Ioo (0:ℝ) X×ˢIoo a b⊆{p|L p=R p}:=by
    intro p hp
    have H:=hEq p hp
    rw [regularLift3Trace_eq hs hh hp.1.1,
      flatRadialDivGradient_eq true false (qs.of_le (by simp : (2:ℕ∞)≤∞)).contDiffAt
        (vs.differentiable (by simp) p),regularLift3Trace_eq gs hg hp.1.1] at H
    change L p=R p
    unfold conformalDot at H
    change L p=v p*regularLift3Trace q g p+
      ((1:ℝ)⁻¹^2*(orbD 0 q p*orbD 0 v p)+orbD 1 q p*orbD 1 v p)-
      q p*Q p/2-2*q p*T p-N p at H
    dsimp [R]
    norm_num at H
    linarith only [H,show orbD 0 q p*orbD 0 v p=orbD 0 v p*orbD 0 q p by ring,
      show orbD 1 q p*orbD 1 v p=orbD 1 v p*orbD 1 q p by ring]
  have HC:=closure_minimal HH (isClosed_eq Lc Rc)
  rw [closure_prod_eq,closure_Ioo hX.ne,closure_Ioo hab.ne] at HC
  intro z hx hy
  have Hp:radialPoint z∈Icc (0:ℝ) X×ˢIcc a b:=⟨⟨norm_nonneg _,hx⟩,hy⟩
  rw [lift3_laplacian_regular ps pe hs he hh,lift3_divGradient_regular vs ve qs qe,
    lift3_laplacian_regular qs qe gs ge hg]
  exact HC Hp

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
