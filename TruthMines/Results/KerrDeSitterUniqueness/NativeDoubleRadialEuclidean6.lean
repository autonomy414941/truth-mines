/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleEvenRadialLift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLiftCalculus
import Mathlib.Tactic

/-! Actual Euclidean six-dimensional double radial coordinates.
The ordinary Euclidean Laplacian has three contributions in each
radial block, including at both zero radial norms. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

local notation "E₆" => EuclideanSpace ℝ (Fin 6)

def radialProj6Left : E₆→L[ℝ]E₃:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,z 1,z 2]
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro c x;ext i;fin_cases i <;> rfl}:E₆→ₗ[ℝ]E₃).toContinuousLinearMap

def radialProj6Right : E₆→L[ℝ]E₃:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 3,z 4,z 5]
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro c x;ext i;fin_cases i <;> rfl}:E₆→ₗ[ℝ]E₃).toContinuousLinearMap

theorem radialProj6Left_apply (z:E₆)(i:Fin 3):radialProj6Left z i=z (Fin.castAdd 3 i):=by
  fin_cases i <;> rfl

theorem radialProj6Right_apply (z:E₆)(i:Fin 3):radialProj6Right z i=z (Fin.natAdd 3 i):=by
  fin_cases i <;> rfl

theorem radialProj6Left_norm_sq (z:E₆):‖radialProj6Left z‖^2=z 0^2+z 1^2+z 2^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [radialProj6Left_apply,Real.norm_eq_abs,sq_abs]

theorem radialProj6Right_norm_sq (z:E₆):‖radialProj6Right z‖^2=z 3^2+z 4^2+z 5^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_three]
  simp [radialProj6Right_apply,Real.norm_eq_abs,sq_abs]

private theorem radialProj6Left_inner (z:E₆)(i:Fin 6):
    (innerSL ℝ (radialProj6Left z)) (radialProj6Left (stdBasis i))=if i.val<3 then z i else 0:=by
  rw [innerSL_apply_apply,PiLp.inner_apply,Fin.sum_univ_three]
  fin_cases i <;> simp [radialProj6Left_apply,stdBasis]

private theorem radialProj6Right_inner (z:E₆)(i:Fin 6):
    (innerSL ℝ (radialProj6Right z)) (radialProj6Right (stdBasis i))=if i.val<3 then 0 else z i:=by
  rw [innerSL_apply_apply,PiLp.inner_apply,Fin.sum_univ_three]
  fin_cases i <;> simp [radialProj6Right_apply,stdBasis]

def radialPoint6 (z:E₆):OrbitPlane:=pairedRadialPoint radialProj6Left radialProj6Right z

def lift6 (f:OrbitPlane→ℝ):E₆→ℝ:=pairedRadialLift radialProj6Left radialProj6Right f

theorem radialPoint6_continuous:Continuous radialPoint6:=
  pairedRadialPoint_continuous radialProj6Left radialProj6Right

theorem lift6_smooth {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:DoublyEven f):
    ContDiff ℝ ∞ (lift6 f):=pairedRadialLift_smooth radialProj6Left radialProj6Right fs fe

theorem lift6_partial {f g h:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (hg:∀p,orbD 0 f p=p.1*g p)(hh:∀p,orbD 1 f p=p.2*h p)(i:Fin 6)(z:E₆):
    partialDeriv i (lift6 f) z=if i.val<3 then z i*lift6 g z else z i*lift6 h z:=by
  have H:=pairedRadialLift_hasFDerivAt radialProj6Left radialProj6Right fs hg hh z
  unfold partialDeriv lift6
  rw [H.fderiv]
  simp only [pairedRadialDerivative,add_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,radialProj6Left_inner,radialProj6Right_inner]
  split_ifs <;> simp [mul_comm]

private theorem lift6_coord_product (i j:Fin 6){f:E₆→ℝ}{z:E₆}
    (hf:DifferentiableAt ℝ f z):
    partialDeriv i (fun x=>x j*f x) z=(stdBasis i j)*f z+z j*partialDeriv i f z:=by
  have H:=((EuclideanSpace.proj j).hasFDerivAt (x:=z)).mul hf.hasFDerivAt
  unfold partialDeriv
  change fderiv ℝ ((⇑(EuclideanSpace.proj j : E₆→L[ℝ]ℝ))*f) z (stdBasis i)=_
  rw [H.fderiv]
  simp [mul_comm,add_comm]

/-- Complete radial trace formula, at the two axes as well as away
from them. -/
theorem lift6_laplacian {f g h:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:DoublyEven f)
    (gs:ContDiff ℝ ∞ g)(ge:DoublyEven g)(hs:ContDiff ℝ ∞ h)(he:DoublyEven h)
    (hg:∀p,orbD 0 f p=p.1*g p)(hh:∀p,orbD 1 f p=p.2*h p)(z:E₆):
    Δ (lift6 f) z=
      3*g (radialPoint6 z)+(radialPoint6 z).1*orbD 0 g (radialPoint6 z)+
      3*h (radialPoint6 z)+(radialPoint6 z).2*orbD 1 h (radialPoint6 z):=by
  obtain ⟨a,_,_,ha⟩:=doublyEven_quotientX gs ge
  obtain ⟨b,_,_,hb⟩:=doublyEven_quotientY gs ge
  obtain ⟨c,_,_,hc⟩:=doublyEven_quotientX hs he
  obtain ⟨d,_,_,hd⟩:=doublyEven_quotientY hs he
  have L:Δ (lift6 f) z=∑ i:Fin 6,partialDeriv i (partialDeriv i (lift6 f)) z:=by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (lift6 f) (EuclideanSpace.basisFun (Fin 6) ℝ)]
    have hd':DifferentiableAt ℝ (fderiv ℝ (lift6 f)) z:=
      (((lift6_smooth fs fe).fderiv_right (m:=∞) (by simp)).differentiable (by simp)) z
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
    unfold partialDeriv
    rw [fderiv_clm_apply hd' (differentiableAt_const (stdBasis i))]
    simp [ContinuousLinearMap.flip_apply]
  have D(i:Fin 6):partialDeriv i (lift6 f)=
      if i.val<3 then fun x=>x i*lift6 g x else fun x=>x i*lift6 h x:=by
    funext x
    rw [lift6_partial fs hg hh]
    split <;> rfl
  have J(i:Fin 6)(hi:i.val<3):partialDeriv i (partialDeriv i (lift6 f)) z=
      g (radialPoint6 z)+z i^2*a (radialPoint6 z):=by
    rw [D,ite_eq_left hi,lift6_coord_product i i ((lift6_smooth gs ge).differentiable (by simp) z),
      lift6_partial gs ha hb,ite_eq_left hi]
    simp [stdBasis,lift6,radialPoint6,pairedRadialLift]
    ring
  have K(i:Fin 6)(hi:¬i.val<3):partialDeriv i (partialDeriv i (lift6 f)) z=
      h (radialPoint6 z)+z i^2*d (radialPoint6 z):=by
    rw [D,ite_eq_right hi,lift6_coord_product i i ((lift6_smooth hs he).differentiable (by simp) z),
      lift6_partial hs hc hd,ite_eq_right hi]
    simp [stdBasis,lift6,radialPoint6,pairedRadialLift]
    ring
  rw [L,Fin.sum_univ_six,J 0 (by decide),J 1 (by decide),J 2 (by decide),
    K 3 (by decide),K 4 (by decide),K 5 (by decide),ha,hd]
  change _=3*g (radialPoint6 z)+‖radialProj6Left z‖*(‖radialProj6Left z‖*a (radialPoint6 z))+
    3*h (radialPoint6 z)+‖radialProj6Right z‖*(‖radialProj6Right z‖*d (radialPoint6 z))
  linear_combination -a (radialPoint6 z)*radialProj6Left_norm_sq z-
    d (radialPoint6 z)*radialProj6Right_norm_sq z

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
