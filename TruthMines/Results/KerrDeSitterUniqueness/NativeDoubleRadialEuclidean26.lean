/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleRadialEuclidean22
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialFourthTwist
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
import Mathlib.Tactic

/-! Genuine Euclidean 2+6 radial lift. The finite-coordinate trace
contains exactly two and six radial contributions; the derivative
quotients and all-axis smoothness are the existing native ones. -/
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
local notation "E₈" => EuclideanSpace ℝ (Fin 8)

private theorem sum_fin_eight (f:Fin 8→ℝ):
    (∑ i:Fin 8,f i)=f 0+f 1+f 2+f 3+f 4+f 5+f 6+f 7:=by
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ,Fin.sum_univ_six]
  change f 0+(f 1+(f 2+f 3+f 4+f 5+f 6+f 7))=_
  ring

def radialProj26Left:E₈→L[ℝ]E₂:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,z 1]
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro c x;ext i;fin_cases i <;> rfl}:E₈→ₗ[ℝ]E₂).toContinuousLinearMap

def radialProj26Right:E₈→L[ℝ]E₆:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 2,z 3,z 4,z 5,z 6,z 7]
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro c x;ext i;fin_cases i <;> rfl}:E₈→ₗ[ℝ]E₆).toContinuousLinearMap

theorem radialProj26Left_apply (z:E₈)(i:Fin 2):radialProj26Left z i=z (Fin.castAdd 6 i):=by
  fin_cases i <;> rfl

theorem radialProj26Right_apply (z:E₈)(i:Fin 6):radialProj26Right z i=z (Fin.natAdd 2 i):=by
  fin_cases i <;> rfl

theorem radialProj26Left_norm_sq (z:E₈):‖radialProj26Left z‖^2=z 0^2+z 1^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [radialProj26Left_apply,Real.norm_eq_abs,sq_abs]

theorem radialProj26Right_norm_sq (z:E₈):‖radialProj26Right z‖^2=z 2^2+z 3^2+z 4^2+z 5^2+z 6^2+z 7^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_six]
  simp [radialProj26Right_apply,Real.norm_eq_abs,sq_abs]

private theorem radialProj26Left_inner (z:E₈)(i:Fin 8):
    (innerSL ℝ (radialProj26Left z)) (radialProj26Left (stdBasis i))=if i.val<2 then z i else 0:=by
  rw [innerSL_apply_apply,PiLp.inner_apply,Fin.sum_univ_two]
  fin_cases i <;> simp [radialProj26Left_apply,stdBasis]

private theorem radialProj26Right_inner (z:E₈)(i:Fin 8):
    (innerSL ℝ (radialProj26Right z)) (radialProj26Right (stdBasis i))=if i.val<2 then 0 else z i:=by
  rw [innerSL_apply_apply,PiLp.inner_apply,Fin.sum_univ_six]
  fin_cases i <;> simp [radialProj26Right_apply,stdBasis]

def radialPoint26 (z:E₈):OrbitPlane:=pairedRadialPoint radialProj26Left radialProj26Right z
def lift26 (f:OrbitPlane→ℝ):E₈→ℝ:=pairedRadialLift radialProj26Left radialProj26Right f

theorem radialPoint26_continuous:Continuous radialPoint26:=
  pairedRadialPoint_continuous radialProj26Left radialProj26Right

theorem lift26_smooth {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:DoublyEven f):
    ContDiff ℝ ∞ (lift26 f):=pairedRadialLift_smooth radialProj26Left radialProj26Right fs fe

theorem lift26_partial {f g h:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (hg:∀p,orbD 0 f p=p.1*g p)(hh:∀p,orbD 1 f p=p.2*h p)(i:Fin 8)(z:E₈):
    partialDeriv i (lift26 f) z=if i.val<2 then z i*lift26 g z else z i*lift26 h z:=by
  have H:=pairedRadialLift_hasFDerivAt radialProj26Left radialProj26Right fs hg hh z
  unfold partialDeriv lift26
  rw [H.fderiv]
  simp only [pairedRadialDerivative,add_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,radialProj26Left_inner,radialProj26Right_inner]
  split_ifs <;> simp [mul_comm]

private theorem lift26_coord_product (i j:Fin 8){f:E₈→ℝ}{z:E₈}
    (hf:DifferentiableAt ℝ f z):
    partialDeriv i (fun x=>x j*f x) z=(stdBasis i j)*f z+z j*partialDeriv i f z:=by
  have H:=((EuclideanSpace.proj j).hasFDerivAt (x:=z)).mul hf.hasFDerivAt
  unfold partialDeriv
  change fderiv ℝ ((⇑(EuclideanSpace.proj j : E₈→L[ℝ]ℝ))*f) z (stdBasis i)=_
  rw [H.fderiv]
  simp [mul_comm,add_comm]

theorem lift26_laplacian {f g h:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:DoublyEven f)
    (gs:ContDiff ℝ ∞ g)(ge:DoublyEven g)(hs:ContDiff ℝ ∞ h)(he:DoublyEven h)
    (hg:∀p,orbD 0 f p=p.1*g p)(hh:∀p,orbD 1 f p=p.2*h p)(z:E₈):
    Δ (lift26 f) z=
      2*g (radialPoint26 z)+(radialPoint26 z).1*orbD 0 g (radialPoint26 z)+
      6*h (radialPoint26 z)+(radialPoint26 z).2*orbD 1 h (radialPoint26 z):=by
  obtain ⟨a,_,_,ha⟩:=doublyEven_quotientX gs ge
  obtain ⟨b,_,_,hb⟩:=doublyEven_quotientY gs ge
  obtain ⟨c,_,_,hc⟩:=doublyEven_quotientX hs he
  obtain ⟨d,_,_,hd⟩:=doublyEven_quotientY hs he
  have L:Δ (lift26 f) z=∑ i:Fin 8,partialDeriv i (partialDeriv i (lift26 f)) z:=by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (lift26 f) (EuclideanSpace.basisFun (Fin 8) ℝ)]
    have hd':DifferentiableAt ℝ (fderiv ℝ (lift26 f)) z:=
      (((lift26_smooth fs fe).fderiv_right (m:=∞) (by simp)).differentiable (by simp)) z
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
    unfold partialDeriv
    rw [fderiv_clm_apply hd' (differentiableAt_const (stdBasis i))]
    simp [ContinuousLinearMap.flip_apply]
  have D(i:Fin 8):partialDeriv i (lift26 f)=
      if i.val<2 then fun x=>x i*lift26 g x else fun x=>x i*lift26 h x:=by
    funext x
    rw [lift26_partial fs hg hh]
    split <;> rfl
  have J(i:Fin 8)(hi:i.val<2):partialDeriv i (partialDeriv i (lift26 f)) z=
      g (radialPoint26 z)+z i^2*a (radialPoint26 z):=by
    rw [D,ite_eq_left hi,lift26_coord_product i i ((lift26_smooth gs ge).differentiable (by simp) z),
      lift26_partial gs ha hb,ite_eq_left hi]
    simp [stdBasis,lift26,radialPoint26,pairedRadialLift]
    ring
  have K(i:Fin 8)(hi:¬i.val<2):partialDeriv i (partialDeriv i (lift26 f)) z=
      h (radialPoint26 z)+z i^2*d (radialPoint26 z):=by
    rw [D,ite_eq_right hi,lift26_coord_product i i ((lift26_smooth hs he).differentiable (by simp) z),
      lift26_partial hs hc hd,ite_eq_right hi]
    simp [stdBasis,lift26,radialPoint26,pairedRadialLift]
    ring
  rw [L,sum_fin_eight,J 0 (by decide),J 1 (by decide),K 2 (by decide),K 3 (by decide),K 4 (by decide),K 5 (by decide),K 6 (by decide),K 7 (by decide),ha,hd]
  change _=2*g (radialPoint26 z)+‖radialProj26Left z‖*(‖radialProj26Left z‖*a (radialPoint26 z))+
      6*h (radialPoint26 z)+‖radialProj26Right z‖*(‖radialProj26Right z‖*d (radialPoint26 z))
  linear_combination -a (radialPoint26 z)*radialProj26Left_norm_sq z-d (radialPoint26 z)*radialProj26Right_norm_sq z

theorem lift26_laplacian_offAxis {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:DoublyEven f)
    {z:E₈}(hx:0<(radialPoint26 z).1)(hy:0<(radialPoint26 z).2):
    Δ (lift26 f) z=flatTwistRadialLaplacian true f (radialPoint26 z):=by
  obtain ⟨g,gs,ge,hg⟩:=doublyEven_quotientX fs fe
  obtain ⟨h,hs,he,hh⟩:=doublyEven_quotientY fs fe
  let p:=radialPoint26 z
  have gx:orbD 0 (orbD 0 f) p=g p+p.1*orbD 0 g p:=by
    rw [show orbD 0 f=fun p=>p.1*g p from funext hg,
      orbD_mul contDiff_fst gs,density_coordD0,one_mul]
  have gy:orbD 1 (orbD 1 f) p=h p+p.2*orbD 1 h p:=by
    rw [show orbD 1 f=fun p=>p.2*h p from funext hh,
      orbD_mul contDiff_snd hs,coordSndD1,one_mul]
  rw [lift26_laplacian fs fe gs ge hs he hg hh]
  unfold flatTwistRadialLaplacian flatRadialLaplacian
  change 2*g p+p.1*orbD 0 g p+6*h p+p.2*orbD 1 h p=
    (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p+
    flatRadialCoefficientX true p*orbD 0 f p+flatRadialCoefficientY true p*orbD 1 f p+
    4*orbD 1 f p/p.2
  rw [gx,gy,hg,hh]
  simp only [inv_one,one_pow,one_mul,flatRadialCoefficientX,flatRadialCoefficientY,ite_true]
  have hx' : p.1 ≠ 0 := hx.ne'
  have hy' : p.2 ≠ 0 := hy.ne'
  field_simp [hx',hy']
  ring

theorem lift26_gradientDot {f q:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:DoublyEven f)
    (qs:ContDiff ℝ ∞ q)(qe:DoublyEven q)(z:E₈):
    ∑ i:Fin 8,partialDeriv i (lift26 f) z*partialDeriv i (lift26 q) z=
      orbD 0 f (radialPoint26 z)*orbD 0 q (radialPoint26 z)+
      orbD 1 f (radialPoint26 z)*orbD 1 q (radialPoint26 z):=by
  obtain ⟨g,_,_,hg⟩:=doublyEven_quotientX fs fe
  obtain ⟨h,_,_,hh⟩:=doublyEven_quotientY fs fe
  obtain ⟨a,_,_,ha⟩:=doublyEven_quotientX qs qe
  obtain ⟨b,_,_,hb⟩:=doublyEven_quotientY qs qe
  rw [sum_fin_eight]
  simp only [lift26_partial fs hg hh,lift26_partial qs ha hb,show (0:Fin 8).val<2 by decide,
    show (1:Fin 8).val<2 by decide,show ¬(2:Fin 8).val<2 by decide,
    show ¬(3:Fin 8).val<2 by decide,
    show ¬(4:Fin 8).val<2 by decide,
    show ¬(5:Fin 8).val<2 by decide,
    show ¬(6:Fin 8).val<2 by decide,
    show ¬(7:Fin 8).val<2 by decide,
    ite_true,ite_false,hg,hh,ha,hb]
  let p:=radialPoint26 z
  change _=(‖radialProj26Left z‖*g p)*(‖radialProj26Left z‖*a p)+
      (‖radialProj26Right z‖*h p)*(‖radialProj26Right z‖*b p)
  change (z 0*g p*(z 0*a p)+z 1*g p*(z 1*a p)+z 2*h p*(z 2*b p)+z 3*h p*(z 3*b p)+z 4*h p*(z 4*b p)+z 5*h p*(z 5*b p)+z 6*h p*(z 6*b p)+z 7*h p*(z 7*b p))=_
  linear_combination -g p*a p*radialProj26Left_norm_sq z-h p*b p*radialProj26Right_norm_sq z

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
