/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeDoubleEvenRadialLift
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFlatRadialDriftAlgebra
import all TruthMines.Results.KerrDeSitterUniqueness.NativeHorizonDensityLift
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPhysicalDensity6
import Mathlib.Tactic

/-! The genuine two-plus-two Euclidean lift used by the axial
regular-field equation at a corner. The Laplace and divergence
formulae are actual derivatives; the smooth trace formula keeps
the true values at zero radial coordinates. The undivided
planar radial formula is used only at positive radii. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff RealInnerProductSpace BigOperators Laplacian
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency

namespace TruthMines.Results.KerrDeSitterUniqueness.RadialLift

def radialProj22Left:E₄→L[ℝ]E₂:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 0,z 1]
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro c x;ext i;fin_cases i <;> rfl}:E₄→ₗ[ℝ]E₂).toContinuousLinearMap

def radialProj22Right:E₄→L[ℝ]E₂:=
  ({toFun:=fun z=>WithLp.toLp 2 ![z 2,z 3]
    map_add':=by intro x y;ext i;fin_cases i <;> rfl
    map_smul':=by intro c x;ext i;fin_cases i <;> rfl}:E₄→ₗ[ℝ]E₂).toContinuousLinearMap

theorem radialProj22Left_apply (z:E₄)(i:Fin 2):radialProj22Left z i=z (Fin.castAdd 2 i):=by
  fin_cases i <;> rfl

theorem radialProj22Right_apply (z:E₄)(i:Fin 2):radialProj22Right z i=z (Fin.natAdd 2 i):=by
  fin_cases i <;> rfl

theorem radialProj22Left_norm_sq (z:E₄):‖radialProj22Left z‖^2=z 0^2+z 1^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [radialProj22Left_apply,Real.norm_eq_abs,sq_abs]

theorem radialProj22Right_norm_sq (z:E₄):‖radialProj22Right z‖^2=z 2^2+z 3^2:=by
  rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
  simp [radialProj22Right_apply,Real.norm_eq_abs,sq_abs]

private theorem radialProj22Left_inner (z:E₄)(i:Fin 4):
    (innerSL ℝ (radialProj22Left z)) (radialProj22Left (stdBasis i))=if i.val<2 then z i else 0:=by
  rw [innerSL_apply_apply,PiLp.inner_apply,Fin.sum_univ_two]
  fin_cases i <;> simp [radialProj22Left_apply,stdBasis]

private theorem radialProj22Right_inner (z:E₄)(i:Fin 4):
    (innerSL ℝ (radialProj22Right z)) (radialProj22Right (stdBasis i))=if i.val<2 then 0 else z i:=by
  rw [innerSL_apply_apply,PiLp.inner_apply,Fin.sum_univ_two]
  fin_cases i <;> simp [radialProj22Right_apply,stdBasis]

def radialPoint22 (z:E₄):OrbitPlane:=pairedRadialPoint radialProj22Left radialProj22Right z
def lift22 (f:OrbitPlane→ℝ):E₄→ℝ:=pairedRadialLift radialProj22Left radialProj22Right f

theorem radialPoint22_continuous:Continuous radialPoint22:=
  pairedRadialPoint_continuous radialProj22Left radialProj22Right

theorem lift22_smooth {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:DoublyEven f):
    ContDiff ℝ ∞ (lift22 f):=pairedRadialLift_smooth radialProj22Left radialProj22Right fs fe

theorem lift22_partial {f g h:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)
    (hg:∀p,orbD 0 f p=p.1*g p)(hh:∀p,orbD 1 f p=p.2*h p)(i:Fin 4)(z:E₄):
    partialDeriv i (lift22 f) z=if i.val<2 then z i*lift22 g z else z i*lift22 h z:=by
  have H:=pairedRadialLift_hasFDerivAt radialProj22Left radialProj22Right fs hg hh z
  unfold partialDeriv lift22
  rw [H.fderiv]
  simp only [pairedRadialDerivative,add_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,radialProj22Left_inner,radialProj22Right_inner]
  split_ifs <;> simp [mul_comm]

private theorem lift22_coord_product (i j:Fin 4){f:E₄→ℝ}{z:E₄}
    (hf:DifferentiableAt ℝ f z):
    partialDeriv i (fun x=>x j*f x) z=(stdBasis i j)*f z+z j*partialDeriv i f z:=by
  have H:=((EuclideanSpace.proj j).hasFDerivAt (x:=z)).mul hf.hasFDerivAt
  unfold partialDeriv
  change fderiv ℝ ((⇑(EuclideanSpace.proj j : E₄→L[ℝ]ℝ))*f) z (stdBasis i)=_
  rw [H.fderiv]
  simp [mul_comm,add_comm]

/-- The actual everywhere regular Euclidean trace, including both
radial origins. -/
theorem lift22_laplacian {f g h:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:DoublyEven f)
    (gs:ContDiff ℝ ∞ g)(ge:DoublyEven g)(hs:ContDiff ℝ ∞ h)(he:DoublyEven h)
    (hg:∀p,orbD 0 f p=p.1*g p)(hh:∀p,orbD 1 f p=p.2*h p)(z:E₄):
    Δ (lift22 f) z=
      2*g (radialPoint22 z)+(radialPoint22 z).1*orbD 0 g (radialPoint22 z)+
      2*h (radialPoint22 z)+(radialPoint22 z).2*orbD 1 h (radialPoint22 z):=by
  obtain ⟨a,_,_,ha⟩:=doublyEven_quotientX gs ge
  obtain ⟨b,_,_,hb⟩:=doublyEven_quotientY gs ge
  obtain ⟨c,_,_,hc⟩:=doublyEven_quotientX hs he
  obtain ⟨d,_,_,hd⟩:=doublyEven_quotientY hs he
  have L:Δ (lift22 f) z=∑ i:Fin 4,partialDeriv i (partialDeriv i (lift22 f)) z:=by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (lift22 f) (EuclideanSpace.basisFun (Fin 4) ℝ)]
    have hd':DifferentiableAt ℝ (fderiv ℝ (lift22 f)) z:=
      (((lift22_smooth fs fe).fderiv_right (m:=∞) (by simp)).differentiable (by simp)) z
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
    unfold partialDeriv
    rw [fderiv_clm_apply hd' (differentiableAt_const (stdBasis i))]
    simp [ContinuousLinearMap.flip_apply]
  have D(i:Fin 4):partialDeriv i (lift22 f)=
      if i.val<2 then fun x=>x i*lift22 g x else fun x=>x i*lift22 h x:=by
    funext x
    rw [lift22_partial fs hg hh]
    split <;> rfl
  have J(i:Fin 4)(hi:i.val<2):partialDeriv i (partialDeriv i (lift22 f)) z=
      g (radialPoint22 z)+z i^2*a (radialPoint22 z):=by
    rw [D,ite_eq_left hi,lift22_coord_product i i ((lift22_smooth gs ge).differentiable (by simp) z),
      lift22_partial gs ha hb,ite_eq_left hi]
    simp [stdBasis,lift22,radialPoint22,pairedRadialLift]
    ring
  have K(i:Fin 4)(hi:¬i.val<2):partialDeriv i (partialDeriv i (lift22 f)) z=
      h (radialPoint22 z)+z i^2*d (radialPoint22 z):=by
    rw [D,ite_eq_right hi,lift22_coord_product i i ((lift22_smooth hs he).differentiable (by simp) z),
      lift22_partial hs hc hd,ite_eq_right hi]
    simp [stdBasis,lift22,radialPoint22,pairedRadialLift]
    ring
  rw [L,Fin.sum_univ_four,J 0 (by decide),J 1 (by decide),K 2 (by decide),K 3 (by decide),ha,hd]
  change _=2*g (radialPoint22 z)+‖radialProj22Left z‖*(‖radialProj22Left z‖*a (radialPoint22 z))+
    2*h (radialPoint22 z)+‖radialProj22Right z‖*(‖radialProj22Right z‖*d (radialPoint22 z))
  linear_combination -a (radialPoint22 z)*radialProj22Left_norm_sq z-
    d (radialPoint22 z)*radialProj22Right_norm_sq z

theorem lift22_laplacian_offAxis {f:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:DoublyEven f)
    {z:E₄}(hx:0<(radialPoint22 z).1)(hy:0<(radialPoint22 z).2):
    Δ (lift22 f) z=flatRadialLaplacian true true f (radialPoint22 z):=by
  obtain ⟨g,gs,ge,hg⟩:=doublyEven_quotientX fs fe
  obtain ⟨h,hs,he,hh⟩:=doublyEven_quotientY fs fe
  let p:=radialPoint22 z
  have gx:orbD 0 (orbD 0 f) p=g p+p.1*orbD 0 g p:=by
    rw [show orbD 0 f=fun p=>p.1*g p from funext hg,
      orbD_mul contDiff_fst gs,density_coordD0,one_mul]
  have gy:orbD 1 (orbD 1 f) p=h p+p.2*orbD 1 h p:=by
    rw [show orbD 1 f=fun p=>p.2*h p from funext hh,
      orbD_mul contDiff_snd hs,coordSndD1,one_mul]
  rw [lift22_laplacian fs fe gs ge hs he hg hh]
  unfold flatRadialLaplacian
  change 2*g p+p.1*orbD 0 g p+2*h p+p.2*orbD 1 h p=
    (1:ℝ)⁻¹^2*orbD 0 (orbD 0 f) p+orbD 1 (orbD 1 f) p+
    flatRadialCoefficientX true p*orbD 0 f p+flatRadialCoefficientY true p*orbD 1 f p
  rw [gx,gy,hg,hh]
  simp only [inv_one,one_pow,one_mul,flatRadialCoefficientX,flatRadialCoefficientY,ite_true]
  have hx' : p.1 ≠ 0 := hx.ne'
  have hy' : p.2 ≠ 0 := hy.ne'
  field_simp [hx', hy']
  ring

/-- True gradient pairing, including both axes by the two exact
normal derivative quotients. -/
theorem lift22_gradientDot {f q:OrbitPlane→ℝ}(fs:ContDiff ℝ ∞ f)(fe:DoublyEven f)
    (qs:ContDiff ℝ ∞ q)(qe:DoublyEven q)(z:E₄):
    ∑ i:Fin 4,partialDeriv i (lift22 f) z*partialDeriv i (lift22 q) z=
      orbD 0 f (radialPoint22 z)*orbD 0 q (radialPoint22 z)+
      orbD 1 f (radialPoint22 z)*orbD 1 q (radialPoint22 z):=by
  obtain ⟨g,_,_,hg⟩:=doublyEven_quotientX fs fe
  obtain ⟨h,_,_,hh⟩:=doublyEven_quotientY fs fe
  obtain ⟨a,_,_,ha⟩:=doublyEven_quotientX qs qe
  obtain ⟨b,_,_,hb⟩:=doublyEven_quotientY qs qe
  rw [Fin.sum_univ_four]
  simp only [lift22_partial fs hg hh,lift22_partial qs ha hb,show (0:Fin 4).val<2 by decide,
    show (1:Fin 4).val<2 by decide,show ¬(2:Fin 4).val<2 by decide,show ¬(3:Fin 4).val<2 by decide,
    ite_true,ite_false,hg,hh,ha,hb]
  let p:=radialPoint22 z
  change _=(‖radialProj22Left z‖*g p)*(‖radialProj22Left z‖*a p)+
    (‖radialProj22Right z‖*h p)*(‖radialProj22Right z‖*b p)
  change (z 0*g p)*(z 0*a p)+(z 1*g p)*(z 1*a p)+
    (z 2*h p)*(z 2*b p)+(z 3*h p)*(z 3*b p)=_
  linear_combination -g p*a p*radialProj22Left_norm_sq z-h p*b p*radialProj22Right_norm_sq z

private theorem lift22_partial_mul (i:Fin 4){f g:E₄→ℝ}{z:E₄}
    (hf:DifferentiableAt ℝ f z)(hg:DifferentiableAt ℝ g z):
    partialDeriv i (fun w=>f w*g w) z=partialDeriv i f z*g z+f z*partialDeriv i g z:=by
  have H:=hf.hasFDerivAt.mul hg.hasFDerivAt
  unfold partialDeriv
  change (fderiv ℝ (f * g) z) (stdBasis i) = _
  rw [H.fderiv]
  simp [mul_comm,add_comm]

/-- Off-axis actual divergence of the lifted vector source. -/
theorem lift22_divGradient_offAxis {v q:OrbitPlane→ℝ}(vs:ContDiff ℝ ∞ v)(ve:DoublyEven v)
    (qs:ContDiff ℝ ∞ q)(qe:DoublyEven q){z:E₄}
    (hx:0<(radialPoint22 z).1)(hy:0<(radialPoint22 z).2):
    ∑ i:Fin 4,partialDeriv i (fun w=>lift22 v w*partialDeriv i (lift22 q) w) z=
      flatRadialDivGradient true true v q (radialPoint22 z):=by
  have hq:=lift22_smooth qs qe
  have hv:=lift22_smooth vs ve
  have D(i:Fin 4):DifferentiableAt ℝ (partialDeriv i (lift22 q)) z:=by
    exact ((hq.fderiv_right (m:=∞) (by simp)).contDiffAt.clm_apply contDiffAt_const).differentiableAt (by simp)
  simp_rw [lift22_partial_mul _ (hv.differentiable (by simp) z) (D _),Finset.sum_add_distrib,
    ←Finset.mul_sum]
  have H:Δ (lift22 q) z=∑ i:Fin 4,partialDeriv i (partialDeriv i (lift22 q)) z:=by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis
      (lift22 q) (EuclideanSpace.basisFun (Fin 4) ℝ)]
    apply Finset.sum_congr rfl
    intro i _
    rw [iteratedFDeriv_two_apply,EuclideanSpace.basisFun_apply]
    unfold partialDeriv
    rw [fderiv_clm_apply ((hq.fderiv_right (m:=∞) (by simp)).differentiable (by simp) z)
      (differentiableAt_const (stdBasis i))]
    simp [ContinuousLinearMap.flip_apply]
  rw [←H,lift22_laplacian_offAxis qs qe hx hy,lift22_gradientDot vs ve qs qe,
    flatRadialDivGradient_eq true true (qs.of_le (by simp : (2:ℕ∞) ≤ ∞)).contDiffAt (vs.differentiable (by simp) _)]
  change _=v (radialPoint22 z)*flatRadialLaplacian true true q (radialPoint22 z)+
    conformalDot 1 q v (radialPoint22 z)
  unfold conformalDot
  change _=v (radialPoint22 z)*flatRadialLaplacian true true q (radialPoint22 z)+
    ((1:ℝ)⁻¹^2*(orbD 0 q (radialPoint22 z)*orbD 0 v (radialPoint22 z))+
      orbD 1 q (radialPoint22 z)*orbD 1 v (radialPoint22 z))
  change _+v (radialPoint22 z)*flatRadialLaplacian true true q (radialPoint22 z)=_
  norm_num
  ring

end TruthMines.Results.KerrDeSitterUniqueness.RadialLift
end
