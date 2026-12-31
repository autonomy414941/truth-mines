/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldActualProfiles
public import TruthMines.Results.KerrDeSitterUniqueness.UltracoldLogCalculus
public import TruthMines.Results.KerrDeSitterAreaAndTubeRigidity.HorizonEquations
public import TruthMines.Results.KerrDeSitterUniqueness.ScalarEinsteinEquations
import Mathlib.Tactic

/-! The genuine reduced Einstein equation for the regular axial
logarithmic density and its shifted ultracold comparison. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Real Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
variable (S:Space)
def srcReg (p:OrbitPlane):ℝ:=S.a p+log (S.v₀ p)
def srcK (p:OrbitPlane):ℝ:=S.a p+log (S.V p)
def srcU (p:OrbitPlane):ℝ:=2*log (S.V p)
theorem srcReg_smooth:ContDiff ℝ ∞ (srcReg S):=
  S.a_smooth.add (S.v₀_smooth.log (fun p=>(vProfile_pos S p).ne'))

theorem srcReg_horizons (y:ℝ):orbD 0 (srcReg S) (0,y)=0 ∧ orbD 0 (srcReg S) (π,y)=0:=by
  have ref:IsReflectedEven2D (srcReg S):=by
    intro x y
    obtain ⟨a,b,c,d⟩:=S.a_reflected x y
    obtain ⟨e,f,g,h⟩:=S.v₀_reflected x y
    unfold srcReg
    exact ⟨by rw [a,e],by rw [b,f],by rw [c,g],by rw [d,h]⟩
  exact ⟨reflected_derivativeX_zero (srcReg_smooth S) ref (p:=(0,y)) (by simp),
    reflected_derivativeX_zero (srcReg_smooth S) ref (p:=(π,y)) (by simp)⟩

theorem srcK_germ (p:OrbitPlane)(hp:p∈Exterior):
    srcK S=ᶠ[𝓝 p] fun z=>srcReg S z+log (sin z.2):=by
  filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with z hz
  unfold srcK srcReg TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V
  rw [log_mul (sin_pos_of_pos_of_lt_pi hz.2.1 hz.2.2).ne' (vProfile_pos S z).ne']
  ring

theorem srcK_first (p:OrbitPlane)(hp:p∈Exterior):
    orbD 0 (srcK S) p=orbD 0 (srcReg S) p ∧
    orbD 1 (srcK S) p=orbD 1 (srcReg S) p+cos p.2/sin p.2:=by
  have dlog:HasFDerivAt (fun p:OrbitPlane=>log (sin p.2))
      ((cos p.2/sin p.2) • ContinuousLinearMap.snd ℝ ℝ ℝ) p:=
    ((hasDerivAt_sin p.2).log (sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2).ne').comp_hasFDerivAt p
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  have d:=((srcReg_smooth S).differentiable (by simp) p).hasFDerivAt.add dlog
  have d':HasFDerivAt (srcK S) _ p:=d.congr_of_eventuallyEq (srcK_germ S p hp)
  unfold orbD
  rw [d'.fderiv]
  simp [planarBasis]

theorem cot_rate {y:ℝ}(hy:y∈Ioo 0 π):HasDerivAt (fun y=>cos y/sin y) (-1/(sin y)^2) y:=by
  have d:HasDerivAt (fun y=>cos y/sin y) _ y:=(hasDerivAt_cos y).div (hasDerivAt_sin y)
    (sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne'
  convert d using 1
  field_simp [(sin_pos_of_pos_of_lt_pi hy.1 hy.2).ne']
  nlinarith [sin_sq_add_cos_sq y]

theorem srcK_lap (p:OrbitPlane)(hp:p∈Exterior):
    conformalLaplacian S.μ (srcK S) p= S.μ⁻¹^2*orbD 0 (orbD 0 (srcReg S)) p+
      orbD 1 (orbD 1 (srcReg S)) p-1/(sin p.2)^2:=by
  have hx:orbD 0 (srcK S)=ᶠ[𝓝 p] orbD 0 (srcReg S):=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with z hz using (srcK_first S z hz).1
  have hy:orbD 1 (srcK S)=ᶠ[𝓝 p] fun z=>orbD 1 (srcReg S) z+cos z.2/sin z.2:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with z hz using (srcK_first S z hz).2
  have d:=((orbD_smooth (srcReg_smooth S) 1).differentiable (by simp) p).hasFDerivAt.add
    ((cot_rate hp.2).comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt)
  have d':HasFDerivAt (orbD 1 (srcK S)) _ p:=d.congr_of_eventuallyEq hy
  change S.μ⁻¹^2*orbD 0 (orbD 0 (srcK S)) p+orbD 1 (orbD 1 (srcK S)) p=_
  unfold orbD
  rw [hx.fderiv_eq,d'.fderiv]
  simp [planarBasis,div_eq_mul_inv]
  have e0:orbD 0 (srcReg S)=fun q=>fderiv ℝ (srcReg S) q (1,0):=by
    funext q; simp [orbD,planarBasis]
  have e1:orbD 1 (srcReg S)=fun q=>fderiv ℝ (srcReg S) q (0,1):=by
    funext q; simp [orbD,planarBasis]
  rw [e0,e1]
  ring

theorem srcK_field_dir (p:OrbitPlane)(hp:p∈Exterior)(i:OrbitSlot):
    orbD i (srcK S) p=orbD i S.a p+orbD i S.V p/S.V p:=by
  have d:=((S.a_smooth.differentiable (by simp) p).hasFDerivAt.add
    (((V_smooth S).differentiable (by simp) p).hasFDerivAt.log (V_pos S hp).ne'))
  change HasFDerivAt (srcK S) _ p at d
  unfold orbD
  rw [d.fderiv]
  simp [div_eq_mul_inv,mul_comm]

theorem srcK_field_second (p:OrbitPlane)(hp:p∈Exterior)(i:OrbitSlot):
    orbD i (orbD i (srcK S)) p=orbD i (orbD i S.a) p+orbD i (orbD i S.V) p/S.V p-
      (orbD i S.V p/S.V p)^2:=by
  have e:orbD i (srcK S)=ᶠ[𝓝 p] fun q=>orbD i S.a q+orbD i S.V q/S.V q:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using srcK_field_dir S q hq i
  have da:=((orbD_smooth S.a_smooth i).differentiable (by simp) p).hasFDerivAt
  have dv:=((orbD_smooth (V_smooth S) i).differentiable (by simp) p).hasFDerivAt
  have v:=((V_smooth S).differentiable (by simp) p).hasFDerivAt
  have vi:=((hasDerivAt_id (S.V p)).inv (V_pos S hp).ne').comp_hasFDerivAt p v
  have d:=da.add (dv.mul vi)
  change HasFDerivAt (fun q=>orbD i S.a q+orbD i S.V q*(S.V q)⁻¹) _ p at d
  have ee:orbD i (srcK S)=ᶠ[𝓝 p] fun q=>orbD i S.a q+orbD i S.V q*(S.V q)⁻¹:=by
    simpa only [div_eq_mul_inv] using e
  have dd:=d.congr_of_eventuallyEq ee
  unfold orbD
  rw [dd.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,Function.comp_apply,Pi.inv_apply,id_eq,orbD]
  field_simp [(V_pos S hp).ne']
  ring

theorem srcK_field_lap (p:OrbitPlane)(hp:p∈Exterior):
    conformalLaplacian S.μ (srcK S) p=conformalLaplacian S.μ S.a p+
      conformalLaplacian S.μ S.V p/S.V p-conformalDot S.μ S.V S.V p/(S.V p)^2:=by
  change S.μ⁻¹^2*orbD 0 (orbD 0 (srcK S)) p+orbD 1 (orbD 1 (srcK S)) p=_
  rw [srcK_field_second S p hp 0,srcK_field_second S p hp 1]
  change _=S.μ⁻¹^2*orbD 0 (orbD 0 S.a) p+orbD 1 (orbD 1 S.a) p+
    (S.μ⁻¹^2*orbD 0 (orbD 0 S.V) p+orbD 1 (orbD 1 S.V) p)/S.V p-
    (S.μ⁻¹^2*(orbD 0 S.V p*orbD 0 S.V p)+orbD 1 S.V p*orbD 1 S.V p)/(S.V p)^2
  ring

variable (T0:GlobalTwist S)
theorem actual_routhian (p:OrbitPlane)(hp:p∈Exterior):
    conformalLaplacian S.μ (srcK S) p+S.Λ*exp (2*S.a p)+conformalDot S.μ S.V S.V p/(S.V p)^2+
      conformalDot S.μ T0.Y T0.Y p/(4*(S.V p)^4)=0 ∧
    conformalLaplacian S.μ (fun q=>S.U q*S.V q) p= -2*S.Λ*Real.exp (2*S.a p)*S.U p*S.V p:=by
  constructor
  · have E:=scalar_A S T0 hp
    have F:=scalar_V S T0 hp
    unfold conformalEqA at E
    unfold conformalEqV at F
    rw [srcK_field_lap S p hp]
    linear_combination (norm := (field_simp [(U_pos S hp).ne',(V_pos S hp).ne'];ring)) E+(S.V p)⁻¹*F
  · have eq:=conformal_areaEigen_of_eqV_eqU S.μ S.Λ (Y:=T0.Y) (a:=S.a)
      (((U_smooth S).of_le (by simp)).contDiffAt : ContDiffAt ℝ 2 S.U p)
      (((V_smooth S).of_le (by simp)).contDiffAt : ContDiffAt ℝ 2 S.V p)
      (U_pos S hp).ne' (V_pos S hp).ne'
    rw [scalar_V S T0 hp,scalar_U S T0 hp,mul_zero,mul_zero,zero_add] at eq
    linear_combination -eq

theorem source_inequality (ε:ℝ)(hε:ε^2=1)(x y:ℝ)(hp:(x,y)∈Exterior):
    S.μ⁻¹^2*orbD 0 (orbD 0 (srcReg S)) (x,y)+orbD 1 (orbD 1 (srcReg S)) (x,y)-
      1/(sin y)^2+S.Λ*Real.exp (2*S.a (x,y))+
      (1/4)*((Uvel S x y)^2+(Jvel S T0 ε x y)^2)≤0:=by
  let p:OrbitPlane:=(x,y)
  have e: conformalLaplacian S.μ (srcK S) p+S.Λ*exp (2*S.a p)+
      conformalDot S.μ S.V S.V p/(S.V p)^2+conformalDot S.μ T0.Y T0.Y p/(4*(S.V p)^4)=0:=
    (actual_routhian S T0 p hp).1
  rw [srcK_lap S p hp] at e
  change S.μ⁻¹^2*orbD 0 (orbD 0 (srcReg S)) p+orbD 1 (orbD 1 (srcReg S)) p-
    1/(sin p.2)^2+S.Λ*exp (2*S.a p)+
    (S.μ⁻¹^2*(orbD 0 S.V p*orbD 0 S.V p)+orbD 1 S.V p*orbD 1 S.V p)/(S.V p)^2+
    (S.μ⁻¹^2*(orbD 0 T0.Y p*orbD 0 T0.Y p)+orbD 1 T0.Y p*orbD 1 T0.Y p)/(4*S.V p^4)=0 at e
  have e2:S.μ⁻¹^2*(orbD 0 S.V p)^2/(S.V p)^2+S.μ⁻¹^2*(orbD 0 T0.Y p)^2/(4*S.V p^4)≥0:=by positivity
  unfold Uvel Jvel
  change S.μ⁻¹^2*orbD 0 (orbD 0 (srcReg S)) p+orbD 1 (orbD 1 (srcReg S)) p-
    1/(sin p.2)^2+S.Λ*exp (2*S.a p)+(1/4)*((2*orbD 1 S.V p/S.V p)^2+
      (ε*orbD 1 T0.Y p/S.V p^2)^2)≤0
  simp only [div_pow,mul_pow,hε,one_mul]
  calc
    _=-(S.μ⁻¹^2*(orbD 0 S.V p)^2/(S.V p)^2+S.μ⁻¹^2*(orbD 0 T0.Y p)^2/(4*S.V p^4)):=by
      linear_combination e
    _≤0:=neg_nonpos.mpr e2

variable (C:RefClock)(scale:ℝ)
def Kdiff (p:OrbitPlane):ℝ:=srcReg S p-refReg C S.Λ p.2-log scale/2
def Kdy (p:OrbitPlane):ℝ:=orbD 1 (srcReg S) p-deriv (refReg C S.Λ) p.2
def Kyy (p:OrbitPlane):ℝ:=orbD 1 (orbD 1 (srcReg S)) p-deriv (deriv (refReg C S.Λ)) p.2
def Kxx (p:OrbitPlane):ℝ:=orbD 0 (orbD 0 (srcReg S)) p
def deltaA (p:OrbitPlane):ℝ:=S.a p-refa C S.Λ p.2

theorem Kdiff_rate (x:ℝ){y:ℝ}(hy:y∈Icc 0 π):
    HasDerivAt (fun y=>Kdiff S C scale (x,y)) (Kdy S C (x,y)) y:=by
  have d:HasDerivAt (fun y=>Kdiff S C scale (x,y)) _ y:=
    ((sliceY_hasDeriv (srcReg_smooth S) x y).sub
      ((refReg_smoothAt C S.Λ S.Λ_pos hy).differentiableAt (by simp)).hasDerivAt).sub_const _
  exact d
theorem Kdy_rate (x:ℝ){y:ℝ}(hy:y∈Ioo 0 π):
    HasDerivAt (fun y=>Kdy S C (x,y)) (Kyy S C (x,y)) y:=by
  have hs:ContDiffAt ℝ ∞ (deriv (refReg C S.Λ)) y:=
    (refReg_smoothAt C S.Λ S.Λ_pos (Ioo_subset_Icc_self hy)).derivWithin (by simp)
  exact (sliceY_hasDeriv (orbD_smooth (srcReg_smooth S) 1) x y).sub (hs.differentiableAt (by simp)).hasDerivAt

theorem deltaK_identity (hs:0<scale)(x:ℝ){y:ℝ}(hy:y∈Icc 0 π):
    2*Kdiff S C scale (x,y)=2*deltaA S C (x,y)+log (Z S C scale x y):=by
  unfold Kdiff srcReg refReg deltaA Z
  have hv:=vProfile_pos S (x,y)
  have hr:=refv_pos C S.Λ S.Λ_pos hy
  rw [log_div (pow_ne_zero 2 hv.ne') (mul_ne_zero hs.ne' (pow_ne_zero 2 hr.ne')),
    log_mul hs.ne' (pow_ne_zero 2 hr.ne'),log_pow,log_pow]
  ring

theorem comparison_equation (ε:ℝ)(hε:ε^2=1)(x y:ℝ)(hp:(x,y)∈Exterior):
    S.μ⁻¹^2*Kxx S (x,y)+Kyy S C (x,y)≤
      -(1/4)*((Uvel S x y)^2+(Jvel S T0 ε x y)^2-(refUrate C y)^2-(refj C y)^2)-
      S.Λ*((exp (2*S.a (x,y)))-(refExp C S.Λ y)^2):=by
  have e:=source_inequality S T0 ε hε x y hp
  have f:=refReg_second C S.Λ S.Λ_pos hp.2
  unfold Kxx Kyy
  linarith

end TruthMines.Results.KerrDeSitterUniqueness.UltracoldComparison
