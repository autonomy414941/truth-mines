/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.StaticTypeDSeparated
public import TruthMines.Results.KerrDeSitterUniqueness.SeparatedQuarticTransport
import Mathlib.Tactic

/-! The actual reduced area and Gauss equations imply the separated
curvature sum for the reciprocal conformal factor. -/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
open TypeD

variable (S:Space)
def ρ (p:OrbitPlane):ℝ:=S.U p*S.V p
def R2 (p:OrbitPlane):ℝ:=(R S p)^2
def ρflat (p:OrbitPlane):ℝ:=R2 S p*ρ S p

theorem ρ_smooth:ContDiff ℝ ∞ (ρ S):=(U_smooth S).mul (V_smooth S)
theorem R2_smooth:ContDiff ℝ ∞ (R2 S):=(R_smooth S).pow 2

private theorem second_mul {F H:OrbitPlane→ℝ}(hF:ContDiff ℝ ∞ F)(hH:ContDiff ℝ ∞ H)
    (p:OrbitPlane)(i:OrbitSlot):
    orbD i (orbD i (fun z=>F z*H z)) p=
      orbD i (orbD i F) p*H p+2*orbD i F p*orbD i H p+F p*orbD i (orbD i H) p:=by
  have E:orbD i (fun z=>F z*H z)=fun z=>orbD i F z*H z+F z*orbD i H z:=
    funext (fun z=>orbD_mul hF hH z i)
  rw [E,orbD_add ((orbD_smooth hF i).mul hH) (hF.mul (orbD_smooth hH i)),
    orbD_mul (orbD_smooth hF i) hH,orbD_mul hF (orbD_smooth hH i)]
  ring

theorem lap_product {F H:OrbitPlane→ℝ}(hF:ContDiff ℝ ∞ F)(hH:ContDiff ℝ ∞ H)
    (μ:ℝ)(p:OrbitPlane):
    conformalLaplacian μ (fun z=>F z*H z) p=
      conformalLaplacian μ F p*H p+2*conformalDot μ F H p+F p*conformalLaplacian μ H p:=by
  change μ⁻¹^2*orbD 0 (orbD 0 (fun z=>F z*H z)) p+
    orbD 1 (orbD 1 (fun z=>F z*H z)) p=_
  rw [second_mul hF hH p 0,second_mul hF hH p 1]
  unfold conformalLaplacian conformalDot
  change _=(μ⁻¹^2*orbD 0 (orbD 0 F) p+orbD 1 (orbD 1 F) p)*H p+
    2*(μ⁻¹^2*(orbD 0 F p*orbD 0 H p)+orbD 1 F p*orbD 1 H p)+
    F p*(μ⁻¹^2*orbD 0 (orbD 0 H) p+orbD 1 (orbD 1 H) p)
  ring

theorem R2_rate (p:OrbitPlane)(i:OrbitSlot):orbD i (R2 S) p= -2*R2 S p*orbD i S.a p:=by
  unfold R2
  rw [orbD_pow (R_smooth S),R_rate]
  ring

theorem R2_second (p:OrbitPlane)(i:OrbitSlot):
    orbD i (orbD i (R2 S)) p=4*R2 S p*(orbD i S.a p)^2-2*R2 S p*orbD i (orbD i S.a) p:=by
  have e:orbD i (R2 S)=fun z=> (-2:ℝ)*(R2 S z*orbD i S.a z):=by
    funext z;rw [R2_rate];ring
  rw [e,orbD_mul contDiff_const ((R2_smooth S).mul (orbD_smooth S.a_smooth i)),
    orbD_mul (R2_smooth S) (orbD_smooth S.a_smooth i),R2_rate]
  have z:orbD i (fun _:OrbitPlane=>(-2:ℝ)) p=0:=by simp [orbD]
  rw [z,zero_mul,zero_add]
  ring

theorem R2_lap (p:OrbitPlane):
    conformalLaplacian S.μ (R2 S) p=R2 S p*(4*conformalDot S.μ S.a S.a p-2*conformalLaplacian S.μ S.a p):=by
  change S.μ⁻¹^2*orbD 0 (orbD 0 (R2 S)) p+orbD 1 (orbD 1 (R2 S)) p=_
  rw [R2_second,R2_second]
  unfold conformalDot conformalLaplacian
  change _=R2 S p*(4*(S.μ⁻¹^2*(orbD 0 S.a p*orbD 0 S.a p)+orbD 1 S.a p*orbD 1 S.a p)-
    2*(S.μ⁻¹^2*orbD 0 (orbD 0 S.a) p+orbD 1 (orbD 1 S.a) p))
  ring

theorem R2_dot (p:OrbitPlane):
    conformalDot S.μ (R2 S) (ρ S) p= -2*R2 S p*conformalDot S.μ S.a (ρ S) p:=by
  unfold conformalDot
  change S.μ⁻¹^2*(orbD 0 (R2 S) p*orbD 0 (ρ S) p)+orbD 1 (R2 S) p*orbD 1 (ρ S) p= -2*R2 S p*(S.μ⁻¹^2*(orbD 0 S.a p*orbD 0 (ρ S) p)+orbD 1 S.a p*orbD 1 (ρ S) p)
  rw [R2_rate,R2_rate]
  ring

theorem R2_exp (p:OrbitPlane):R2 S p*Real.exp (2*S.a p)=1:=by
  unfold R2 R
  rw [pow_two,←Real.exp_add,←Real.exp_add,show -S.a p+-S.a p+2*S.a p=0 by ring,Real.exp_zero]

theorem R_to_a_gradient {c d:ℝ}
    (h:∀p∈Exterior,S.μ⁻¹*orbD 0 (R S) p= -c*R S p*S.U p ∧
      orbD 1 (R S) p= -d*R S p*S.V p)(p:OrbitPlane)(hp:p∈Exterior):
    S.μ⁻¹*orbD 0 S.a p=c*S.U p ∧ orbD 1 S.a p=d*S.V p:=by
  obtain ⟨x,y⟩:=h p hp
  rw [R_rate] at x y
  constructor
  · apply mul_left_cancel₀ (R_pos S p).ne'
    linear_combination -x
  · apply mul_left_cancel₀ (R_pos S p).ne'
    linear_combination -y

theorem a_second {c d:ℝ}
    (h:∀p∈Exterior,S.μ⁻¹*orbD 0 S.a p=c*S.U p ∧ orbD 1 S.a p=d*S.V p)
    (p:OrbitPlane)(hp:p∈Exterior):
    S.μ⁻¹^2*orbD 0 (orbD 0 S.a) p=c*(S.μ⁻¹*orbD 0 S.U p) ∧
      orbD 1 (orbD 1 S.a) p=d*orbD 1 S.V p:=by
  have hx:(fun q=>S.μ⁻¹*orbD 0 S.a q)=ᶠ[𝓝 p] fun q=>c*S.U q:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using (h q hq).1
  have hy:orbD 1 S.a=ᶠ[𝓝 p] fun q=>d*S.V q:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using (h q hq).2
  have dx:=congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis 0)) hx.fderiv_eq
  have dy:=congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis 1)) hy.fderiv_eq
  change orbD 0 (fun q=>S.μ⁻¹*orbD 0 S.a q) p=orbD 0 (fun q=>c*S.U q) p at dx
  change orbD 1 (orbD 1 S.a) p=orbD 1 (fun q=>d*S.V q) p at dy
  rw [orbD_mul contDiff_const (orbD_smooth S.a_smooth 0),orbD_mul contDiff_const (U_smooth S)] at dx
  rw [orbD_mul contDiff_const (V_smooth S)] at dy
  have z(k:ℝ)(i:OrbitSlot):orbD i (fun _:OrbitPlane=>k) p=0:=by simp [orbD]
  rw [z,z,zero_mul,zero_mul,zero_add,zero_add] at dx
  rw [z,zero_mul,zero_add] at dy
  exact ⟨by linear_combination S.μ⁻¹*dx,dy⟩

variable (P:ReducedConformalRouthianPackage S)(hJ:P.J=0)(hlam:P.lam=(fun _=>0))

include hJ hlam in
theorem dot_area (T:Transport S P){c d:ℝ}
    (h:∀p∈Exterior,S.μ⁻¹*orbD 0 S.a p=c*S.U p ∧ orbD 1 S.a p=d*S.V p)
    (p:OrbitPlane)(hp:p∈Exterior):
    conformalDot S.μ S.a (ρ S) p=ρ S p*(conformalLaplacian S.μ S.a p+conformalDot S.μ S.a S.a p):=by
  obtain ⟨u,v⟩:=gradient_ratios S P hJ hlam T p hp
  obtain ⟨hx,hy⟩:=h p hp
  obtain ⟨hxx,hyy⟩:=a_second S h p hp
  have vu:orbD 0 S.V p=orbD 0 S.a p*S.V p:=(div_eq_iff (V_pos S hp).ne').mp u
  have uv:orbD 1 S.U p=orbD 1 S.a p*S.U p:=(div_eq_iff (U_pos S hp).ne').mp v
  unfold conformalDot ρ conformalLaplacian
  change S.μ⁻¹^2*(orbD 0 S.a p*orbD 0 (fun q=>S.U q*S.V q) p)+
    orbD 1 S.a p*orbD 1 (fun q=>S.U q*S.V q) p=_
  rw [orbD_mul (U_smooth S) (V_smooth S),orbD_mul (U_smooth S) (V_smooth S),vu,uv]
  change _=S.U p*S.V p*(S.μ⁻¹^2*orbD 0 (orbD 0 S.a) p+orbD 1 (orbD 1 S.a) p+
    (S.μ⁻¹^2*(orbD 0 S.a p*orbD 0 S.a p)+orbD 1 S.a p*orbD 1 S.a p))
  rw [hxx,hyy]
  linear_combination (S.μ⁻¹*orbD 0 S.U p*S.V p)*hx+
    (S.U p*orbD 1 S.V p)*hy

theorem area_lap (p:OrbitPlane)(hp:p∈Exterior):
    conformalLaplacian S.μ (ρ S) p= -2*S.Λ*Real.exp (2*S.a p)*ρ S p:=by
  obtain ⟨T⟩:=globalTwist_exists S
  have eq:=conformal_areaEigen_of_eqV_eqU S.μ S.Λ (Y:=T.Y) (a:=S.a)
    (((U_smooth S).of_le (by simp)).contDiffAt : ContDiffAt ℝ 2 S.U p)
    (((V_smooth S).of_le (by simp)).contDiffAt : ContDiffAt ℝ 2 S.V p)
    (U_pos S hp).ne' (V_pos S hp).ne'
  rw [scalar_V S T hp,scalar_U S T hp,mul_zero,mul_zero,zero_add] at eq
  unfold ρ
  linear_combination -eq

theorem gauss_weyl (p:OrbitPlane)(hp:p∈Exterior):
    R2 S p*conformalLaplacian S.μ S.a p=(E S P p).re-S.Λ/3:=by
  obtain ⟨_,_,Ω,u,v,l,jx,jy,O,sub,u3,v3,a3,l3,jx1,jy1,Y3,
    up,vp,Uf,Vf,lf,dxY,dyY,xa,ya,xv,yu,hV,hU,hY,hA,_⟩:=P.smooth_conformal
  have e:=(wirtingerSelfDualWeyl_re_im_eq S.μ_pos.ne' (Λ:=S.Λ) (a:=S.a) (Y:=P.Y)
    (U_pos S hp).ne' (V_pos S hp).ne').1
  rw [hA p hp,sub_zero] at e
  change Real.exp (2*S.a p)*(E S P p).re=S.Λ/3*Real.exp (2*S.a p)+conformalLaplacian S.μ S.a p at e
  linear_combination -R2 S p*e+((E S P p).re-S.Λ/3)*R2_exp S p

include hJ hlam in
theorem flat_area_lap (T:Transport S P){c d k:ℝ}
    (h:∀p∈Exterior,S.μ⁻¹*orbD 0 S.a p=c*S.U p ∧ orbD 1 S.a p=d*S.V p)
    (e:∀p∈Exterior,(E S P p).re=k*(R S p)^3)
    (p:OrbitPlane)(hp:p∈Exterior):
    conformalLaplacian S.μ (ρflat S) p= -6*k*R S p*ρflat S p:=by
  unfold ρflat
  rw [lap_product (R2_smooth S) (ρ_smooth S),R2_lap,R2_dot,dot_area S P hJ hlam T h p hp,area_lap S p hp]
  have w:=gauss_weyl S P p hp
  rw [e p hp] at w
  unfold R2 at w ⊢
  have a:=R2_exp S p
  unfold R2 at a
  linear_combination -6*ρ S p*w-2*S.Λ*ρ S p*a

include hJ hlam in
theorem flat_separated (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    ρflat S p=f S p.1*g S p.2:=by
  rw [←(norm_separation S P hJ hlam T p hp).1,←(norm_separation S P hJ hlam T p hp).2]
  unfold ρflat R2 ρ
  ring

include hJ hlam in
theorem lap_flat_separated (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    conformalLaplacian S.μ (ρflat S) p=
      S.μ⁻¹^2*deriv (deriv (f S)) p.1*g S p.2+
        f S p.1*deriv (deriv (g S)) p.2:=by
  let A:=fun q:OrbitPlane=>f S q.1*g S q.2
  have eq(q:OrbitPlane)(hq:q∈Exterior):ρflat S=ᶠ[𝓝 q] A:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hq] with z hz using flat_separated S P hJ hlam T z hz
  have x:dxConformal (ρflat S)=ᶠ[𝓝 p] dxConformal A:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using directional_congr (Prolate.directions 0) (eq q hq)
  have y:dyConformal (ρflat S)=ᶠ[𝓝 p] dyConformal A:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp] with q hq using directional_congr (Prolate.directions 1) (eq q hq)
  calc
    _=conformalLaplacian S.μ A p:=by
      unfold conformalLaplacian dxConformal dyConformal
      rw [directional_congr (Prolate.directions 0) x,directional_congr (Prolate.directions 1) y]
    _=_:=product_lap S.μ (f_smooth S) (g_smooth S) p

def K1 (x:ℝ):ℝ := -(S.μ⁻¹^2*deriv (deriv (f S)) x/f S x)
def K2 (y:ℝ):ℝ := -(deriv (deriv (g S)) y/g S y)

include hJ hlam in
theorem curvature_sum (T:Transport S P){c d k:ℝ}
    (h:∀p∈Exterior,S.μ⁻¹*orbD 0 (R S) p= -c*R S p*S.U p ∧
      orbD 1 (R S) p= -d*R S p*S.V p)
    (e:∀p∈Exterior,(E S P p).re=k*(R S p)^3)
    (p:OrbitPlane)(hp:p∈Exterior): K1 S p.1+K2 S p.2=6*k*R S p:=by
  have E:=flat_area_lap S P hJ hlam T (R_to_a_gradient S h) e p hp
  rw [lap_flat_separated S P hJ hlam T p hp,flat_separated S P hJ hlam T p hp] at E
  unfold K1 K2
  field_simp [(f_pos S hp.1).ne',(g_pos S hp.2).ne']
  linear_combination -E

end TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
