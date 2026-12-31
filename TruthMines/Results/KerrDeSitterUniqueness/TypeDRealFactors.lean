module

public import TruthMines.Results.KerrDeSitterUniqueness.TypeDTransportJets
public import TruthMines.Results.KerrDeSitterUniqueness.TypeDFirstIntegralAlgebra
import Mathlib.Tactic

/-! # Real conformal factors in the type-D first integrals -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Core.Geometry.Lorentzian.Ernst.Prolate
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)

def xp (p:OrbitPlane):ℂ:=Real.exp (P.lam p/2)
def xm (p:OrbitPlane):ℂ:=Real.exp (-P.lam p/2)
def timePref (p:OrbitPlane):ℂ:=((Real.exp (-S.a p)/(2*S.U p):ℝ):ℂ)
def axialPref (p:OrbitPlane):ℂ:=((Real.exp (-S.a p)/(2*S.V p):ℝ):ℂ)

private theorem dz_ratio_real (μ:ℝ){f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℝ g p)(g0:g p≠0):
    dzConformal μ (fun q=>((f q/g q:ℝ):ℂ)) p=
      (dzConformal μ (fun q=>(f q:ℂ)) p*(g p:ℂ)-
        (f p:ℂ)*dzConformal μ (fun q=>(g q:ℂ)) p)/(g p:ℂ)^2:=by
  rw [dzConformal_ofReal,dzConformal_ofReal,dzConformal_ofReal]
  unfold dxConformal dyConformal
  rw [dir_div_fd _ hf hg g0,dir_div_fd _ hf hg g0]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr g0]
  ring

private theorem dbar_ratio_real (μ:ℝ){f g:OrbitPlane→ℝ}{p:OrbitPlane}
    (hf:DifferentiableAt ℝ f p)(hg:DifferentiableAt ℝ g p)(g0:g p≠0):
    dbarConformal μ (fun q=>((f q/g q:ℝ):ℂ)) p=
      (dbarConformal μ (fun q=>(f q:ℂ)) p*(g p:ℂ)-
        (f p:ℂ)*dbarConformal μ (fun q=>(g q:ℂ)) p)/(g p:ℂ)^2:=by
  rw [dbarConformal_ofReal,dbarConformal_ofReal,dbarConformal_ofReal]
  unfold dxConformal dyConformal
  rw [dir_div_fd _ hf hg g0,dir_div_fd _ hf hg g0]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr g0]
  ring

theorem xp_nonzero(p:OrbitPlane):xp S P p≠0:=
  Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'

theorem xp_mul_xm(p:OrbitPlane):xp S P p*xm S P p=1:=by
  unfold xp xm
  rw [←Complex.ofReal_mul,←Real.exp_add]
  rw [show P.lam p/2+(-P.lam p/2)=0 by ring,Real.exp_zero,Complex.ofReal_one]

theorem xm_eq_inv(p:OrbitPlane):xm S P p=(xp S P p)⁻¹:=by
  apply mul_left_cancel₀ (xp_nonzero S P p)
  rw [xp_mul_xm,mul_inv_cancel₀ (xp_nonzero S P p)]

theorem boost_squares(p:OrbitPlane):
    xp S P p^2=(Real.exp (P.lam p):ℂ)∧
      xm S P p^2=(Real.exp (-P.lam p):ℂ):=by
  unfold xp xm
  rw [←Complex.ofReal_pow,←Complex.ofReal_pow]
  simp only [pow_two,←Real.exp_add]
  rw [show P.lam p/2+P.lam p/2=P.lam p by ring,
    show -P.lam p/2+(-P.lam p/2)=-P.lam p by ring]
  exact ⟨rfl,rfl⟩

theorem shear_components (p:OrbitPlane):
    xp S P p^2*A S P p=Sz S p+Complex.I*jz S P p ∧
    (xp S P p)⁻¹^2*starRingEnd ℂ (C S P p)=Sz S p-Complex.I*jz S P p ∧
    (xp S P p)⁻¹^2*C S P p=starRingEnd ℂ (Sz S p)+Complex.I*starRingEnd ℂ (jz S P p)∧
    xp S P p^2*starRingEnd ℂ (A S P p)=starRingEnd ℂ (Sz S p)-Complex.I*starRingEnd ℂ (jz S P p):=by
  rw [←xm_eq_inv,boost_squares S P p |>.1,boost_squares S P p |>.2]
  unfold A C coulombShearA coulombShearC
  have e:(Real.exp (P.lam p):ℂ)*(Real.exp (-P.lam p):ℂ)=1:=by
    rw [←Complex.ofReal_mul,←Real.exp_add,add_neg_cancel,Real.exp_zero,Complex.ofReal_one]
  simp only [map_mul,map_add,Complex.conj_ofReal,Complex.conj_I,Complex.conj_conj]
  constructor
  · rw [←mul_assoc,e,one_mul]
  constructor
  · rw [←mul_assoc,mul_comm (Real.exp (-P.lam p):ℂ) _,e,one_mul]
    ring
  constructor
  · rw [←mul_assoc,mul_comm (Real.exp (-P.lam p):ℂ) _,e,one_mul]
  · rw [←mul_assoc,e,one_mul]
    ring

private theorem chiral_lapse_axial(p:OrbitPlane):
    dzConformal S.μ (fun q=>(S.U q:ℂ)) p/(S.U p:ℂ)=(L S p-Sz S p)/2∧
      dzConformal S.μ (fun q=>(S.V q:ℂ)) p/(S.V p:ℂ)=(L S p+Sz S p)/2:=by
  unfold L Sz wirtingerAreaGrad wirtingerRatioGrad
  constructor <;> ring

private theorem chiral_lapse_axial_bar(p:OrbitPlane):
    dbarConformal S.μ (fun q=>(S.U q:ℂ)) p/(S.U p:ℂ)=
      (starRingEnd ℂ (L S p)-starRingEnd ℂ (Sz S p))/2∧
    dbarConformal S.μ (fun q=>(S.V q:ℂ)) p/(S.V p:ℂ)=
      (starRingEnd ℂ (L S p)+starRingEnd ℂ (Sz S p))/2:=by
  obtain ⟨hz,hv⟩:=chiral_lapse_axial S p
  have a:=congrArg (starRingEnd ℂ) hz
  have b:=congrArg (starRingEnd ℂ) hv
  simp only [map_div₀,map_sub,map_add,map_ofNat,Complex.conj_ofReal,real_conj_dz] at a b
  exact ⟨a,b⟩

private theorem exp_pref_z (f:OrbitPlane→ℝ)(p:OrbitPlane)
    (hf:DifferentiableAt ℝ f p)(f0:f p≠0):
    dzConformal S.μ (fun q=>((Real.exp (-S.a q)/(2*f q):ℝ):ℂ)) p=
      ((Real.exp (-S.a p)/(2*f p):ℝ):ℂ)*
        (-dzConformal S.μ (fun q=>(S.a q:ℂ)) p-
          dzConformal S.μ (fun q=>(f q:ℂ)) p/(f p:ℂ)):=by
  have da:DifferentiableAt ℝ S.a p:=S.a_smooth.differentiable (by simp) p
  have d1:DifferentiableAt ℝ (fun q:OrbitPlane=>Real.exp (-S.a q)) p:=
    Real.differentiable_exp.differentiableAt.comp p da.fun_neg
  have d2:DifferentiableAt ℝ (fun q:OrbitPlane=>2*f q) p:=
    (differentiableAt_const (2:ℝ)).fun_mul hf
  rw [dz_ratio_real S.μ d1 d2 (mul_ne_zero (by norm_num) f0),
    dzConformal_exp_ofReal S.μ da.fun_neg]
  rw [show (fun q=>((-S.a q:ℝ):ℂ))=(fun q=>-(S.a q:ℂ)) by funext q;push_cast; rfl,
    dzConformal_neg]
  rw [show (fun q=>((2*f q:ℝ):ℂ))=(fun q=>(2:ℂ)*(f q:ℂ)) by funext q;push_cast;norm_num,
    dzConformal_const_mul S.μ 2 (ComplexDiffAt.ofReal hf)]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr f0]

private theorem exp_pref_bar (f:OrbitPlane→ℝ)(p:OrbitPlane)
    (hf:DifferentiableAt ℝ f p)(f0:f p≠0):
    dbarConformal S.μ (fun q=>((Real.exp (-S.a q)/(2*f q):ℝ):ℂ)) p=
      ((Real.exp (-S.a p)/(2*f p):ℝ):ℂ)*
        (-dbarConformal S.μ (fun q=>(S.a q:ℂ)) p-
          dbarConformal S.μ (fun q=>(f q:ℂ)) p/(f p:ℂ)):=by
  have h:=congrArg (starRingEnd ℂ) (exp_pref_z S f p hf f0)
  simp only [map_mul,map_sub,map_neg,map_div₀,Complex.conj_ofReal,real_conj_dz] at h
  exact h

theorem factor_differentiable (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    ComplexDiffAt (xp S P) p ∧ ComplexDiffAt (xm S P) p ∧
      ComplexDiffAt (timePref S) p ∧ ComplexDiffAt (axialPref S) p:=by
  have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have dl: DifferentiableAt ℝ P.lam p:=(T.lam3.contDiffAt (O.mem_nhds hp)).differentiableAt (by decide)
  have da:DifferentiableAt ℝ S.a p:=S.a_smooth.differentiable (by simp) p
  have dU:DifferentiableAt ℝ S.U p:=(U_smooth S).differentiable (by simp) p
  have dV:DifferentiableAt ℝ S.V p:=(V_smooth S).differentiable (by simp) p
  have de:DifferentiableAt ℝ (fun q:OrbitPlane=>Real.exp (-S.a q)) p:=
    Real.differentiable_exp.differentiableAt.comp p da.fun_neg
  refine ⟨ComplexDiffAt.ofReal (Real.differentiable_exp.differentiableAt.comp p (diffAt_div_fd dl (differentiableAt_const (2:ℝ)) (by norm_num))),
    ComplexDiffAt.ofReal (Real.differentiable_exp.differentiableAt.comp p (diffAt_div_fd dl.fun_neg (differentiableAt_const (2:ℝ)) (by norm_num))),?_,?_⟩
  · exact ComplexDiffAt.ofReal (diffAt_div_fd de ((differentiableAt_const (2:ℝ)).fun_mul dU) (mul_ne_zero (by norm_num) (U_pos S hp).ne'))
  · exact ComplexDiffAt.ofReal (diffAt_div_fd de ((differentiableAt_const (2:ℝ)).fun_mul dV) (mul_ne_zero (by norm_num) (V_pos S hp).ne'))

theorem boost_z (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    dzConformal S.μ (xp S P) p=(β S P p-Complex.I*jz S P p)/2*xp S P p ∧
      dzConformal S.μ (xm S P) p= -(β S P p-Complex.I*jz S P p)/2*xm S P p:=by
  have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have dl:DifferentiableAt ℝ P.lam p:=(T.lam3.contDiffAt (O.mem_nhds hp)).differentiableAt (by decide)
  have d1:DifferentiableAt ℝ (fun q:OrbitPlane=>P.lam q/2) p:=diffAt_div_fd dl (differentiableAt_const (2:ℝ)) (by norm_num)
  have d2:DifferentiableAt ℝ (fun q:OrbitPlane=>-P.lam q/2) p:=diffAt_div_fd dl.fun_neg (differentiableAt_const (2:ℝ)) (by norm_num)
  unfold xp xm β coulombBoostDrift
  rw [dzConformal_exp_ofReal S.μ d1,dzConformal_exp_ofReal S.μ d2]
  have h1:(fun q=>((P.lam q/2:ℝ):ℂ))=fun q=>(1/2:ℂ)*(P.lam q:ℂ):=by
    funext q;push_cast;ring
  have h2:(fun q=>((-P.lam q/2:ℝ):ℂ))=fun q=>-(1/2:ℂ)*(P.lam q:ℂ):=by
    funext q;push_cast;ring
  rw [h1,h2,dzConformal_const_mul S.μ _ (ComplexDiffAt.ofReal dl),
    dzConformal_const_mul S.μ _ (ComplexDiffAt.ofReal dl)]
  constructor <;> ring

theorem boost_bar (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    dbarConformal S.μ (xp S P) p=
        (starRingEnd ℂ (β S P p)+Complex.I*starRingEnd ℂ (jz S P p))/2*xp S P p ∧
      dbarConformal S.μ (xm S P) p=
        -(starRingEnd ℂ (β S P p)+Complex.I*starRingEnd ℂ (jz S P p))/2*xm S P p:=by
  obtain ⟨a,b⟩:=boost_z S P T p hp
  have e:=congrArg (starRingEnd ℂ) a
  have f:=congrArg (starRingEnd ℂ) b
  unfold xp at e
  unfold xm at f
  unfold xp xm
  simp only [map_mul,map_div₀,map_sub,map_neg,map_ofNat,Complex.conj_I,Complex.conj_ofReal,
    real_conj_dz,neg_mul,sub_neg_eq_add] at e f
  exact ⟨e,f⟩

theorem pref_z (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    dzConformal S.μ (timePref S) p=
      timePref S p*(-G S P p/2-β S P p/2-L S p/2+Sz S p/2) ∧
    dzConformal S.μ (axialPref S) p=
      axialPref S p*(-G S P p/2-β S P p/2-L S p/2-Sz S p/2):=by
  have az:=T.Az p hp
  have U:DifferentiableAt ℝ S.U p:=(U_smooth S).differentiable (by simp) p
  have V:DifferentiableAt ℝ S.V p:=(V_smooth S).differentiable (by simp) p
  obtain ⟨u,v⟩:=chiral_lapse_axial S p
  unfold timePref axialPref
  rw [exp_pref_z S S.U p U (U_pos S hp).ne',exp_pref_z S S.V p V (V_pos S hp).ne',u,v]
  constructor
  · linear_combination -(Real.exp (-S.a p)/(2*S.U p):ℝ)/2*az
  · linear_combination -(Real.exp (-S.a p)/(2*S.V p):ℝ)/2*az

theorem pref_bar (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    dbarConformal S.μ (timePref S) p=
      timePref S p*(-F S P p/2+starRingEnd ℂ (β S P p)/2-
        starRingEnd ℂ (L S p)/2+starRingEnd ℂ (Sz S p)/2) ∧
    dbarConformal S.μ (axialPref S) p=
      axialPref S p*(-F S P p/2+starRingEnd ℂ (β S P p)/2-
        starRingEnd ℂ (L S p)/2-starRingEnd ℂ (Sz S p)/2):=by
  have ab:=T.Ab p hp
  have U:DifferentiableAt ℝ S.U p:=(U_smooth S).differentiable (by simp) p
  have V:DifferentiableAt ℝ S.V p:=(V_smooth S).differentiable (by simp) p
  obtain ⟨u,v⟩:=chiral_lapse_axial_bar S p
  unfold timePref axialPref
  rw [exp_pref_bar S S.U p U (U_pos S hp).ne',exp_pref_bar S S.V p V (V_pos S hp).ne',u,v]
  constructor
  · linear_combination -(Real.exp (-S.a p)/(2*S.U p):ℝ)/2*ab
  · linear_combination -(Real.exp (-S.a p)/(2*S.V p):ℝ)/2*ab

theorem pref_relation(p:OrbitPlane)(hp:p∈Exterior):
    axialPref S p=timePref S p*((S.U p:ℂ)/(S.V p:ℂ)):=by
  unfold axialPref timePref
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (U_pos S hp).ne',Complex.ofReal_ne_zero.mpr (V_pos S hp).ne']

theorem drag_z(p:OrbitPlane)(hp:p∈Exterior):
    dzConformal S.μ (fun q=>(S.drag q:ℂ)) p= -Complex.I*((S.U p:ℂ)/(S.V p:ℂ))*jz S P p:=by
  have dx:=P.twist_dx p hp
  have dy:=P.twist_dy p hp
  have dx':dxConformal P.Y p=S.μ*((S.V p)^3/S.U p)*dyConformal S.drag p:=by
    have k:=congrArg (fun q:ℝ=>S.μ*q) dx
    rw [←mul_assoc,mul_inv_cancel₀ S.μ_pos.ne',one_mul] at k
    simpa only [mul_assoc] using k
  unfold jz wirtingerTwist
  rw [dzConformal_ofReal,dzConformal_ofReal,dx',dy]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr S.μ_pos.ne',
    Complex.ofReal_ne_zero.mpr (U_pos S hp).ne',Complex.ofReal_ne_zero.mpr (V_pos S hp).ne']
  ring_nf
  simp [Complex.I_sq]

theorem drag_bar(p:OrbitPlane)(hp:p∈Exterior):
    dbarConformal S.μ (fun q=>(S.drag q:ℂ)) p=
      Complex.I*((S.U p:ℂ)/(S.V p:ℂ))*starRingEnd ℂ (jz S P p):=by
  have h:=congrArg (starRingEnd ℂ) (drag_z S P p hp)
  simp only [map_mul,map_neg,map_div₀,Complex.conj_I,neg_neg,Complex.conj_ofReal,real_conj_dz] at h
  exact h

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
