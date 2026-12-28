module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentPrincipalReduction
import Mathlib.Tactic

/-! # Separation of the true lapse in the rotating confluent case -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD
variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem confluent_lapse_log_slope (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈Exterior):
    dyConformal S.U p/S.U p=dyConformal S.a p:=by
  let f:=fun q:OrbitPlane=>Q.Py S P q.2
  let g:=fun q:OrbitPlane=> -Q.cP.re*(Real.exp (S.a q)*S.V q)
  have eq:f=ᶠ[𝓝 p] g:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with q hq
    have e:=(Q.confluent_boost_and_polar S P hD ht hp hJ hT q hq).2
    unfold f g
    linear_combination e
  have d:orbD 1 f p=orbD 1 g p:=
    congrArg (fun L:OrbitPlane→L[ℝ]ℝ=>L (planarBasis 1)) eq.fderiv_eq
  have fp:orbD 1 f p=Q.Pyy S P p.2:=
    (derivatives_second ((Q.Py_smooth S P).differentiable (by simp) p.2)).2
  have gs:ContDiff ℝ ∞ (fun q=>Real.exp (S.a q)*S.V q):=
    (Real.contDiff_exp.comp S.a_smooth).mul (V_smooth S)
  have gd:orbD 1 g p= -Q.cP.re*(Real.exp (S.a p)*orbD 1 S.a p*S.V p+Real.exp (S.a p)*orbD 1 S.V p):=by
    unfold g
    have es:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.exp (S.a q)):=Real.contDiff_exp.comp S.a_smooth
    rw [orbD_mul contDiff_const gs,orbD_mul es (V_smooth S),orbD_exp S.a_smooth]
    have z:orbD 1 (fun _:OrbitPlane=> -Q.cP.re) p=0:=by simp [orbD]
    rw [z,zero_mul,zero_add]
  rw [fp,gd] at d
  have e:=(Q.confluent_boost_and_polar S P hD ht hp hJ hT p h).2
  have v0:S.V p≠0:=(V_pos S h).ne'
  have dp:Q.Pyy S P p.2=Q.Py S P p.2*(dyConformal S.a p+dyConformal S.V p/S.V p):=by
    rw [e]
    change _= -Q.cP.re*Real.exp (S.a p)*S.V p*(orbD 1 S.a p+orbD 1 S.V p/S.V p)
    rw [d]
    field_simp [v0]
  have m:=(Q.separated_density_derivatives S P hD ht hp p h).2
  apply mul_left_cancel₀ (Q.Py_ne S P hD hJ ht hp h.2)
  linear_combination dp-m

def confluentLapse (x:ℝ):ℝ:=Real.exp (-S.a (x,Real.pi/2))*S.U (x,Real.pi/2)

theorem confluentLapse_smooth:ContDiff ℝ ∞ (confluentLapse S):=
  (Real.contDiff_exp.comp ((S.a_smooth.comp (contDiff_id.prodMk contDiff_const)).neg)).mul
    ((U_smooth S).comp (contDiff_id.prodMk contDiff_const))

theorem confluentLapse_pos {x:ℝ}(hx:x∈Ioo 0 Real.pi):0<confluentLapse S x:=
  mul_pos (Real.exp_pos _) (U_pos S ⟨hx,⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩⟩)

theorem confluentLapse_ends:confluentLapse S 0=0 ∧ confluentLapse S Real.pi=0:=by
  unfold confluentLapse TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U
  simp

theorem confluent_lapse_separated (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈Exterior):S.U p=Real.exp (S.a p)*confluentLapse S p.1:=by
  let f:=fun q:OrbitPlane=>Real.exp (-S.a q)*S.U q
  have fs:ContDiff ℝ ∞ f:=(Real.contDiff_exp.comp S.a_smooth.neg).mul (U_smooth S)
  have dz(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt (fun y=>f (p.1,y)) 0 y:=by
    have e:=Q.confluent_lapse_log_slope S P hD ht hp hJ hT (p.1,y) ⟨h.1,hy⟩
    have df:=sliceY_hasDeriv fs p.1 y
    have z:orbD 1 f (p.1,y)=0:=by
      unfold f
      have es:ContDiff ℝ ∞ (fun q:OrbitPlane=>Real.exp (-S.a q)):=Real.contDiff_exp.comp S.a_smooth.neg
      rw [orbD_mul es (U_smooth S),orbD_exp (F:=fun q=> -S.a q) S.a_smooth.neg,orbD_neg S.a_smooth]
      change dyConformal S.U (p.1,y)/S.U (p.1,y)=orbD 1 S.a (p.1,y) at e
      change orbD 1 S.U (p.1,y)/S.U (p.1,y)=orbD 1 S.a (p.1,y) at e
      have pp:(p.1,y)∈Exterior:=⟨h.1,hy⟩
      have ee:orbD 1 S.U (p.1,y)=orbD 1 S.a (p.1,y)*S.U (p.1,y):=
        (div_eq_iff (U_pos S pp).ne').mp e
      rw [ee]
      ring
    rwa [z] at df
  obtain ⟨k,hk⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun y hy=>(dz y hy).differentiableAt.differentiableWithinAt)
    (fun y hy=>(dz y hy).deriv)
  have hm:Real.pi/2∈Ioo 0 Real.pi:=⟨half_pos Real.pi_pos,half_lt_self Real.pi_pos⟩
  have e:f p=confluentLapse S p.1:=(hk p.2 h.2).trans (hk (Real.pi/2) hm).symm
  change Real.exp (-S.a p)*S.U p=confluentLapse S p.1 at e
  rw [←e,←mul_assoc,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
