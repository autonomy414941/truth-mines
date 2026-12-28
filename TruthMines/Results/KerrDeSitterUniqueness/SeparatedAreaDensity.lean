module

public import TruthMines.Results.KerrDeSitterUniqueness.SeparatedPrincipalDerivatives
import Mathlib.Tactic

/-! # Separated area-density transport

The actual Type-D Bianchi transport gives the separated second
derivative equations, so the true cyclic-orbit density UV is a
constant times the product of the two separated derivatives. -/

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

theorem derivatives_first {f:ℝ→ℝ}{p:OrbitPlane}(hf:DifferentiableAt ℝ f p.1):
    dxConformal (fun q=>f q.1) p=deriv f p.1∧dyConformal (fun q=>f q.1) p=0:=by
  have h:=hf.hasDerivAt.comp_hasFDerivAt p (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt (fun q:OrbitPlane=>f q.1) _ p at h
  constructor
  · unfold dxConformal directional
    rw [h.fderiv]
    simp [directions,radial]
  · unfold dyConformal directional
    rw [h.fderiv]
    simp [directions,polar]

theorem derivatives_second {f:ℝ→ℝ}{p:OrbitPlane}(hf:DifferentiableAt ℝ f p.2):
    dxConformal (fun q=>f q.2) p=0∧dyConformal (fun q=>f q.2) p=deriv f p.2:=by
  have h:=hf.hasDerivAt.comp_hasFDerivAt p (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
  change HasFDerivAt (fun q:OrbitPlane=>f q.2) _ p at h
  constructor
  · unfold dxConformal directional
    rw [h.fderiv]
    simp [directions,radial]
  · unfold dyConformal directional
    rw [h.fderiv]
    simp [directions,polar]

variable (S:Space)(P:ReducedConformalRouthianPackage S)
namespace PrincipalPotential
variable (Q:PrincipalPotential S P)

theorem phi_ne (p:OrbitPlane)(hp:p∈Exterior):Q.phi p≠0:=by
  intro h
  have e:=Q.cube p hp
  rw [h,zero_pow (by decide : 3≠0),zero_mul] at e
  norm_num at e

theorem chiral_factors (ht:Q.cT.im=0)(hp:Q.cP.im=0)(p:OrbitPlane)(h:p∈Exterior):
    F S P p=((Q.Rx S P p.1:ℂ)-(Q.Py S P p.2:ℂ))/Q.phi p∧
    G S P p=((Q.Rx S P p.1:ℂ)+(Q.Py S P p.2:ℂ))/Q.phi p:=by
  obtain ⟨z,b⟩:=Q.chiral_coordinates S P ht hp h
  have ez:=Q.dz p h
  have eb:=Q.dbar p h
  constructor
  · apply (eq_div_iff (Q.phi_ne S P p h)).2
    linear_combination 2*(b-eb)
  · apply (eq_div_iff (Q.phi_ne S P p h)).2
    linear_combination 2*(z-ez)

def Rxx (x:ℝ):ℝ:=S.μ⁻¹*deriv (Q.Rx S P) x
def Pyy (y:ℝ):ℝ:=deriv (Q.Py S P) y

theorem second_coordinate_transport (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(p:OrbitPlane)(h:p∈Exterior):
    (Q.Rxx S P p.1:ℂ)+Complex.I*(Q.Pyy S P p.2:ℂ)=
      ((Q.Rx S P p.1:ℂ)-(Q.Py S P p.2:ℂ))*L S p+
      ((Q.Rx S P p.1:ℂ)+(Q.Py S P p.2:ℂ))*starRingEnd ℂ (L S p):=by
  let n:=fun p:OrbitPlane=>(Q.Rx S P p.1:ℂ)-(Q.Py S P p.2:ℂ)
  let m:=fun p:OrbitPlane=>(Q.Rx S P p.1:ℂ)+(Q.Py S P p.2:ℂ)
  let s:=fun p:OrbitPlane=>(Q.Rxx S P p.1:ℂ)+Complex.I*(Q.Pyy S P p.2:ℂ)
  have T:=transport S P hD
  have φ0:Q.phi p≠0:=Q.phi_ne S P p h
  have loc: F S P=ᶠ[𝓝 p] fun q=>n q*(Q.phi q)⁻¹:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with q hq
    rw [(Q.chiral_factors S P ht hp q hq).1,div_eq_mul_inv]
  have ne:∀ᶠq in 𝓝 p,Q.phi q≠0:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with q hq using Q.phi_ne S P q hq
  have dr: DifferentiableAt ℝ (fun q:OrbitPlane=>Q.Rx S P q.1) p:=
    ((Q.Rx_smooth S P).comp contDiff_fst).differentiable (by simp) p
  have dp: DifferentiableAt ℝ (fun q:OrbitPlane=>Q.Py S P q.2) p:=
    ((Q.Py_smooth S P).comp contDiff_snd).differentiable (by simp) p
  have nd:ComplexDiffAt n p:=(ComplexDiffAt.ofReal dr).sub (ComplexDiffAt.ofReal dp)
  have nz:dzConformal S.μ n p=s p/2:=by
    unfold n s Rxx Pyy
    rw [dzConformal_sub S.μ (ComplexDiffAt.ofReal dr) (ComplexDiffAt.ofReal dp),
      dzConformal_ofReal,dzConformal_ofReal]
    obtain ⟨rx,ry⟩:=derivatives_first ((Q.Rx_smooth S P).differentiable (by simp) p.1)
    obtain ⟨px,py⟩:=derivatives_second ((Q.Py_smooth S P).differentiable (by simp) p.2)
    rw [rx,ry,px,py]
    push_cast
    ring
  have zF:=dzConformal_congr (μ:=S.μ) loc
  rw [dzConformal_mul S.μ nd ((Q.diff p h).inv_complex φ0),dz_inv_complex (Q.diff p h) ne,
    nz,(Q.chiral_coordinates S P ht hp h).1] at zF
  change dzConformal S.μ (F S P) p=
    s p/2*(Q.phi p)⁻¹+n p*(-(m p/2)/(Q.phi p)^2) at zF
  have e₁:s p=2*Q.phi p*dzConformal S.μ (F S P) p+n p*m p/Q.phi p:=by
    rw [zF]
    field_simp [φ0]
    ring
  have hA:A S P p=F S P p-starRingEnd ℂ (L S p):=by unfold F;ring
  have hC:C S P p=G S P p-L S p:=by unfold G;ring
  obtain ⟨hf,hg⟩:=Q.chiral_factors S P ht hp p h
  change F S P p=n p/Q.phi p at hf
  change G S P p=m p/Q.phi p at hg
  have e₂:2*Q.phi p*H S P p+n p*m p/Q.phi p=
    n p*L S p+m p*starRingEnd ℂ (L S p):=by
    unfold H
    rw [hA,hC,hf,hg]
    field_simp [φ0]
    ring
  change s p=_
  rw [e₁,T.Fz p h]
  exact e₂

theorem separated_density_derivatives (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(p:OrbitPlane)(h:p∈Exterior):
    Q.Rxx S P p.1=Q.Rx S P p.1*S.μ⁻¹*(dxConformal S.U p/S.U p+dxConformal S.V p/S.V p)∧
    Q.Pyy S P p.2=Q.Py S P p.2*(dyConformal S.U p/S.U p+dyConformal S.V p/S.V p):=by
  have e:=Q.second_coordinate_transport S P hD ht hp p h
  unfold L wirtingerAreaGrad at e
  rw [dzConformal_ofReal,dzConformal_ofReal] at e
  have er:=congrArg Complex.re e
  have ei:=congrArg Complex.im e
  simp only [←Complex.ofReal_inv,Complex.div_ofReal_re,Complex.div_ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.one_re,Complex.one_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im] at er ei
  exact ⟨by linear_combination er,by linear_combination ei⟩

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
