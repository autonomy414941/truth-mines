module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterModelInvariants
import Mathlib.Tactic

/-! # The genuine rotating confluent branch of the principal reduction -/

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

theorem confluent_radius_constant (hT:Q.cT.re=0):
    ∀x:ℝ,Q.radialCoordinate S P x=Q.radialCoordinate S P 0:=by
  intro x
  unfold radialCoordinate
  simp [hT]

theorem confluent_radial_rate (hT:Q.cT.re=0)(x:ℝ):Q.Rx S P x=0:=by rw [Q.Rx_formula S P,hT,zero_mul,zero_mul]

theorem confluent_cyclic_ne (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0):Q.cP.re≠0:=by
  intro z
  have e:=Q.polarSlopeCoefficient_ne S P hD ht hp hJ
  unfold polarSlopeCoefficient at e
  simp [z,hT] at e

theorem confluent_boost_and_polar (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    (p:OrbitPlane)(h:p∈Exterior):
    P.lam p=0 ∧ Q.Py S P p.2= -Q.cP.re*Real.exp (S.a p)*S.V p:=by
  obtain ⟨rx,py⟩:=Q.actual_frame_gradients S P ht hp p h
  simp only [Q.confluent_radial_rate S P hT,hT,mul_zero,zero_mul,add_zero,zero_sub] at rx
  have e:Real.exp (S.a p)*S.V p*Q.cP.re*halfSinh S P p=0:=by
    linear_combination rx
  have ne:Real.exp (S.a p)*S.V p*Q.cP.re≠0:=
    mul_ne_zero (mul_pos (Real.exp_pos _) (V_pos S h)).ne' (Q.confluent_cyclic_ne S P hD ht hp hJ hT)
  have sh:halfSinh S P p=0:=(mul_eq_zero.mp e).resolve_left ne
  unfold halfSinh ep em at sh
  have l:P.lam p=0:=by
    have ee:Real.exp (P.lam p/2)=Real.exp (-P.lam p/2):=sub_eq_zero.mp (by linarith)
    have t:=Real.exp_injective ee
    linarith
  have ch:halfCosh S P p=1:=by unfold halfCosh ep em;simp [l]
  have py0:Q.Py S P p.2= -Q.cP.re*Real.exp (S.a p)*S.V p:=by
    simp only [hT,mul_zero,zero_mul,add_zero,ch,mul_one,zero_sub] at py
    linear_combination py
  exact ⟨l,py0⟩

theorem confluent_conformal (hT:Q.cT.re=0)
    {C:ℝ}(he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=C*Q.sigma S P p)
    (p:OrbitPlane)(h:p∈closedOrbitRect2):S.a p=S.a (0,p.2):=by
  have e:=he p h
  have f:=he (0,p.2) ⟨⟨le_rfl,Real.pi_pos.le⟩,h.2⟩
  unfold sigma at e f
  rw [Q.confluent_radius_constant S P hT p.1] at e
  have eq:=Real.exp_injective (e.trans f.symm)
  linarith

theorem confluent_twist_components (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re=0)
    {C:ℝ}(hC:0<C)(he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=C*Q.sigma S P p)
    (p:OrbitPlane)(h:p∈Exterior):
    twistRX S P p=0 ∧
    twistRY S P p= -2*Q.radialCoordinate S P 0*Q.Py S P p.2/Q.sigma S P p:=by
  have z:∀ᶠ q in 𝓝 p,P.lam q=0:=by
    filter_upwards [(isOpen_Ioo.prod isOpen_Ioo).mem_nhds h] with q hq using
      (Q.confluent_boost_and_polar S P hD ht hp hJ hT q hq).1
  have ld:fderiv ℝ P.lam p=0:=by
    rw [Filter.EventuallyEq.fderiv_eq z]
    simp
  have bx:boostRX S P p=0:=by
    change S.μ⁻¹*orbD 0 P.lam p/2=0
    unfold orbD
    rw [ld]
    simp
  have by':boostRY S P p=0:=by
    change orbD 1 P.lam p/2=0
    unfold orbD
    rw [ld]
    simp
  obtain ⟨ax,ay⟩:=Q.separated_scales S P hC he p h
  rw [Q.confluent_radial_rate S P hT,mul_zero,zero_div] at ax
  obtain ⟨_,_,gr,gi⟩:=Q.chiral_components S P ht hp p h
  rw [Q.confluent_radial_rate S P hT,zero_add,Q.confluent_radius_constant S P hT p.1] at gr
  rw [Q.confluent_radial_rate S P hT,zero_add] at gi
  have a:=(transport S P hD).Az p h
  rw [dzConformal_ofReal] at a
  have ar:=congrArg Complex.re a
  have ai:=congrArg Complex.im a
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,←Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,zero_sub,zero_add,add_zero,sub_zero,
    Complex.div_ofNat_re,Complex.div_ofNat_im] at ar ai
  obtain ⟨br,bi⟩:=beta_components S P p
  rw [gr,br,bx,zero_add] at ar
  rw [gi,bi,by',neg_zero,zero_add] at ai
  norm_num at ar ai
  change 2*(1/2*scaleX S p)=_ at ar
  change -(2*(1/2*scaleY S p))=_ at ai
  rw [ax] at ar
  rw [ay] at ai
  constructor
  · linear_combination -2*ai
  · linear_combination -2*ar

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
