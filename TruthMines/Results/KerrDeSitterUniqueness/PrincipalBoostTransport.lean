module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalBoostComponents
import Mathlib.Tactic

/-! # Carter boost transport from the genuine type-D equations -/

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

theorem separated_scales {K:ℝ}(hk:0<K)
    (he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=K*Q.sigma S P p)
    (p:OrbitPlane)(h:p∈Exterior):
    scaleX S p=Q.radialCoordinate S P p.1*Q.Rx S P p.1/Q.sigma S P p ∧
    scaleY S p=Q.polarCoordinate S P p.2*Q.Py S P p.2/Q.sigma S P p:=by
  obtain ⟨rx,ry⟩:=Q.conformal_gradient S P hk he p h
  change dxConformal S.a p=_ at rx
  change dyConformal S.a p=_ at ry
  constructor
  · unfold scaleX
    rw [rx,Q.radial_rate S P]
    field_simp [S.μ_pos.ne']
  · exact ry

theorem chiral_components (ht:Q.cT.im=0)(hp:Q.cP.im=0)
    (p:OrbitPlane)(h:p∈Exterior):
    let r:=Q.radialCoordinate S P p.1
    let s:=Q.polarCoordinate S P p.2
    let R:=Q.Rx S P p.1
    let W:=Q.Py S P p.2
    let d:=Q.sigma S P p
    (F S P p).re=r*(R-W)/d ∧ (F S P p).im= -s*(R-W)/d ∧
    (G S P p).re=r*(R+W)/d ∧ (G S P p).im= -s*(R+W)/d:=by
  obtain ⟨a,b⟩:=Q.chiral_factors S P ht hp p h
  rw [a,b,Q.separated_on_exterior S P ht hp h]
  simp only [Complex.div_re,Complex.div_im,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    Complex.ofReal_re,Complex.ofReal_im,zero_mul,mul_zero,one_mul,zero_sub,zero_add,add_zero,sub_zero]
  unfold sigma
  exact ⟨by ring,by ring,by ring,by ring⟩

theorem carter_boost_transport (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)
    {K:ℝ}(hk:0<K)(he:∀p∈closedOrbitRect2,Real.exp (2*S.a p)=K*Q.sigma S P p)
    (p:OrbitPlane)(h:p∈Exterior):
    boostRX S P p*(ep S P p+em S P p)=(logUX S p-scaleX S p)*(ep S P p-em S P p) ∧
    boostRY S P p*(ep S P p-em S P p)=(logUY S p-scaleY S p)*(ep S P p+em S P p):=by
  let r:=Q.radialCoordinate S P p.1
  let s:=Q.polarCoordinate S P p.2
  let R:=Q.Rx S P p.1
  let W:=Q.Py S P p.2
  let d:=Q.sigma S P p
  let B:=r*W/d
  let D:=s*R/d
  obtain ⟨ax,ay⟩:=Q.separated_scales S P hk he p h
  change scaleX S p=r*R/d at ax
  change scaleY S p=s*W/d at ay
  obtain ⟨fr,fi,gr,gi⟩:=Q.chiral_components S P ht hp p h
  change (F S P p).re=r*(R-W)/d at fr
  change (F S P p).im= -s*(R-W)/d at fi
  change (G S P p).re=r*(R+W)/d at gr
  change (G S P p).im= -s*(R+W)/d at gi
  have fR:(F S P p).re=scaleX S p-B:=by rw [fr,ax];dsimp [B];ring
  have fI:(F S P p).im=scaleY S p-D:=by rw [fi,ay];dsimp [D];ring
  have gR:(G S P p).re=scaleX S p+B:=by rw [gr,ax];dsimp [B];ring
  have gI:(G S P p).im= -scaleY S p-D:=by rw [gi,ay];dsimp [D];ring
  have a:=(transport S P hD).Az p h
  rw [dzConformal_ofReal] at a
  have ar:=congrArg Complex.re a
  have ai:=congrArg Complex.im a
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.one_re,Complex.one_im,←Complex.ofReal_inv,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,zero_mul,mul_zero,one_mul,zero_sub,zero_add,add_zero,sub_zero,
    Complex.div_ofNat_re,Complex.div_ofNat_im] at ar ai
  obtain ⟨br,bi⟩:=beta_components S P p
  rw [gR,br] at ar
  rw [gI,bi] at ai
  norm_num at ar ai
  change 2*(1/2*scaleX S p)=_ at ar
  change -(2*(1/2*scaleY S p))=_ at ai
  have jy:twistRY S P p= -2*B-2*boostRX S P p:=by linear_combination -2*ar
  have jx:twistRX S P p=2*D+2*boostRY S P p:=by linear_combination -2*ai
  obtain ⟨lr,li⟩:=L_components S p
  obtain ⟨aR,aI,cR,cI⟩:=shear_components_real S P p
  unfold F at fR fI
  unfold G at gR gI
  simp only [Complex.add_re,Complex.add_im,Complex.conj_re,Complex.conj_im] at fR fI gR gI
  rw [aR,lr,jy] at fR
  rw [aI,li,jx] at fI
  rw [cR,lr,jy] at gR
  rw [cI,li,jx] at gI
  refine ⟨radial_boost_algebra (v:=logVX S p) (B:=B) (boost_exp_product S P p) ?_ ?_,
    polar_boost_algebra (v:=logVY S p) (B:=D) (boost_exp_product S P p) ?_ ?_⟩
  · linear_combination 2*fR
  · linear_combination 2*gR
  · linear_combination 2*fI
  · linear_combination 2*gI

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
