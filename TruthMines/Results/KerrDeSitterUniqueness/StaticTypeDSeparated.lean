/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.StaticTypeDTransport
public import TruthMines.Results.KerrDeSitterUniqueness.ReflectedCalculus
public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentDirichletSine
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic

/-! Actual separated Killing norms and the real nonzero Weyl first
integral in the zero-spin branch. Endpoint data use the original
smooth reflected profiles and the actual strut-free conditions. -/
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

variable (S:Space)(P:ReducedConformalRouthianPackage S)
variable (hJ:P.J=0)(hlam:P.lam=(fun _=>0))

include hJ in
theorem E_im_zero (p:OrbitPlane)(hp:p∈Exterior):(E S P p).im=0:=by
  have e:=(wirtingerSelfDualWeyl_re_im_eq S.μ_pos.ne' (Λ:=S.Λ) (a:=S.a) (Y:=P.Y)
    (U_pos S hp).ne' (V_pos S hp).ne').2
  have d:=zero_spin_derivatives S P hJ p hp
  rw [d.1,d.2.1] at e
  simp only [mul_zero,zero_div,add_zero] at e
  exact (mul_eq_zero.mp e).resolve_left (Real.exp_pos _).ne'

include hJ hlam in
theorem weyl_constant (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)(T:Transport S P):
    ∃k:ℝ,k≠0 ∧ ∀p∈Exterior,(E S P p).re=k*(R S p)^3:=by
  let W:=fun p=>Rc S p^3
  have W0(p:OrbitPlane)(_hp:p∈Exterior):W p≠0:=pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (R_pos S p).ne')
  have eW:W=fun p=>Rc S p*Rc S p*Rc S p:=by funext p;unfold W;ring
  have Wd(p:OrbitPlane)(_hp:p∈Exterior):ComplexDiffAt W p:=by
    rw [eW]
    exact ((Rc_diff S p).mul (Rc_diff S p)).mul (Rc_diff S p)
  have Wz(p:OrbitPlane)(hp:p∈Exterior):dzConformal S.μ W p=-(3/2:ℂ)*TypeD.G S P p*W p:=by
    rw [eW,dzConformal_mul S.μ ((Rc_diff S p).mul (Rc_diff S p)) (Rc_diff S p),
      dzConformal_mul S.μ (Rc_diff S p) (Rc_diff S p),(R_transport S P hJ hlam T p hp).1]
    ring
  have Wb(p:OrbitPlane)(hp:p∈Exterior):dbarConformal S.μ W p=-(3/2:ℂ)*F S P p*W p:=by
    rw [eW,dbarConformal_mul S.μ ((Rc_diff S p).mul (Rc_diff S p)) (Rc_diff S p),
      dbarConformal_mul S.μ (Rc_diff S p) (Rc_diff S p),(R_transport S P hJ hlam T p hp).2]
    ring
  have Ed(p:OrbitPlane)(hp:p∈Exterior):ComplexDiffAt (E S P) p:=
    ⟨(T.E2.1.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).differentiableAt (by decide),
      (T.E2.2.contDiffAt ((isOpen_Ioo.prod isOpen_Ioo).mem_nhds hp)).differentiableAt (by decide)⟩
  have Ez(p:OrbitPlane)(hp:p∈Exterior):dzConformal S.μ (E S P) p=-(3/2:ℂ)*TypeD.G S P p*E S P p:=by
    rw [T.Ez p hp];ring
  have Eb(p:OrbitPlane)(hp:p∈Exterior):dbarConformal S.μ (E S P) p=-(3/2:ℂ)*F S P p*E S P p:=by
    rw [T.Eb p hp];ring
  have ec:=chiral_ratio_const ((convex_Ioo _ _).prod (convex_Ioo _ _))
    (isOpen_Ioo.prod isOpen_Ioo) S.μ_pos.ne' Ed Wd W0 Ez Wz Eb Wb
  let k:ℝ:=(E S P mid).re/(R S mid)^3
  have ek:(k:ℂ)=E S P mid/W mid:=by
    have z:(E S P mid)=((E S P mid).re:ℂ):=by
      apply Complex.ext
      · simp
      · rw [E_im_zero S P hJ mid mid_in,Complex.ofReal_im]
    unfold k W Rc
    rw [Complex.ofReal_div,Complex.ofReal_pow]
    conv_rhs => rw [z]
  have k0:k≠0:=by
    intro z
    have e:=ek
    rw [z,Complex.ofReal_zero,eq_comm,div_eq_zero_iff] at e
    exact e.elim (hD mid mid_in).2.2.2.2.1 (W0 mid mid_in)
  refine ⟨k,k0,?_⟩
  intro p hp
  have eq: E S P p=(k:ℂ)*W p:=(div_eq_iff (W0 p hp)).mp ((ec p hp mid mid_in).trans ek.symm)
  have re:=congrArg Complex.re eq
  simpa [W,Rc,←Complex.ofReal_pow,←Complex.ofReal_mul] using re

def f (x:ℝ):ℝ := R S (x,Real.pi/2)*S.U (x,Real.pi/2)
def g (y:ℝ):ℝ := R S (Real.pi/2,y)*S.V (Real.pi/2,y)
theorem f_smooth:ContDiff ℝ ∞ (f S):=
  ((R_smooth S).mul (U_smooth S)).comp (contDiff_id.prodMk contDiff_const)
theorem g_smooth:ContDiff ℝ ∞ (g S):=
  ((R_smooth S).mul (V_smooth S)).comp (contDiff_const.prodMk contDiff_id)
theorem f_pos {x:ℝ}(hx:x∈Ioo 0 Real.pi):0<f S x:=
  mul_pos (R_pos S _) (U_pos S ⟨hx,mid_in.2⟩)
theorem g_pos {y:ℝ}(hy:y∈Ioo 0 Real.pi):0<g S y:=
  mul_pos (R_pos S _) (V_pos S ⟨mid_in.1,hy⟩)
theorem f_ends:f S 0=0 ∧ f S Real.pi=0:=by
  simp [f,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.U]
theorem g_ends:g S 0=0 ∧ g S Real.pi=0:=by
  simp [g,TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V]

include hJ hlam in
theorem norm_separation (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    R S p*S.U p=f S p.1 ∧ R S p*S.V p=g S p.2:=by
  let F:=fun q=>R S q*S.U q
  let G:=fun q=>R S q*S.V q
  have fs:ContDiff ℝ ∞ F:=(R_smooth S).mul (U_smooth S)
  have gs:ContDiff ℝ ∞ G:=(R_smooth S).mul (V_smooth S)
  have Fy(y:ℝ)(hy:y∈Ioo 0 Real.pi):HasDerivAt (fun y=>F (p.1,y)) 0 y:=by
    have h: (p.1,y)∈Exterior:=⟨hp.1,hy⟩
    have e:=(gradient_ratios S P hJ hlam T (p.1,y) h).2
    have z:orbD 1 F (p.1,y)=0:=by
      unfold F
      rw [orbD_mul (R_smooth S) (U_smooth S),R_rate]
      have ee:orbD 1 S.U (p.1,y)=orbD 1 S.a (p.1,y)*S.U (p.1,y):=
        (div_eq_iff (U_pos S h).ne').mp e
      rw [ee]
      ring
    simpa [z] using sliceY_hasDeriv fs p.1 y
  have Gx(x:ℝ)(hx:x∈Ioo 0 Real.pi):HasDerivAt (fun x=>G (x,p.2)) 0 x:=by
    have h: (x,p.2)∈Exterior:=⟨hx,hp.2⟩
    have e:=(gradient_ratios S P hJ hlam T (x,p.2) h).1
    have z:orbD 0 G (x,p.2)=0:=by
      unfold G
      rw [orbD_mul (R_smooth S) (V_smooth S),R_rate]
      have ee:orbD 0 S.V (x,p.2)=orbD 0 S.a (x,p.2)*S.V (x,p.2):=
        (div_eq_iff (V_pos S h).ne').mp e
      rw [ee]
      ring
    simpa [z] using sliceX_hasDeriv gs x p.2
  obtain ⟨k,hk⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun y hy=>(Fy y hy).differentiableAt.differentiableWithinAt) (fun y hy=>(Fy y hy).deriv)
  obtain ⟨l,hl⟩:=isOpen_Ioo.exists_is_const_of_deriv_eq_zero
    (convex_Ioo (0:ℝ) Real.pi).isPreconnected
    (fun x hx=>(Gx x hx).differentiableAt.differentiableWithinAt) (fun x hx=>(Gx x hx).deriv)
  exact ⟨(hk p.2 hp.2).trans (hk (Real.pi/2) mid_in.2).symm,
    (hl p.1 hp.1).trans (hl (Real.pi/2) mid_in.1).symm⟩

theorem g_end_rates:deriv (g S) 0=1 ∧ deriv (g S) Real.pi= -1:=by
  let h:ℝ→ℝ:=fun y=>R S (Real.pi/2,y)*S.v₀ (Real.pi/2,y)
  have hs:ContDiff ℝ ∞ h:=((R_smooth S).mul S.v₀_smooth).comp (contDiff_const.prodMk contDiff_id)
  have hg:g S=fun y=>Real.sin y*h y:=by funext y;unfold g h TwoHorizonStationaryAxisymmetricDeSitterSpacetime4.V;ring
  have hh:=S.strut_free_axes (Real.pi/2) (Ioo_subset_Icc_self mid_in.1)
  have h0:h 0=1:=by
    unfold h R
    rw [hh.1,←Real.exp_add,neg_add_cancel,Real.exp_zero]
  have hπ:h Real.pi=1:=by
    unfold h R
    rw [hh.2,←Real.exp_add,neg_add_cancel,Real.exp_zero]
  rw [hg]
  constructor
  · change deriv (Real.sin * h) 0=1
    rw [((Real.hasDerivAt_sin 0).mul ((hs.differentiable (by simp) 0).hasDerivAt)).deriv]
    simp [h0]
  · change deriv (Real.sin * h) Real.pi= -1
    rw [((Real.hasDerivAt_sin Real.pi).mul ((hs.differentiable (by simp) Real.pi).hasDerivAt)).deriv]
    simp [hπ]

include hJ in
theorem shift_constant : ∀p∈Exterior,S.drag p=S.drag mid:=by
  have hc:Convex ℝ Exterior:=(convex_Ioo _ _).prod (convex_Ioo _ _)
  have ho:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  have z(p:OrbitPlane)(hp:p∈Exterior):dzConformal S.μ (fun q=>(S.drag q:ℂ)) p=0:=by
    have e:=zero_spin_derivatives S P hJ p hp
    rw [dzConformal_ofReal,e.2.2.1,e.2.2.2]
    simp
  have b(p:OrbitPlane)(hp:p∈Exterior):dbarConformal S.μ (fun q=>(S.drag q:ℂ)) p=0:=by
    have e:=zero_spin_derivatives S P hJ p hp
    rw [dbarConformal_ofReal,e.2.2.1,e.2.2.2]
    simp
  intro p hp
  exact Complex.ofReal_injective (chiral_const_on hc ho S.μ_pos.ne'
    (fun q _=>ComplexDiffAt.ofReal (S.drag_smooth.differentiable (by simp) q)) z b p hp mid mid_in)

end TruthMines.Results.KerrDeSitterUniqueness.StaticTypeD
