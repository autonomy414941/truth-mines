module

public import TruthMines.Results.KerrDeSitterUniqueness.TypeDRealFactors
import Mathlib.Tactic

/-! # Actual first integrals of the type-D reduced system

The two homogeneous factors recover the candidate Killing
coefficients. The dragging term is the original metric shift.
Neither reality nor linear independence of these coefficients is
assumed at this step. -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter
open scoped Topology ContDiff
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
namespace TruthMines.Results.KerrDeSitterUniqueness.TypeD

variable (S:Space)(P:ReducedConformalRouthianPackage S)

def BT (p:OrbitPlane):ℂ:=timePref S p*(xp S P p*F S P p+xm S P p*G S P p)
def BV (p:OrbitPlane):ℂ:=axialPref S p*(xp S P p*F S P p-xm S P p*G S P p)
def BP (p:OrbitPlane):ℂ:=BV S P p-(S.drag p:ℂ)*BT S P p

theorem transport_factors (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    (dzConformal S.μ (BT S P) p= -G S P p/2*BT S P p ∧
      dbarConformal S.μ (BT S P) p= -F S P p/2*BT S P p)∧
    (dzConformal S.μ (BV S P) p= -G S P p/2*BV S P p+
        dzConformal S.μ (fun q=>(S.drag q:ℂ)) p*BT S P p∧
      dbarConformal S.μ (BV S P) p= -F S P p/2*BV S P p+
        dbarConformal S.μ (fun q=>(S.drag q:ℂ)) p*BT S P p)∧
    ComplexDiffAt (BT S P) p ∧ ComplexDiffAt (BV S P) p ∧ ComplexDiffAt (BP S P) p:=by
  have O:IsOpen Exterior:=isOpen_Ioo.prod isOpen_Ioo
  obtain ⟨dxp,dxm,dt,dv⟩:=factor_differentiable S P T p hp
  have dF:ComplexDiffAt (F S P) p:=
    ⟨(T.F2.1.contDiffAt (O.mem_nhds hp)).differentiableAt (by decide),
     (T.F2.2.contDiffAt (O.mem_nhds hp)).differentiableAt (by decide)⟩
  have dG:ComplexDiffAt (G S P) p:=
    ⟨(T.G2.1.contDiffAt (O.mem_nhds hp)).differentiableAt (by decide),
     (T.G2.2.contDiffAt (O.mem_nhds hp)).differentiableAt (by decide)⟩
  have dB:ComplexDiffAt (BT S P) p:=dt.mul ((dxp.mul dF).add (dxm.mul dG))
  have dV:ComplexDiffAt (BV S P) p:=dv.mul ((dxp.mul dF).sub (dxm.mul dG))
  have dP:ComplexDiffAt (BP S P) p:=
    dV.sub ((ComplexDiffAt.ofReal (S.drag_smooth.differentiable (by simp) p)).mul dB)
  obtain ⟨az,cz,c,ab⟩:=shear_components S P p
  have SI:(xp S P p^2*A S P p+(xp S P p)⁻¹^2*starRingEnd ℂ (C S P p))/2=Sz S p:=by
    rw [az,cz];ring
  have JI:(xp S P p^2*A S P p-(xp S P p)⁻¹^2*starRingEnd ℂ (C S P p))/2=
      Complex.I*jz S P p:=by rw [az,cz];ring
  have Sb:((xp S P p)⁻¹^2*C S P p+xp S P p^2*starRingEnd ℂ (A S P p))/2=
      starRingEnd ℂ (Sz S p):=by rw [c,ab];ring
  have Jb:((xp S P p)⁻¹^2*C S P p-xp S P p^2*starRingEnd ℂ (A S P p))/2=
      Complex.I*starRingEnd ℂ (jz S P p):=by rw [c,ab];ring
  have zAlg:=typeD_first_integral_z (A S P p) (C S P p) (L S p)
      (starRingEnd ℂ (L S p)) (starRingEnd ℂ (C S P p)) (β S P p)
      (xp S P p) (xp_nonzero S P p)
  have bAlg:=typeD_first_integral_dbar (A S P p) (C S P p) (L S p)
      (starRingEnd ℂ (L S p)) (starRingEnd ℂ (A S P p)) (starRingEnd ℂ (β S P p))
      (xp S P p) (xp_nonzero S P p)
  dsimp only at zAlg bAlg
  rw [SI,JI,←xm_eq_inv S P p] at zAlg
  rw [Sb,Jb,←xm_eq_inv S P p] at bAlg
  obtain ⟨xz,xmz⟩:=boost_z S P T p hp
  obtain ⟨xb,xmb⟩:=boost_bar S P T p hp
  obtain ⟨tz,vz⟩:=pref_z S P T p hp
  obtain ⟨tb,vb⟩:=pref_bar S P T p hp
  have rel:=pref_relation S p hp
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,dB,dV,dP⟩
  · unfold BT
    rw [dzConformal_mul S.μ dt ((dxp.mul dF).add (dxm.mul dG)),
      dzConformal_add S.μ (dxp.mul dF) (dxm.mul dG),dzConformal_mul S.μ dxp dF,
      dzConformal_mul S.μ dxm dG,xz,xmz,tz,T.Fz p hp,T.Gz p hp]
    unfold F G H
    linear_combination timePref S p*zAlg.1
  · unfold BT
    rw [dbarConformal_mul S.μ dt ((dxp.mul dF).add (dxm.mul dG)),
      dbarConformal_add S.μ (dxp.mul dF) (dxm.mul dG),dbarConformal_mul S.μ dxp dF,
      dbarConformal_mul S.μ dxm dG,xb,xmb,tb,T.Fb p hp,T.Gb p hp]
    unfold F G H
    linear_combination timePref S p*bAlg.1
  · unfold BV BT
    rw [dzConformal_mul S.μ dv ((dxp.mul dF).sub (dxm.mul dG)),
      dzConformal_sub S.μ (dxp.mul dF) (dxm.mul dG),dzConformal_mul S.μ dxp dF,
      dzConformal_mul S.μ dxm dG,xz,xmz,vz,T.Fz p hp,T.Gz p hp,drag_z S P p hp]
    unfold F G H
    linear_combination axialPref S p*zAlg.2-Complex.I*jz S P p*
      (xp S P p*(A S P p+starRingEnd ℂ (L S p))+xm S P p*(C S P p+L S p))*rel
  · unfold BV BT
    rw [dbarConformal_mul S.μ dv ((dxp.mul dF).sub (dxm.mul dG)),
      dbarConformal_sub S.μ (dxp.mul dF) (dxm.mul dG),dbarConformal_mul S.μ dxp dF,
      dbarConformal_mul S.μ dxm dG,xb,xmb,vb,T.Fb p hp,T.Gb p hp,drag_bar S P p hp]
    unfold F G H
    linear_combination axialPref S p*bAlg.2+Complex.I*starRingEnd ℂ (jz S P p)*
      (xp S P p*(A S P p+starRingEnd ℂ (L S p))+xm S P p*(C S P p+L S p))*rel

theorem angular_factor_transport (T:Transport S P)(p:OrbitPlane)(hp:p∈Exterior):
    dzConformal S.μ (BP S P) p= -G S P p/2*BP S P p ∧
      dbarConformal S.μ (BP S P) p= -F S P p/2*BP S P p:=by
  obtain ⟨⟨zt,bt⟩,⟨zv,bv⟩,dBT,dBV,dBP⟩:=transport_factors S P T p hp
  have dd:ComplexDiffAt (fun q=>(S.drag q:ℂ)) p:=
    ComplexDiffAt.ofReal (S.drag_smooth.differentiable (by simp) p)
  unfold BP
  constructor
  · rw [dzConformal_sub S.μ dBV (dd.mul dBT),
      dzConformal_mul S.μ dd dBT,zt,zv]
    ring
  · rw [dbarConformal_sub S.μ dBV (dd.mul dBT),
      dbarConformal_mul S.μ dd dBT,bt,bv]
    ring

end TruthMines.Results.KerrDeSitterUniqueness.TypeD
