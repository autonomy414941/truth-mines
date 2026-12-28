module

public import TruthMines.Results.KerrDeSitterUniqueness.PrincipalBoostRatios
import Mathlib.Tactic

/-! # Principal cyclic covectors of the actual boosted frame

The coefficients are computed from the original Killing metric and the
principal gradients, not introduced as a substitute metric. -/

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

theorem actual_frame_gradients (ht:Q.cT.im=0)(hp:Q.cP.im=0)
    (p:OrbitPlane)(h:p∈Exterior):
    Q.Rx S P p.1=Real.exp (S.a p)*(S.U p*Q.cT.re*halfCosh S P p-
      S.V p*(Q.cP.re+S.drag p*Q.cT.re)*halfSinh S P p) ∧
    Q.Py S P p.2=Real.exp (S.a p)*(S.U p*Q.cT.re*halfSinh S P p-
      S.V p*(Q.cP.re+S.drag p*Q.cT.re)*halfCosh S P p):=by
  obtain ⟨ex,ey⟩:=Q.separated_gradients S P ht hp h
  have e1:=congrArg Complex.re ex
  have e2:=congrArg Complex.im ey
  unfold X xp xm cyclic at e1
  unfold Y xp xm cyclic at e2
  simp only [Complex.mul_re,Complex.mul_im,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,Complex.div_ofNat_re,Complex.div_ofNat_im,
    ht,hp] at e1 e2
  unfold halfCosh halfSinh ep em
  constructor
  · linear_combination -e1
  · linear_combination -e2

def radialAxial (p:OrbitPlane):ℝ:=Real.exp (S.a p)*S.V p*halfSinh S P p/Q.Rx S P p.1
def polarAxial (p:OrbitPlane):ℝ:=Real.exp (S.a p)*S.V p*halfCosh S P p/Q.Py S P p.2

def radialTime (p:OrbitPlane):ℝ:=Real.exp (S.a p)*
    (S.U p*halfCosh S P p-S.V p*S.drag p*halfSinh S P p)/Q.Rx S P p.1
def polarTime (p:OrbitPlane):ℝ:=Real.exp (S.a p)*
    (S.U p*halfSinh S P p-S.V p*S.drag p*halfCosh S P p)/Q.Py S P p.2

theorem principal_cyclic_normalization (ht:Q.cT.im=0)(hp:Q.cP.im=0)
    (p:OrbitPlane)(h:p∈Exterior)(hr:Q.Rx S P p.1≠0)(hs:Q.Py S P p.2≠0):
    Q.cT.re*Q.radialTime S P p-Q.cP.re*Q.radialAxial S P p=1 ∧
    Q.cT.re*Q.polarTime S P p-Q.cP.re*Q.polarAxial S P p=1:=by
  obtain ⟨rx,py⟩:=Q.actual_frame_gradients S P ht hp p h
  constructor
  · unfold radialTime radialAxial
    field_simp [hr]
    linear_combination -rx
  · unfold polarTime polarAxial
    field_simp [hs]
    linear_combination -py

theorem separated_axial_difference (ht:Q.cT.im=0)(hp:Q.cP.im=0)
    (p:OrbitPlane)(h:p∈Exterior)(hr:Q.Rx S P p.1≠0)(hs:Q.Py S P p.2≠0)
    {k:ℝ}(hk:S.U p*S.V p=k*Q.Rx S P p.1*Q.Py S P p.2):
    Q.polarAxial S P p-Q.radialAxial S P p=Real.exp (2*S.a p)*k*Q.cT.re:=by
  obtain ⟨rx,py⟩:=Q.actual_frame_gradients S P ht hp p h
  have e:halfCosh S P p*Q.Rx S P p.1-halfSinh S P p*Q.Py S P p.2=
      Real.exp (S.a p)*S.U p*Q.cT.re:=by
    linear_combination halfCosh S P p*rx-halfSinh S P p*py+
      Real.exp (S.a p)*S.U p*Q.cT.re*boost_hyperbolic_norm S P p
  unfold polarAxial radialAxial
  -- The double exponential is the square of the single exponential.
  have hpow:Real.exp (2*S.a p)=(Real.exp (S.a p))^2:=by
    rw [pow_two,←Real.exp_add]
    congr 1
    ring
  rw [hpow]
  field_simp [hr,hs]
  linear_combination S.V p*e+Real.exp (S.a p)*Q.cT.re*hk

theorem axial_ratio_forms (p:OrbitPlane)(h:p∈Exterior)
    {k:ℝ}(hr:Q.Rx S P p.1≠0)(hs:Q.Py S P p.2≠0)
    (hk:S.U p*S.V p=k*Q.Rx S P p.1*Q.Py S P p.2):
    Q.radialAxial S P p=k*Q.Py S P p.2*sinhRatio S P p ∧
    Q.polarAxial S P p=k*Q.Rx S P p.1*coshRatio S P p:=by
  constructor
  · unfold radialAxial sinhRatio
    field_simp [hr,(U_pos S h).ne']
    linear_combination halfSinh S P p*hk
  · unfold polarAxial coshRatio
    field_simp [hs,(U_pos S h).ne']
    linear_combination halfCosh S P p*hk

end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
