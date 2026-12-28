module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterBoyerLindquistCoordinates
import Mathlib.Tactic

/-! # The true equivariant coordinate diffeomorphism of the exterior -/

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
namespace RotatingCarterModel
variable (H:RotatingCarterModel S P Q)

def xi:ℝ:=kdsXiScalar H.model.Λ H.model.a

theorem xi_pos:0<H.xi S P Q:=by
  unfold xi kdsXiScalar
  have e:=H.model.Λ_pos
  positivity

def timeScale:ℝ:=H.xi S P Q/(H.α*|Q.cT.re|)
def frameShift:ℝ:= -Q.cP.re/Q.cT.re

theorem timeScale_pos (hT:Q.cT.re≠0):0<H.timeScale S P Q:=
  div_pos (H.xi_pos S P Q) (mul_pos H.αpos (abs_pos.mpr hT))

def toBL (q:Vec4):Vec4:= ![H.timeScale S P Q*q 0,q 1-frameShift S P Q*q 0,H.radius S P Q (q 2),H.latitude S P Q (q 3)]
def fromBL (q:Vec4):Vec4:= ![q 0/H.timeScale S P Q,
  q 1+frameShift S P Q*(q 0/H.timeScale S P Q),
  Function.invFunOn (H.radius S P Q) (Ioo 0 Real.pi) (q 2),
  Function.invFunOn (H.latitude S P Q) (Ioo 0 Real.pi) (q 3)]

theorem toBL_smooth (i:Fin 4):ContDiffOn ℝ ∞ (fun q=>H.toBL S P Q q i) exteriorRectDomain4:=by
  fin_cases i
  · exact (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0:Fin 4))).contDiffOn
  · exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1:Fin 4)).sub (contDiff_const.mul (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0:Fin 4)))).contDiffOn
  · exact ((H.radius_smooth S P Q).comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2:Fin 4))).contDiffOn
  · exact ((H.latitude_smooth S P Q).comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3:Fin 4))).contDiffOn

theorem fromBL_smooth (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    (i:Fin 4):ContDiffOn ℝ ∞ (fun q=>H.fromBL S P Q q i) (kdsBLDomain4 H.model):=by
  fin_cases i
  · exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0:Fin 4)).div_const _).contDiffOn
  · exact ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (1:Fin 4)).add (contDiff_const.mul
      ((contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (0:Fin 4)).div_const _))).contDiffOn
  · exact (H.radius_inverse_smooth S P Q hT).comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (2:Fin 4)).contDiffOn
      (fun q h=>⟨h.1,h.2.1⟩)
  · exact (H.latitude_inverse_smooth S P Q hD ht hp hJ).comp (contDiff_apply ℝ (fun _ : Fin 4 => ℝ) (3:Fin 4)).contDiffOn
      (fun q h=>abs_lt.mp h.2.2)

theorem toBL_maps (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0):
    MapsTo (H.toBL S P Q) exteriorRectDomain4 (kdsBLDomain4 H.model):=by
  intro q h
  have r: H.radius S P Q (q 2) ∈ Ioo H.model.r_b H.model.r_c:=
    (H.radius_bijOn S P Q hT).mapsTo h.1
  have u: H.latitude S P Q (q 3)∈Ioo (-1) 1:=
    (H.latitude_bijOn S P Q hD ht hp hJ).mapsTo h.2
  exact ⟨r.1,r.2,abs_lt.mpr u⟩

theorem fromBL_maps (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0):
    MapsTo (H.fromBL S P Q) (kdsBLDomain4 H.model) exteriorRectDomain4:=by
  intro q h
  exact ⟨(H.radius_bijOn S P Q hT).surjOn.mapsTo_invFunOn ⟨h.1,h.2.1⟩,
    (H.latitude_bijOn S P Q hD ht hp hJ).surjOn.mapsTo_invFunOn (abs_lt.mp h.2.2)⟩

theorem fromBL_toBL (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    (q:Vec4)(h:q∈exteriorRectDomain4):
    H.fromBL S P Q (H.toBL S P Q q)=q:=by
  have s: H.timeScale S P Q≠0:=(H.timeScale_pos S P Q hT).ne'
  have r:Function.invFunOn (H.radius S P Q) (Ioo 0 Real.pi) (H.radius S P Q (q 2))=q 2:=
    (H.radius_bijOn S P Q hT).injOn.leftInvOn_invFunOn h.1
  have u:Function.invFunOn (H.latitude S P Q) (Ioo 0 Real.pi) (H.latitude S P Q (q 3))=q 3:=
    (H.latitude_bijOn S P Q hD ht hp hJ).injOn.leftInvOn_invFunOn h.2
  ext i
  fin_cases i
  · change H.timeScale S P Q*q 0/H.timeScale S P Q=q 0
    field_simp [s]
  · change q 1-frameShift S P Q*q 0+frameShift S P Q*
      (H.timeScale S P Q*q 0/H.timeScale S P Q)=q 1
    field_simp [s]
    ring
  · exact r
  · exact u

theorem toBL_fromBL (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(hT:Q.cT.re≠0)
    (q:Vec4)(h:q∈kdsBLDomain4 H.model):
    H.toBL S P Q (H.fromBL S P Q q)=q:=by
  have s: H.timeScale S P Q≠0:=(H.timeScale_pos S P Q hT).ne'
  have r: H.radius S P Q (Function.invFunOn (H.radius S P Q) (Ioo 0 Real.pi) (q 2))=q 2:=
    (H.radius_bijOn S P Q hT).surjOn.rightInvOn_invFunOn ⟨h.1,h.2.1⟩
  have u: H.latitude S P Q (Function.invFunOn (H.latitude S P Q) (Ioo 0 Real.pi) (q 3))=q 3:=
    (H.latitude_bijOn S P Q hD ht hp hJ).surjOn.rightInvOn_invFunOn (abs_lt.mp h.2.2)
  ext i
  fin_cases i
  · change H.timeScale S P Q*(q 0/H.timeScale S P Q)=q 0
    field_simp [s]
  · change q 1+frameShift S P Q*(q 0/H.timeScale S P Q)-frameShift S P Q*
      (q 0/H.timeScale S P Q)=q 1
    ring
  · exact r
  · exact u

theorem toBL_axial_equivariant (θ:ℝ)(q:Vec4):
    H.toBL S P Q (axialShift4 θ q)=axialShift4 θ (H.toBL S P Q q):=by
  ext i
  fin_cases i <;> simp [toBL,axialShift4] <;> ring

theorem toBL_time_equivariant (τ:ℝ)(q:Vec4):
    H.toBL S P Q (timeShift4 τ q)=
      timeShift4 (H.timeScale S P Q*τ) (axialShift4 (-(frameShift S P Q*τ)) (H.toBL S P Q q)):=by
  ext i
  fin_cases i <;> simp [toBL,axialShift4,timeShift4] <;> ring

end RotatingCarterModel
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
