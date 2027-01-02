module

public import TruthMines.Results.KerrDeSitterUniqueness.NariaiEquivariantMap
import Mathlib.Tactic

/-! # Real polar speed and positive metric normalization -/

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
namespace ConfluentQuarticData
variable (H:ConfluentQuarticData S P Q)
namespace NormalizedModel
variable (M:NormalizedModel S P Q H)

def sig0(y:ℝ):ℝ:=M.radialFactor S P Q H*(1+M.model.s_p^2*(M.latitude S P Q H y)^2)
def latitudeWeight(y:ℝ):ℝ:=(1-(M.latitude S P Q H y)^2)*M.delta S P Q H y
def horizonFactor:ℝ:=M.radialFactor S P Q H*(1+M.model.s_p^2)

theorem horizonFactor_eq:
    M.horizonFactor S P Q H=M.α^2*((Q.radialCoordinate S P 0)^2+(Q.polarCoordinate S P 0)^2):=by
  unfold horizonFactor radialFactor
  rw [M.spin_square_relation S P Q H]
  ring

theorem horizonFactor_pos:0<M.horizonFactor S P Q H:=by
  rw [M.horizonFactor_eq S P Q H]
  exact mul_pos (sq_pos_of_pos M.αpos) (add_pos_of_pos_of_nonneg (sq_pos_of_pos H.radiusPos) (sq_nonneg _))

theorem sig0_eq (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(y:ℝ):
    M.sig0 S P Q H y=M.α^2*((Q.radialCoordinate S P 0)^2+(Q.polarCoordinate S P y)^2):=by
  unfold sig0 radialFactor latitude
  rw [M.spin,sq_abs]
  field_simp [M.pole_ne S P Q H hD ht hp hJ,H.radiusPos.ne']

theorem sig0_pos(y:ℝ):0<M.sig0 S P Q H y:=by
  unfold sig0 radialFactor
  exact mul_pos (mul_pos (sq_pos_of_pos M.αpos) (sq_pos_of_pos H.radiusPos))
    (by positivity)

theorem angular_weight_pos (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0){y:ℝ}(hy:y∈Ioo 0 Real.pi):
    0<M.latitudeWeight S P Q H y:=by
  have h: M.latitude S P Q H y∈Ioo (-1) 1:=
    (M.latitude_bijOn S P Q H hD ht hp hJ).mapsTo hy
  have e:0<1-(M.latitude S P Q H y)^2:=by
    nlinarith [mul_pos (show 0<1-M.latitude S P Q H y by linarith [h.2])
      (show 0<1+M.latitude S P Q H y by linarith [h.1])]
  unfold latitudeWeight
  rw [M.delta_normalized S P Q H hD ht hp hJ]
  have q:=S.Λ_pos
  exact mul_pos e (by positivity)

theorem polar_scaled_square (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0){y:ℝ}(hy:y∈Icc 0 Real.pi):
    M.α^4/H.C*(Q.Py S P y)^2=
      M.α^2*(Q.polarCoordinate S P 0)^2*M.latitudeWeight S P Q H y:=by
  obtain ⟨_,np⟩:=carter_scaled_quartics (Λ:=S.Λ) (ε:= -H.ε) (B:=H.B)
    (a:=Q.polarCoordinate S P 0) (α:=M.α) H.Cpos.ne' (H.polar_root S P Q) M.scale
  have e:=H.polar y hy
  have e':(Q.Py S P y)^2= -(S.Λ*H.C/3)*(Q.polarCoordinate S P y)^4-
    (-H.ε)*(Q.polarCoordinate S P y)^2+H.B:=by linear_combination e
  rw [e',np]
  unfold latitudeWeight
  rw [M.delta_normalized S P Q H hD ht hp hJ]
  unfold latitude
  field_simp [M.pole_ne S P Q H hD ht hp hJ]

theorem polar_axis_normalized (hT:Q.cT.re=0):
    Q.cP.re*M.horizonFactor S P Q H=Q.polarCoordinate S P 0*M.xi S P Q H:=by
  rw [M.horizonFactor_eq S P Q H]
  linear_combination M.axis_scale S P Q H hT

end NormalizedModel
end ConfluentQuarticData
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
