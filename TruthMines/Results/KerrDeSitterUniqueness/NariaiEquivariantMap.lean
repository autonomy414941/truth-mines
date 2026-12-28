module

public import TruthMines.Results.KerrDeSitterUniqueness.NariaiCoordinates
import Mathlib.Tactic

/-! # The actual global equivariant Nariai coordinate diffeomorphism -/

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

def timeScale:ℝ:=Real.sqrt H.C*M.α*H.lapseAmp*M.xi S P Q H*
  ((Q.radialCoordinate S P 0)^2+(Q.polarCoordinate S P 0)^2)

theorem timeScale_pos:0<M.timeScale S P Q H:=by
  unfold timeScale
  exact mul_pos (mul_pos (mul_pos (mul_pos (Real.sqrt_pos_of_pos H.Cpos) M.αpos) H.lapseAmpPos)
    (M.xi_pos S P Q H)) (add_pos_of_pos_of_nonneg (sq_pos_of_pos H.radiusPos) (sq_nonneg _))

def toKN(q:Vec4):Vec4:= ![M.timeScale S P Q H*q 0,q 1-rigidDragging S*q 0,
  radialCoordinateMap S P Q (q 2),M.latitude S P Q H (q 3)]
def fromKN(q:Vec4):Vec4:= ![q 0/M.timeScale S P Q H,q 1+rigidDragging S*(q 0/M.timeScale S P Q H),
  radialCoordinateMap S P Q (q 2),Function.invFunOn (M.latitude S P Q H) (Ioo 0 Real.pi) (q 3)]

theorem toKN_smooth(i:Fin 4):ContDiffOn ℝ ∞ (fun q=>M.toKN S P Q H q i) exteriorRectDomain4:=by
  let d:=fun i:Fin 4=>(contDiff_apply ℝ (fun _:Fin 4=>ℝ) (n:=∞) i)
  fin_cases i
  · exact (contDiff_const.mul (d 0)).contDiffOn
  · exact ((d 1).sub (contDiff_const.mul (d 0))).contDiffOn
  · exact ((radialCoordinateMap_smooth S P Q).comp (d 2)).contDiffOn
  · exact ((M.latitude_smooth S P Q H).comp (d 3)).contDiffOn

theorem fromKN_smooth (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(i:Fin 4):
    ContDiffOn ℝ ∞ (fun q=>M.fromKN S P Q H q i) kerrNariaiDomain4:=by
  let d:=fun i:Fin 4=>(contDiff_apply ℝ (fun _:Fin 4=>ℝ) (n:=∞) i)
  fin_cases i
  · exact ((d 0).div_const _).contDiffOn
  · exact ((d 1).add (contDiff_const.mul ((d 0).div_const _))).contDiffOn
  · exact ((radialCoordinateMap_smooth S P Q).comp (d 2)).contDiffOn
  · exact (M.latitude_inv_smooth S P Q H hD ht hp hJ).comp (d 3).contDiffOn
       (fun q h=>abs_lt.mp h.2)

theorem toKN_maps (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    MapsTo (M.toKN S P Q H) exteriorRectDomain4 kerrNariaiDomain4:=by
  intro q h
  exact ⟨radialCoordinateMap_maps S P Q h.1,
    abs_lt.mpr ((M.latitude_bijOn S P Q H hD ht hp hJ).mapsTo h.2)⟩

theorem fromKN_maps (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0):
    MapsTo (M.fromKN S P Q H) kerrNariaiDomain4 exteriorRectDomain4:=by
  intro q h
  exact ⟨radialCoordinateMap_maps S P Q h.1,
    (M.latitude_bijOn S P Q H hD ht hp hJ).surjOn.mapsTo_invFunOn (abs_lt.mp h.2)⟩

theorem fromKN_toKN (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(q:Vec4)(h:q∈exteriorRectDomain4):
    M.fromKN S P Q H (M.toKN S P Q H q)=q:=by
  have s: M.timeScale S P Q H≠0:=(M.timeScale_pos S P Q H).ne'
  ext i
  fin_cases i
  · change M.timeScale S P Q H*q 0/M.timeScale S P Q H=q 0
    field_simp [s]
  · change q 1-rigidDragging S*q 0+rigidDragging S*
      (M.timeScale S P Q H*q 0/M.timeScale S P Q H)=q 1
    field_simp [s]
    ring
  · exact radialCoordinateMap_involutive S P Q (q 2)
  · exact (M.latitude_bijOn S P Q H hD ht hp hJ).injOn.leftInvOn_invFunOn h.2

theorem toKN_fromKN (hD:SatisfiesPetrovTypeDOnExterior S P.Y P.lam)
    (ht:Q.cT.im=0)(hp:Q.cP.im=0)(hJ:P.J≠0)(q:Vec4)(h:q∈kerrNariaiDomain4):
    M.toKN S P Q H (M.fromKN S P Q H q)=q:=by
  have s: M.timeScale S P Q H≠0:=(M.timeScale_pos S P Q H).ne'
  ext i
  fin_cases i
  · change M.timeScale S P Q H*(q 0/M.timeScale S P Q H)=q 0
    field_simp [s]
  · change q 1+rigidDragging S*(q 0/M.timeScale S P Q H)-rigidDragging S*
      (q 0/M.timeScale S P Q H)=q 1
    ring
  · exact radialCoordinateMap_involutive S P Q (q 2)
  · exact (M.latitude_bijOn S P Q H hD ht hp hJ).surjOn.rightInvOn_invFunOn (abs_lt.mp h.2)

theorem toKN_axial_equivariant (θ:ℝ)(q:Vec4):
    M.toKN S P Q H (axialShift4 θ q)=axialShift4 θ (M.toKN S P Q H q):=by
  ext i
  fin_cases i <;> simp [toKN,axialShift4] <;> ring

theorem toKN_time_equivariant (τ:ℝ)(q:Vec4):
    M.toKN S P Q H (timeShift4 τ q)=
      timeShift4 (M.timeScale S P Q H*τ) (axialShift4 (-(rigidDragging S*τ)) (M.toKN S P Q H q)):=by
  ext i
  fin_cases i <;> simp [toKN,axialShift4,timeShift4] <;> ring

end NormalizedModel
end ConfluentQuarticData
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
