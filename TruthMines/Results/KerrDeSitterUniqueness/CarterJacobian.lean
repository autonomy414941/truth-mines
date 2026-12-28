module

public import TruthMines.Results.KerrDeSitterUniqueness.CarterEquivariantCoordinateMap
import Mathlib.Tactic

/-! # Actual 4D coordinate Jacobian of the BL diffeomorphism -/

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Matrix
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

theorem toBL_jacobian (q:Vec4):
    jacobianMat4 (H.toBL S P Q) q=Matrix.of
      ![![H.timeScale S P Q,0,0,0],![-frameShift S P Q,1,0,0],
        ![0,0,H.α*S.μ*Q.Rx S P (q 2),0],![0,0,0,H.α*Q.Py S P (q 3)/H.model.a]]:=by
  let proj:=fun i:Fin 4=>ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ) i
  have d(i:Fin 4):HasFDerivAt (fun q:Vec4=>q i) (proj i) q:=(proj i).hasFDerivAt
  have d0:HasFDerivAt (fun z:Vec4=>H.timeScale S P Q*z 0) ((H.timeScale S P Q) • proj 0) q:=
    (d 0).const_mul _
  have d1:HasFDerivAt (fun z:Vec4=>z 1-frameShift S P Q*z 0) (proj 1-(frameShift S P Q) • proj 0) q:=
    (d 1).sub ((d 0).const_mul _)
  have d2:HasFDerivAt (fun z:Vec4=>H.radius S P Q (z 2)) ((H.α*S.μ*Q.Rx S P (q 2)) • proj 2) q:=by
    change HasFDerivAt (H.radius S P Q ∘ fun z:Vec4=>z 2) _ q
    exact (H.radius_derivative S P Q (q 2)).comp_hasFDerivAt q (d 2)
  have d3:HasFDerivAt (fun z:Vec4=>H.latitude S P Q (z 3)) ((H.α*Q.Py S P (q 3)/H.model.a) • proj 3) q:=by
    change HasFDerivAt (H.latitude S P Q ∘ fun z:Vec4=>z 3) _ q
    exact (H.latitude_derivative S P Q (q 3)).comp_hasFDerivAt q (d 3)
  ext i j
  fin_cases i
  · change fderiv ℝ (fun z:Vec4=>H.timeScale S P Q*z 0) q (basisVec4 j)=_
    rw [d0.fderiv]
    fin_cases j <;> simp [proj,basisVec4]
  · change fderiv ℝ (fun z:Vec4=>z 1-frameShift S P Q*z 0) q (basisVec4 j)=_
    rw [d1.fderiv]
    fin_cases j <;> simp [proj,basisVec4]
  · change fderiv ℝ (fun z:Vec4=>H.radius S P Q (z 2)) q (basisVec4 j)=_
    rw [d2.fderiv]
    fin_cases j <;> simp [proj,basisVec4]
  · change fderiv ℝ (fun z:Vec4=>H.latitude S P Q (z 3)) q (basisVec4 j)=_
    rw [d3.fderiv]
    fin_cases j <;> simp [proj,basisVec4]

end RotatingCarterModel
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
