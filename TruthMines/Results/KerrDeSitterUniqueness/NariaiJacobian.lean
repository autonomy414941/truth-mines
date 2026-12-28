module

public import TruthMines.Results.KerrDeSitterUniqueness.NariaiEquivariantMap
import Mathlib.Tactic

/-! # The actual 4D rotating Nariai Jacobian -/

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
namespace ConfluentQuarticData
variable (H:ConfluentQuarticData S P Q)
namespace NormalizedModel
variable (M:NormalizedModel S P Q H)

theorem toKN_jacobian(q:Vec4):
    jacobianMat4 (M.toKN S P Q H) q=Matrix.of
      ![![M.timeScale S P Q H,0,0,0],![-rigidDragging S,1,0,0],
        ![0,0,orientation S P Q,0],![0,0,0,Q.Py S P (q 3)/Q.polarCoordinate S P 0]]:=by
  let proj:=fun i:Fin 4=>ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Fin 4=>ℝ) i
  have d(i:Fin 4):HasFDerivAt (fun q:Vec4=>q i) (proj i) q:=(proj i).hasFDerivAt
  have d0:HasFDerivAt (fun z:Vec4=>M.timeScale S P Q H*z 0) ((M.timeScale S P Q H) • proj 0) q:=
    (d 0).const_mul _
  have d1:HasFDerivAt (fun z:Vec4=>z 1-rigidDragging S*z 0) (proj 1-(rigidDragging S) • proj 0) q:=
    (d 1).sub ((d 0).const_mul _)
  have d2:HasFDerivAt (fun z:Vec4=>radialCoordinateMap S P Q (z 2)) ((orientation S P Q) • proj 2) q:=by
    change HasFDerivAt (radialCoordinateMap S P Q ∘ fun z:Vec4=>z 2) _ q
    exact (radialCoordinateMap_derivative S P Q (q 2)).comp_hasFDerivAt q (d 2)
  have d3:HasFDerivAt (fun z:Vec4=>M.latitude S P Q H (z 3)) ((Q.Py S P (q 3)/Q.polarCoordinate S P 0) • proj 3) q:=by
    change HasFDerivAt (M.latitude S P Q H ∘ fun z:Vec4=>z 3) _ q
    exact (M.latitude_derivative S P Q H (q 3)).comp_hasFDerivAt q (d 3)
  ext i j
  fin_cases i
  · change fderiv ℝ (fun z:Vec4=>M.timeScale S P Q H*z 0) q (basisVec4 j)=_
    rw [d0.fderiv]
    fin_cases j <;> simp [proj,basisVec4]
  · change fderiv ℝ (fun z:Vec4=>z 1-rigidDragging S*z 0) q (basisVec4 j)=_
    rw [d1.fderiv]
    fin_cases j <;> simp [proj,basisVec4]
  · change fderiv ℝ (fun z:Vec4=>radialCoordinateMap S P Q (z 2)) q (basisVec4 j)=_
    rw [d2.fderiv]
    fin_cases j <;> simp [proj,basisVec4]
  · change fderiv ℝ (fun z:Vec4=>M.latitude S P Q H (z 3)) q (basisVec4 j)=_
    rw [d3.fderiv]
    fin_cases j <;> simp [proj,basisVec4]

end NormalizedModel
end ConfluentQuarticData
end PrincipalPotential
end TruthMines.Results.KerrDeSitterUniqueness.TypeD
