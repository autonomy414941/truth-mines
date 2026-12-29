/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.CubeNativeQuaternion
public import TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo.CubeRelativeConjugators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Native face representatives and exact Walsh cancellation

The reference face vectors and scalar defects below come from literal
SU(2) face representatives of the verified normalized twelve-link cube.
The cancellation is between the quadratic and odd corrections in these
common reference frames. The separately quantified relative-conjugator
errors are not asserted to vanish.
-/

@[expose] public noncomputable section
open Finset Matrix TruthMines.Core.MeasureTheory.GaugeTheory TruthMines.Results.YangMills4DStationaryGap
open scoped Matrix BigOperators

namespace TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo

def referencePairFace (P : Fin 5 → SUN 2) (i : Fin 3) (side : Bool) : SUN 2 :=
  relativeBaseFace P ⟨2*i.val+(if side then 1 else 0),by have hi:=i.isLt; split <;> omega⟩

def referenceMid (P : Fin 5 → SUN 2) (i : Fin 3) : ColorVector :=
  (1/2:ℝ) • (nativeCubeImag (referencePairFace P i false)+nativeCubeImag (referencePairFace P i true))

def referenceDifference (P : Fin 5 → SUN 2) (i : Fin 3) : ColorVector :=
  (1/2:ℝ) • (nativeCubeImag (referencePairFace P i false)-nativeCubeImag (referencePairFace P i true))

def referenceScalarMid (P : Fin 5 → SUN 2) (i : Fin 3) : ℝ :=
  (nativeCubeScalarDefect (referencePairFace P i false)+nativeCubeScalarDefect (referencePairFace P i true))/2

def referenceScalarDifference (P : Fin 5 → SUN 2) (i : Fin 3) : ℝ :=
  (nativeCubeScalarDefect (referencePairFace P i false)-nativeCubeScalarDefect (referencePairFace P i true))/2

private theorem reference_faceA (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeImag (orientedRelativeFace P v false 0) =
      faceA v (referenceMid P) (referenceDifference P) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> ext j <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceMid,referenceDifference,faceA,eps,nativeCubeImag] <;> ring

private theorem reference_scalarA (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeScalarDefect (orientedRelativeFace P v false 0) =
      referenceScalarMid P 0-eps v.1*referenceScalarDifference P 0 := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceScalarMid,referenceScalarDifference,eps,nativeCubeScalarDefect] <;> ring

private theorem reference_faceAp (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeImag (orientedRelativeFace P v true 0) =
      faceAp v (referenceMid P) (referenceDifference P) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> ext j <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceMid,referenceDifference,faceAp,eps,nativeCubeImag] <;> ring

private theorem reference_scalarAp (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeScalarDefect (orientedRelativeFace P v true 0) =
      referenceScalarMid P 0+eps v.1*referenceScalarDifference P 0 := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceScalarMid,referenceScalarDifference,eps,nativeCubeScalarDefect] <;> ring

private theorem reference_faceB (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeImag (orientedRelativeFace P v false 1) =
      faceB v (referenceMid P) (referenceDifference P) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> ext j <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceMid,referenceDifference,faceB,eps,nativeCubeImag] <;> ring

private theorem reference_scalarB (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeScalarDefect (orientedRelativeFace P v false 1) =
      referenceScalarMid P 1-eps v.2.1*referenceScalarDifference P 1 := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceScalarMid,referenceScalarDifference,eps,nativeCubeScalarDefect] <;> ring

private theorem reference_faceBp (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeImag (orientedRelativeFace P v true 1) =
      faceBp v (referenceMid P) (referenceDifference P) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> ext j <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceMid,referenceDifference,faceBp,eps,nativeCubeImag] <;> ring

private theorem reference_scalarBp (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeScalarDefect (orientedRelativeFace P v true 1) =
      referenceScalarMid P 1+eps v.2.1*referenceScalarDifference P 1 := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceScalarMid,referenceScalarDifference,eps,nativeCubeScalarDefect] <;> ring

private theorem reference_faceC (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeImag (orientedRelativeFace P v false 2) =
      faceC v (referenceMid P) (referenceDifference P) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> ext j <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceMid,referenceDifference,faceC,eps,nativeCubeImag]
  all_goals
    try rw [show (P 2)⁻¹*((P 0)⁻¹*(P 3*((P 4)⁻¹*P 1)))=
      ((P 1)⁻¹*P 4*(P 3)⁻¹*P 0*P 2)⁻¹ by group,su2Im_inv]
    ring

private theorem reference_scalarC (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeScalarDefect (orientedRelativeFace P v false 2) =
      referenceScalarMid P 2-eps v.2.2*referenceScalarDifference P 2 := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceScalarMid,referenceScalarDifference,eps,nativeCubeScalarDefect]
  all_goals
    try rw [show (P 2)⁻¹*((P 0)⁻¹*(P 3*((P 4)⁻¹*P 1)))=
      ((P 1)⁻¹*P 4*(P 3)⁻¹*P 0*P 2)⁻¹ by group,su2Re_inv]
    ring

private theorem reference_faceCp (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeImag (orientedRelativeFace P v true 2) =
      faceCp v (referenceMid P) (referenceDifference P) := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> ext j <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceMid,referenceDifference,faceCp,eps,nativeCubeImag]
  all_goals
    try rw [show (P 2)⁻¹*((P 0)⁻¹*(P 3*((P 4)⁻¹*P 1)))=
      ((P 1)⁻¹*P 4*(P 3)⁻¹*P 0*P 2)⁻¹ by group,su2Im_inv]
    ring

private theorem reference_scalarCp (P : Fin 5 → SUN 2) (v : CubeVertex) :
    nativeCubeScalarDefect (orientedRelativeFace P v true 2) =
      referenceScalarMid P 2+eps v.2.2*referenceScalarDifference P 2 := by
  rcases v with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;>
    simp [orientedRelativeFace,relativeBaseFace,baseFaceIndex,faceOrientation,vertexBit,
      referencePairFace,referenceScalarMid,referenceScalarDifference,eps,nativeCubeScalarDefect]
  all_goals
    try rw [show (P 2)⁻¹*((P 0)⁻¹*(P 3*((P 4)⁻¹*P 1)))=
      ((P 1)⁻¹*P 4*(P 3)⁻¹*P 0*P 2)⁻¹ by group,su2Re_inv]
    ring

def referenceCubeQuadratic (P : Fin 5 → SUN 2) (v : CubeVertex) : ColorVector :=
  nativeTripleQuadratic (orientedRelativeFace P v false 2) (orientedRelativeFace P v true 1)
    (orientedRelativeFace P v false 0) -
  nativeTripleQuadratic (orientedRelativeFace P v true 0) (orientedRelativeFace P v false 1)
    (orientedRelativeFace P v true 2)

def referenceCubeGamma (P : Fin 5 → SUN 2) (v : CubeVertex) : ColorVector :=
  nativeTripleGamma (orientedRelativeFace P v false 2) (orientedRelativeFace P v true 1)
    (orientedRelativeFace P v false 0) -
  nativeTripleGamma (orientedRelativeFace P v true 0) (orientedRelativeFace P v false 1)
    (orientedRelativeFace P v true 2)

theorem reference_cube_quadratic_eq (P : Fin 5 → SUN 2) (v : CubeVertex) :
    referenceCubeQuadratic P v = cubeBeta2 v (referenceMid P) (referenceDifference P) := by
  simp only [referenceCubeQuadratic,nativeTripleQuadratic,cubeBeta2,reference_faceA,reference_faceAp,
    reference_faceB,reference_faceBp,reference_faceC,reference_faceCp]

theorem reference_cube_gamma_eq (P : Fin 5 → SUN 2) (v : CubeVertex) :
    referenceCubeGamma P v = cubeGamma v (referenceMid P) (referenceDifference P)
      (referenceScalarMid P) (referenceScalarDifference P) := by
  simp only [referenceCubeGamma,nativeTripleGamma,cubeGamma,cosLoss,
    reference_faceA,reference_faceAp,reference_faceB,reference_faceBp,reference_faceC,reference_faceCp,
    reference_scalarA,reference_scalarAp,reference_scalarB,reference_scalarBp,reference_scalarC,reference_scalarCp]
  abel

/-- True six face representatives of any normalized SU(2) cube
satisfy the exact even-odd cancellation. In applying this identity to
the original gauge field one must still account for the relative
conjugator and scalar-cross remainders. -/
theorem native_reference_walsh_orthogonal (P : Fin 5 → SUN 2) :
    (∑ v : CubeVertex,dotProduct (referenceCubeQuadratic P v) (referenceCubeGamma P v))=0 := by
  simp_rw [reference_cube_quadratic_eq,reference_cube_gamma_eq]
  exact cube_gamma_even_orthogonal _ _ _ _

end TruthMines.Results.YangMills4DStationaryInstantonAndGap.Support.GearTwo
