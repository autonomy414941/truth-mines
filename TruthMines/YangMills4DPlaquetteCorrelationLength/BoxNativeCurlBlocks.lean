module

public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxCoordinateCurlGram
public import TruthMines.YangMills4DPlaquetteCorrelationLength.BoxNativeScalarSpectrum

/-!
# Plane blocks of the actual open-box Wilson coboundary
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DPlaquetteCorrelationLength

open TruthMines.Core.LinearAlgebra.DiscreteHodge
open Matrix
open scoped Matrix BigOperators

/-- The existing strict orientation convention for open-box plaquettes. -/
abbrev BoxCoordinatePlane := {ij : Fin 4 × Fin 4 // ij.1 < ij.2}

/-- Native curl from an edge component to a single plane. -/
noncomputable def boxNativeCurlBlock (m : Fin 4 → ℕ) (p : BoxCoordinatePlane) (a : Fin 4) :
    Matrix (BoxSite (boxCellSide m {p.1.1, p.1.2})) (BoxSite (boxCellSide m {a})) ℝ :=
  (boxNativeCurlMatrix m).submatrix
    (fun x => (boxPlaquetteCoordinates m).symm ⟨p, x⟩) (fun y => (boxLinkCoordinates m).symm ⟨a, y⟩)

private noncomputable def boxLinkDelta (m : Fin 4 → ℕ) (a : Fin 4)
    (y : BoxSite (boxCellSide m {a})) : BoxLink m → ℝ :=
  Pi.single ((boxLinkCoordinates m).symm ⟨a, y⟩) 1

private theorem boxLinkComponent_delta_same {m : Fin 4 → ℕ} {a : Fin 4}
    (y : BoxSite (boxCellSide m {a})) :
    boxLinkComponent (boxLinkDelta m a y) a = Pi.single y 1 := by
  classical
  funext x
  simp only [boxLinkComponent, boxLinkDelta, Pi.single_apply, (boxLinkCoordinates m).symm.injective.eq_iff, Sigma.mk.inj_iff]
  simp

private theorem boxLinkComponent_delta_ne {m : Fin 4 → ℕ} {a b : Fin 4}
    (hab : b ≠ a) (y : BoxSite (boxCellSide m {a})) :
    boxLinkComponent (boxLinkDelta m a y) b = 0 := by
  classical
  funext x
  simp only [boxLinkComponent, boxLinkDelta, Pi.single_apply, (boxLinkCoordinates m).symm.injective.eq_iff, Sigma.mk.inj_iff,
    hab, false_and, ite_false, Pi.zero_apply]

private theorem boxNativeCurlBlock_apply {m : Fin 4 → ℕ} (p : BoxCoordinatePlane) (a : Fin 4)
    (x : BoxSite (boxCellSide m {p.1.1, p.1.2})) (y : BoxSite (boxCellSide m {a})) :
    boxNativeCurlBlock m p a x y =
      (rectangleTensor (boxDirectionalFactor m {p.1.2} p.1.1) *ᵥ
        boxLinkComponent (boxLinkDelta m a y) p.1.2) x -
      (rectangleTensor (boxDirectionalFactor m {p.1.1} p.1.2) *ᵥ
        boxLinkComponent (boxLinkDelta m a y) p.1.1) (boxPlaneSwap m p.1.1 p.1.2 x) := by
  classical
  let P := (boxPlaquetteCoordinates m).symm ⟨p, x⟩
  have hCoord : (boxPlaquetteCoordinates m P).2 = x :=
    funext fun _ => Fin.ext rfl
  have hSwap : boxPlaquetteCoordinatesSwap P = boxPlaneSwap m p.1.1 p.1.2 x :=
    funext fun _ => Fin.ext rfl
  have h := boxPlaquetteDifferential_eq_tensor (boxLinkDelta m a y) P
  change boxPlaquetteDifferential m (boxLinkDelta m a y) P =
      (rectangleTensor (boxDirectionalFactor m {p.1.2} p.1.1) *ᵥ
        boxLinkComponent (boxLinkDelta m a y) p.1.2) (boxPlaquetteCoordinates m P).2 -
      (rectangleTensor (boxDirectionalFactor m {p.1.1} p.1.2) *ᵥ
        boxLinkComponent (boxLinkDelta m a y) p.1.1) (boxPlaquetteCoordinatesSwap P) at h
  rw [boxNativeCurlBlock, Matrix.submatrix_apply, boxNativeCurlMatrix, LinearMap.toMatrix'_apply]
  change boxPlaquetteDifferential m (boxLinkDelta m a y) P = _
  rw [h, hCoord, hSwap]

/-- The lower direction in the native plane orientation contributes negative incidence. -/
theorem boxNativeCurlBlock_first (m : Fin 4 → ℕ) (p : BoxCoordinatePlane) :
    boxNativeCurlBlock m p p.1.1 = -(boxPlaneFirst m p.1.1 p.1.2) := by
  ext x y
  rw [boxNativeCurlBlock_apply, boxLinkComponent_delta_ne (ne_of_lt p.2).symm,
    boxLinkComponent_delta_same, Matrix.mulVec_zero, Pi.zero_apply, zero_sub,
    boxPlaneFirst_submatrix, Matrix.neg_apply, Matrix.submatrix_apply]
  simp

/-- The upper direction in the native plane orientation contributes positive incidence. -/
theorem boxNativeCurlBlock_second (m : Fin 4 → ℕ) (p : BoxCoordinatePlane) :
    boxNativeCurlBlock m p p.1.2 = rectangleTensor (boxDirectionalFactor m {p.1.2} p.1.1) := by
  ext x y
  rw [boxNativeCurlBlock_apply, boxLinkComponent_delta_ne (ne_of_lt p.2),
    boxLinkComponent_delta_same, Matrix.mulVec_zero, Pi.zero_apply, sub_zero]
  simp

/-- A native plaquette has no contribution from other edge orientations. -/
theorem boxNativeCurlBlock_none (m : Fin 4 → ℕ) (p : BoxCoordinatePlane) {a : Fin 4}
    (h₁ : p.1.1 ≠ a) (h₂ : p.1.2 ≠ a) : boxNativeCurlBlock m p a = 0 := by
  ext x y
  rw [boxNativeCurlBlock_apply, boxLinkComponent_delta_ne h₁, boxLinkComponent_delta_ne h₂]
  simp

end TruthMines.YangMills4DPlaquetteCorrelationLength
