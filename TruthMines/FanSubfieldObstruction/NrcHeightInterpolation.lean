import TruthMines.FanSubfieldObstruction.NrcSecantInterpolation

/-! Five-point interpolation gives the geometric determinant ratio for every height,
including heights for which the lift fails the arc condition. -/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix TruthMines.ArcMatrixKernelRigidity GlynnBoundary

variable {K : Type*} [Field K]

/-- Lift the complete quartic NRC, including its point at infinity, by an arbitrary height. -/
def normalLift (φ : F9 →+* K) (h : Fin 10 → K) : Fin 11 → Fin 6 → K :=
  Fin.cons (Pi.single 0 1) (fun u => Fin.cons (h u) (fun j => φ (base u j)))

def heightBasis (φ : F9 →+* K) (h : Fin 10 → K) (d : Fin 252) : Matrix (Fin 6) (Fin 6) K :=
  Matrix.of (Fin.cons (normalLift φ h 0) (fun i => normalLift φ h (label d i).succ))

theorem height_center_eq (φ : F9 →+* K) (h : Fin 10 → K) (d : Fin 252) :
    detRow (normalLift φ h) 0 (row d).val = (heightBasis φ h d).det := by
  simp [detRow, (row d).property.1, ordered_label, heightBasis]

theorem height_center_det_ne (φ : F9 →+* K) (h : Fin 10 → K) (d : Fin 252) :
    detRow (normalLift φ h) 0 (row d).val ≠ 0 := by
  have hm : (heightBasis φ h d).submatrix Fin.succ Fin.succ = (minor d).map φ := by
    ext i j
    simp [heightBasis, normalLift, minor, point_eq]
  rw [height_center_eq, Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.succAbove_zero, hm]
  simp [heightBasis, normalLift]
  exact (RingHom.map_det φ (minor d)) ▸ (map_ne_zero φ).mpr (Matrix.det_ne_zero_of_left_inverse (inverse_ok d))

theorem height_coordinates (φ : F9 →+* K) (h : Fin 10 → K) (d : Fin 252) (p : Fin 10) :
    (∑ k : Fin 6, (Fin.cons (h p - ∑ i : Fin 5, φ (weights d p i) * h (label d i))
      (fun i => φ (weights d p i)) : Fin 6 → K) k • heightBasis φ h d k) = normalLift φ h p.succ := by
  funext j
  cases j using Fin.cases with
  | zero =>
    rw [Fin.sum_univ_succ]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    change (h p - _) * 1 + _ = h p
    simp [heightBasis,normalLift]
  | succ j =>
    have hw := congrArg φ (weights_ok d p j)
    simpa [Fin.sum_univ_succ, Finset.sum_apply, heightBasis, normalLift, point_eq] using hw

theorem height_slope_eq (φ : F9 →+* K) (h : Fin 10 → K) (d : Fin 252) (p : Fin 10) :
    detRow (normalLift φ h) p.succ (row d).val / detRow (normalLift φ h) 0 (row d).val =
      h p - ∑ i : Fin 5, φ (weights d p i) * h (label d i) := by
  let A := heightBasis φ h d
  let c : Fin 6 → K := Fin.cons (h p - ∑ i : Fin 5, φ (weights d p i) * h (label d i))
    (fun i => φ (weights d p i))
  have hvec : (∑ k : Fin 6, c k • A k) = normalLift φ h p.succ := height_coordinates φ h d p
  have he : Matrix.of (Fin.cons (normalLift φ h p.succ)
      (fun i => normalLift φ h (label d i).succ)) = A.updateRow 0 (normalLift φ h p.succ) := by
    ext i j
    cases i using Fin.cases <;> simp [A, heightBasis, Matrix.updateRow, Function.update]
  rw [div_eq_iff (height_center_det_ne φ h d), height_center_eq]
  rw [show detRow (normalLift φ h) p.succ (row d).val =
      (Matrix.of (Fin.cons (normalLift φ h p.succ) (fun j => normalLift φ h (label d j).succ))).det by
    simp [detRow, (row d).property.1, ordered_label], he, ← hvec, Matrix.det_updateRow_sum]
  rfl

end TruthMines.FanSubfieldObstruction.NrcSecant
