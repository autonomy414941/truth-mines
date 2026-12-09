import TruthMines.FanSubfieldObstruction.GlynnIncidenceCoordinates
import TruthMines.FanSubfieldObstruction.GlynnMinorData

/-!
# Five-point interpolation for the mixed Glynn equations

The slope of a lifted minor is the difference between the pivot height and
the value predicted by interpolation on the five row labels. The same
interpolant works over every extension of the nine-element field.
-/

namespace TruthMines.FanSubfieldObstruction.GlynnBoundary

open Finset Matrix TruthMines.ArcMatrixKernelRigidity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def label (d : Fin 252) (j : Fin 5) : Fin 10 :=
  Fin.ofNat 10 (GlynnMinorData.label (5*d.val+j.val))

def pivotLabel (s : Fin 210) : Fin 10 := Fin.ofNat 10 (GlynnMinorData.pivot s.val)

private def point (u : Fin 10) (j : Fin 5) : F9 :=
  fin9ToF9 (Fin.ofNat 9 (GlynnMinorData.point (5*u.val+j.val)))

private theorem point_eq_at : ∀ u j, point u j = glynnTen u j := by decide +kernel

private theorem point_eq (u : Fin 10) : point u = glynnTen u :=
  funext (point_eq_at u)

private theorem inside : ∀ d j, (label d j).succ ∈ (row d).val := by decide +kernel
private theorem sorted : ∀ d, StrictMono (label d) := by decide +kernel
theorem pivotLabel_outside : ∀ s, (pivotLabel s).succ ∉ (face s).val := by decide +kernel

theorem ordered_label (d : Fin 252) (j : Fin 5) :
    (row d).val.orderEmbOfFin (row d).property.1 j = (label d j).succ := by
  have hr : univ.image (fun i => (label d i).succ) = (row d).val := by
    apply eq_of_subset_of_card_le
    · intro i hi
      obtain ⟨k,_,rfl⟩ := mem_image.mp hi
      exact inside d k
    · have hinj : Function.Injective (fun i => (label d i).succ) :=
        (Fin.succ_injective 10).comp (sorted d).injective
      rw [card_image_of_injective _ hinj,
        card_univ, Fintype.card_fin, (row d).property.1]
  have he : ((row d).val.orderEmbOfFin (row d).property.1 : Fin 5 → Fin 11) =
      fun i => (label d i).succ := by
    apply strictMono_eq_of_range_eq ((row d).val.orderEmbOfFin _).strictMono
      (Fin.strictMono_succ.comp (sorted d))
    intro x
    change x ∈ Set.range ((row d).val.orderEmbOfFin (row d).property.1) ↔ _
    rw [Finset.range_orderEmbOfFin]
    change x ∈ (row d).val ↔ ∃ i, (label d i).succ = x
    rw [← hr]
    simp
  exact congrFun he j

def interpolationInverse (d : Fin 252) : Matrix (Fin 5) (Fin 5) F9 :=
  fun i j => fin9ToF9 (Fin.ofNat 9 (GlynnMinorData.inverse (25*d.val+5*i.val+j.val)))

private def base (d : Fin 252) : Matrix (Fin 5) (Fin 5) F9 := fun j => point (label d j)

private def invBaseEntry (d : Fin 252) (i j : Fin 5) : F9 :=
  interpolationInverse d i 0 * base d 0 j +
  interpolationInverse d i 1 * base d 1 j +
  interpolationInverse d i 2 * base d 2 j +
  interpolationInverse d i 3 * base d 3 j +
  interpolationInverse d i 4 * base d 4 j

private theorem invBaseEntry_ok_0 : ∀ (d : Fin 252) (j : Fin 5),
    invBaseEntry d 0 j = (if (0 : Fin 5) = j then 1 else 0) := by decide +kernel
private theorem invBaseEntry_ok_1 : ∀ (d : Fin 252) (j : Fin 5),
    invBaseEntry d 1 j = (if (1 : Fin 5) = j then 1 else 0) := by decide +kernel
private theorem invBaseEntry_ok_2 : ∀ (d : Fin 252) (j : Fin 5),
    invBaseEntry d 2 j = (if (2 : Fin 5) = j then 1 else 0) := by decide +kernel
private theorem invBaseEntry_ok_3 : ∀ (d : Fin 252) (j : Fin 5),
    invBaseEntry d 3 j = (if (3 : Fin 5) = j then 1 else 0) := by decide +kernel
private theorem invBaseEntry_ok_4 : ∀ (d : Fin 252) (j : Fin 5),
    invBaseEntry d 4 j = (if (4 : Fin 5) = j then 1 else 0) := by decide +kernel

private theorem inverse_base (d : Fin 252) : interpolationInverse d * base d = 1 := by
  apply Matrix.ext
  intro i j
  rw [Matrix.mul_apply, Fin.sum_univ_five, Matrix.one_apply]
  fin_cases i
  · exact invBaseEntry_ok_0 d j
  · exact invBaseEntry_ok_1 d j
  · exact invBaseEntry_ok_2 d j
  · exact invBaseEntry_ok_3 d j
  · exact invBaseEntry_ok_4 d j

/-- The coefficient vector expresses a test point in the basis of a five-set. -/
def interpolationWeights (d : Fin 252) (u : Fin 10) : Fin 5 → F9 :=
  vecMul (point u) (interpolationInverse d)

theorem weights_evaluate (d : Fin 252) (u : Fin 10) (j : Fin 5) :
    ∑ i, interpolationWeights d u i * glynnTen (label d i) j = glynnTen u j := by
  have he : vecMul (interpolationWeights d u) (base d) = point u := by
    rw [interpolationWeights, vecMul_vecMul, inverse_base, vecMul_one]
  simpa [vecMul, dotProduct, base, point_eq] using congrFun he j

variable {L : Type*} [Field L]

/-- Value of a height residual using only five-point interpolation. -/
def residualHeight (φ : F9 →+* L) (d : Fin 252) (u : Fin 10) (h : Fin 10 → L) :=
  h u - ∑ i, φ (interpolationWeights d u i) * h (label d i)

private def centered (φ : F9 →+* L) (h : Fin 10 → L) (d : Fin 252) :
    Matrix (Fin 6) (Fin 6) L :=
  Matrix.of (Fin.cons (glynnLift φ h 0) (fun j => glynnLift φ h (label d j).succ))

private theorem center_eq (φ : F9 →+* L) (h : Fin 10 → L) (d : Fin 252) :
    detRow (glynnLift φ h) 0 (row d).val = (centered φ h d).det := by
  simp [detRow, (row d).property.1, ordered_label, centered]

private theorem center_ne (φ : F9 →+* L) (h : Fin 10 → L) (d : Fin 252) :
    (centered φ h d).det ≠ 0 := by
  have hm : (centered φ h d).submatrix Fin.succ Fin.succ = (base d).map φ := by
    apply Matrix.ext
    intro i j
    simp [centered, glynnLift, base, point_eq]
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp only [Fin.succAbove_zero, hm]
  simp [centered, glynnLift]
  exact (RingHom.map_det φ (base d)) ▸ (map_ne_zero φ).mpr (Matrix.det_ne_zero_of_left_inverse (inverse_base d))

/-- Ordered labels for a six-point minor with a distinguished first row. -/
def minorLabels (u : Fin 11) (d : Fin 252) : Fin 6 → Fin 11 :=
  Fin.cons u (fun j => (label d j).succ)

theorem sampled_det (v : Fin 11 → Fin 6 → L) (u : Fin 11) (d : Fin 252) :
    (Matrix.of (fun i => v (minorLabels u d i))).det = detRow v u (row d).val := by
  simp only [detRow, dite_eq_left (row d).property.1]
  congr 1
  apply Matrix.ext
  intro i j
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change v (label d i).succ j = v ((row d).val.orderEmbOfFin _ i) j
    rw [ordered_label]

theorem center_det_ne (φ : F9 →+* L) (h : Fin 10 → L) (d : Fin 252) :
    detRow (glynnLift φ h) 0 (row d).val ≠ 0 := by
  rw [center_eq]
  exact center_ne φ h d

/-- For every row, height and test point, the normalized geometric minor is
the interpolation residual. No arc condition on the lifted heights is needed. -/
theorem minor_ratio_eq_residual (φ : F9 →+* L) (h : Fin 10 → L) (d : Fin 252) (u : Fin 10) :
    detRow (glynnLift φ h) u.succ (row d).val / detRow (glynnLift φ h) 0 (row d).val =
      residualHeight φ d u h := by
  let A := centered φ h d
  let c : Fin 6 → L := Fin.cons (residualHeight φ d u h) (fun i => φ (interpolationWeights d u i))
  have hvec : (∑ k : Fin 6, c k • A k) = glynnLift φ h u.succ := by
    funext j
    cases j using Fin.cases with
    | zero =>
      simp [Fin.sum_univ_succ, Finset.sum_apply, A, c, centered, residualHeight, glynnLift]
    | succ j =>
      have hw := congrArg φ (weights_evaluate d u j)
      simpa [Fin.sum_univ_succ, Finset.sum_apply, A, c, centered, glynnLift] using hw
  have he : Matrix.of (Fin.cons (glynnLift φ h u.succ)
      (fun j => glynnLift φ h (label d j).succ)) = A.updateRow 0 (glynnLift φ h u.succ) := by
    apply Matrix.ext
    intro i j
    cases i using Fin.cases <;> simp [A,centered,Matrix.updateRow, Function.update]
  rw [center_eq, div_eq_iff (center_ne φ h d)]
  rw [show detRow (glynnLift φ h) u.succ (row d).val =
      (Matrix.of (Fin.cons (glynnLift φ h u.succ) (fun j => glynnLift φ h (label d j).succ))).det by
    simp [detRow, (row d).property.1, ordered_label], he, ← hvec, Matrix.det_updateRow_sum]
  rfl

end TruthMines.FanSubfieldObstruction.GlynnBoundary
