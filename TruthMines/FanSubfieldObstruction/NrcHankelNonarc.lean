import TruthMines.FanSubfieldObstruction.NrcHeightInterpolation
import TruthMines.FanSubfieldObstruction.NrcHeightSyndrome

/-!
# Invertible Hankel syndromes with a mixed kernel off the arc locus

Place nonzero heights on three distinct finite nodes and zero on the other
seven labels. The Hankel matrix is a weighted Vandermonde Gram matrix. The
indicator of five-subsets of the seven flat labels lies in the mixed kernel:
each supported face has three extensions and all have the same pivot slope.

Thus an unlocalized polynomial left inverse with a power of the Hankel
determinant on its diagonal cannot certify rank on the admissible locus.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix GlynnBoundary TruthMines.ArcMatrixKernelRigidity

variable {K : Type*} [Field K]

private def slot (j : Fin 3) : Fin 10 := ⟨j.val,by omega⟩

/-- Put three freely chosen weights at the affine nodes zero, one and minus one. -/
def threeNodeHeight (w : Fin 3 → K) (i : Fin 10) : K :=
  ∑ j, if slot j = i then w j else 0

private theorem flat (w : Fin 3 → K) {i : Fin 10} (hi : 3 ≤ i.val) : threeNodeHeight w i = 0 := by
  apply sum_eq_zero
  intro j _
  have hn : slot j ≠ i := by
    intro e
    have := congrArg Fin.val e
    dsimp only [slot] at this
    omega
  simp [hn]

private def V : Matrix (Fin 3) (Fin 3) F9 := fun a j => base (slot a) ⟨j.val,by omega⟩

private theorem vv : ∀ a j k : Fin 3,
    base (slot a) ⟨j.val+k.val,by omega⟩ = V a j * V a k := by decide +kernel

private theorem hankel_three (φ : F9 →+* K) (w : Fin 3 → K) :
    hankel φ (threeNodeHeight w) = (V.map φ)ᵀ * Matrix.diagonal w * V.map φ := by
  ext j k
  change (∑ i, φ (base i ⟨j.val+k.val,by omega⟩) * threeNodeHeight w i) = _
  simp only [threeNodeHeight, mul_sum]
  rw [sum_comm, Matrix.mul_apply]
  simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,↓reduceIte,vv,map_mul,
    Matrix.mul_diagonal,Matrix.transpose_apply,Matrix.map_apply]
  exact sum_congr rfl fun a _ => by ring

private def supported (d : Fin 252) : F9 :=
  if ∀ j, 3 ≤ (label d j).val then 1 else 0

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private theorem zero_boundary : ∀ s : Fin 210, (∑ j, supported (extn s j)) = 0 := by decide +kernel
private theorem nonzero_row : ∃ d : Fin 252, supported d ≠ 0 := by decide +kernel

private noncomputable def sevenWeight (φ : F9 →+* K) (C : Finset (Fin 11)) : K :=
  if h : C.card = 5 ∧ 0 ∉ C then φ (supported (row.symm ⟨C,h⟩)) else 0

private theorem at_row (φ : F9 →+* K) (d : Fin 252) :
    sevenWeight φ (row d).val = φ (supported d) := by simp [sevenWeight,(row d).property]

private theorem constant_slope (φ : F9 →+* K) (w : Fin 3 → K) (d : Fin 252) (p : Fin 10) :
    φ (supported d) * (threeNodeHeight w p -
      ∑ i, φ (weights d p i) * threeNodeHeight w (label d i)) =
      φ (supported d) * threeNodeHeight w p := by
  by_cases hd : ∀ j, 3 ≤ (label d j).val
  · simp [fun j => flat w (hd j)]
  · simp [supported,hd]

private theorem belongs (φ : F9 →+* K) (w : Fin 3 → K) :
    InHeightPencil (normalLift φ (threeNodeHeight w)) 0 pivot (sevenWeight φ) := by
  intro S hS hz
  obtain ⟨s,hs⟩ := face.surjective (⟨S,hS,hz⟩ : GlynnFace)
  have hface : (face s).val = S := congrArg Subtype.val hs
  subst S
  have sum0 : (∑ j, φ (supported (extn s j))) = 0 := by rw [← map_sum,zero_boundary,map_zero]
  constructor
  · change (∑ i ∈ glynnExtensions (face s), sevenWeight φ (insert i (face s).val)) = 0
    rw [extension_sum]
    simpa only [at_row] using sum0
  · let v := normalLift φ (threeNodeHeight w)
    let g (C : Finset (Fin 11)) := sevenWeight φ C * (detRow v (pivot (face s).val) C / detRow v 0 C)
    change (∑ i ∈ glynnExtensions (face s), g (insert i (face s).val)) = 0
    rw [extension_sum]
    simp only [g,v,at_row,pivot_face,height_slope_eq,constant_slope,← sum_mul,sum0,zero_mul]

/-- An invertible syndrome Hankel matrix can coexist with a nonzero mixed
kernel on the complement of the arc locus, over every extension. -/
theorem three_node_obstruction (φ : F9 →+* K) (w : Fin 3 → K) (hw : ∀ j, w j ≠ 0) :
    (hankel φ (threeNodeHeight w)).det ≠ 0 ∧ ¬ IsArc (normalLift φ (threeNodeHeight w)) ∧
    ∃ x, InHeightPencil (normalLift φ (threeNodeHeight w)) 0 pivot x ∧
      ∃ C, C.card = 5 ∧ 0 ∉ C ∧ x C ≠ 0 := by
  have hv : (V.map φ).det ≠ 0 := (RingHom.map_det φ V) ▸
    (map_ne_zero φ).mpr (show V.det ≠ 0 by decide +kernel)
  refine ⟨?_,?_,sevenWeight φ,belongs φ w,?_⟩
  · rw [hankel_three,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal]
    exact mul_ne_zero (mul_ne_zero hv (prod_ne_zero_iff.mpr fun j _ => hw j)) hv
  · intro ha
    let idx (i : Fin 6) : Fin 10 := ⟨i.val+3,by omega⟩
    have hi : Function.Injective idx := by
      intro i j h
      have := congrArg Fin.val h
      exact Fin.ext (by dsimp only [idx] at this; omega)
    apply ha _ ((Fin.succ_injective 10).comp hi)
    apply Matrix.det_eq_zero_of_column_eq_zero (0 : Fin 6)
    intro i
    change threeNodeHeight w (idx i) = 0
    exact flat w (by dsimp only [idx]; omega)
  · obtain ⟨d,hd⟩ := nonzero_row
    exact ⟨(row d).val,(row d).property.1,(row d).property.2,by rw [at_row]; exact (map_ne_zero φ).mpr hd⟩

end TruthMines.FanSubfieldObstruction.NrcSecant
