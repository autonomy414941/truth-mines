import TruthMines.FanSubfieldObstruction.NrcTangentChart

/-!
# Parameter-independent mixed kernel on the rational-tangent model line

Because the nine affine points together with the projection center form a
ten-point normal rational quintic over `GF(9)`, the mixed height pencil on
the infinity tangent line admits a constant nonzero base-field null vector
supported strictly on five-sets avoiding infinity.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset GlynnBoundary TruthMines.ArcMatrixKernelRigidity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Base-field punctured row weights of the constant mixed kernel on `tangentLift`. -/
def tangentCoeff (d : Fin 252) : F9 :=
  fin9ToF9 (Fin.ofNat 9 (TangentData.mixedCoeff d.val))

theorem tangentCoeff_pivot : tangentCoeff 177 = 1 := by decide

theorem tangentCoeff_vanish_infinity : ∀ d : Fin 252,
    (10 : Fin 11) ∈ (row d).val → tangentCoeff d = 0 := by decide +kernel

private theorem tangent_boundary_zero : ∀ s : Fin 210,
    (∑ j, tangentCoeff (extn s j)) = 0 := by decide +kernel

private theorem tangent_mixed_constant : ∀ s : Fin 210,
    (∑ j, tangentCoeff (extn s j) * tangentSlope (extn s j) (pivotLabel s) false) = 0 := by
  decide +kernel

private theorem tangent_mixed_linear : ∀ s : Fin 210,
    (∑ j, tangentCoeff (extn s j) * tangentSlope (extn s j) (pivotLabel s) true) = 0 := by
  decide +kernel

variable {K : Type*} [Field K]

/-- Scalar-extended row weights of the constant mixed kernel. -/
def tangentMixedWeight (φ : F9 →+* K) (d : Fin 252) : K :=
  φ (tangentCoeff d)

/-- Five-set coordinates of the constant mixed kernel, extended by zero outside punctured five-sets. -/
noncomputable def tangentMixedVector (φ : F9 →+* K) (C : Finset (Fin 11)) : K :=
  if h : C.card = 5 ∧ 0 ∉ C then tangentMixedWeight φ (row.symm ⟨C, h⟩) else 0

@[simp] theorem tangentMixedVector_row (φ : F9 →+* K) (d : Fin 252) :
    tangentMixedVector φ (row d).val = tangentMixedWeight φ d := by
  simp [tangentMixedVector, (row d).property]

theorem tangentMixedVector_pivot (φ : F9 →+* K) :
    tangentMixedVector φ (row 177).val = 1 := by
  simp [tangentMixedWeight, tangentCoeff_pivot]

theorem tangentMixedVector_vanish_infinity (φ : F9 →+* K) {C : Finset (Fin 11)}
    (h10 : (10 : Fin 11) ∈ C) : tangentMixedVector φ C = 0 := by
  by_cases h : C.card = 5 ∧ 0 ∉ C
  · let d := row.symm ⟨C, h⟩
    have hd : (10 : Fin 11) ∈ (row d).val := by
      simpa [d] using h10
    simp [tangentMixedVector, h, tangentMixedWeight, d, tangentCoeff_vanish_infinity d hd]
  · simp [tangentMixedVector, h]

theorem tangentMixedVector_mem (φ : F9 →+* K) (t : K) :
    InHeightPencil (tangentLift φ t) 0 pivot (tangentMixedVector φ) := by
  classical
  intro S hs hz
  obtain ⟨s, he⟩ := face.surjective (⟨S, hs, hz⟩ : GlynnFace)
  have hS : (face s).val = S := congrArg Subtype.val he
  subst S
  constructor
  · change (∑ i ∈ glynnExtensions (face s), tangentMixedVector φ (insert i (face s).val)) = 0
    rw [extension_sum]
    simpa only [tangentMixedVector_row, tangentMixedWeight, ← map_sum, map_zero] using
      congrArg φ (tangent_boundary_zero s)
  · let g (C : Finset (Fin 11)) := tangentMixedVector φ C *
        (detRow (tangentLift φ t) (pivot (face s).val) C / detRow (tangentLift φ t) 0 C)
    change (∑ i ∈ glynnExtensions (face s), g (insert i (face s).val)) = 0
    rw [extension_sum]
    simp only [g, tangentMixedVector_row, tangentMixedWeight, pivot_face, tangent_slope_eq]
    calc
      (∑ j : Fin 6, φ (tangentCoeff (extn s j)) *
          (φ (tangentSlope (extn s j) (pivotLabel s) false) +
            t * φ (tangentSlope (extn s j) (pivotLabel s) true)))
        = φ (∑ j : Fin 6, tangentCoeff (extn s j) *
              tangentSlope (extn s j) (pivotLabel s) false) +
          t * φ (∑ j : Fin 6, tangentCoeff (extn s j) *
              tangentSlope (extn s j) (pivotLabel s) true) := by
          simp only [map_sum, map_mul, mul_add, sum_add_distrib, mul_sum]
          congr 1
          refine sum_congr rfl fun j _ => by ring
      _ = 0 := by
          rw [tangent_mixed_constant, tangent_mixed_linear, map_zero, mul_zero, add_zero]

theorem tangent_mixed_kernel (φ : F9 →+* K) (t : K) :
    ∃ x : Finset (Fin 11) → K, InHeightPencil (tangentLift φ t) 0 pivot x ∧
      ∃ C, C.card = 5 ∧ 0 ∉ C ∧ x C ≠ 0 :=
  ⟨tangentMixedVector φ, tangentMixedVector_mem φ t, (row 177).val,
    (row 177).property.1, (row 177).property.2, by
      rw [tangentMixedVector_pivot]
      exact one_ne_zero⟩

end TruthMines.FanSubfieldObstruction.NrcSecant
