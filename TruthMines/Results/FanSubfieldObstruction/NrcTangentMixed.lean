module

public import TruthMines.Results.FanSubfieldObstruction.NrcTangentChart

/-!
# Parameter-independent mixed kernel on the rational-tangent model line

Because the nine affine points together with the projection center form a
10-point normal rational quintic over `GF(9)`, the mixed height pencil on
the infinity tangent line admits a constant nonzero base-field null vector
supported strictly on five-sets avoiding infinity.
-/

@[expose] public section

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset GlynnBoundary TruthMines.ArcMatrixKernelRigidity

/-- Base-field punctured row weights of the constant mixed kernel on `tangentLift`. -/
def tangentCoeff (d : Fin 252) : F9 :=
  fin9ToF9 (Fin.ofNat 9 (TangentData.mixedCoeff d.val))

theorem tangentCoeff_pivot : tangentCoeff 177 = 1 := by decide

private theorem check_tangentCoeff_vanish :
    allRange 0 252 (fun d =>
      !((GlynnIncidenceData.rowMask d).testBit 10) || (TangentData.mixedCoeff d % 9 == 0)) = true :=
  rfl

theorem tangentCoeff_vanish_infinity : ∀ d : Fin 252,
    (10 : Fin 11) ∈ (row d).val → tangentCoeff d = 0 := by
  intro d hd
  have hbit : (GlynnIncidenceData.rowMask d.val).testBit 10 = true := (mem_row_iff d 10).mp hd
  have hchk := allRange_sound check_tangentCoeff_vanish d.val d.isLt
  rw [Nat.zero_add, hbit] at hchk
  simp only [Bool.not_true, Bool.false_or, beq_iff_eq] at hchk
  have ht : tangentCoeff d = f9OfNat (TangentData.mixedCoeff d.val % 9) := by
    simp only [tangentCoeff, fin9ToF9_eq_f9OfNat]; rfl
  rw [ht, hchk, f9OfNat_zero]

private theorem check_tangent_boundary :
    allRange 0 210 (fun s =>
      f9SumAux (fun j => TangentData.mixedCoeff (GlynnIncidenceData.extensions (6 * s + j) % 252) % 9) 6 == 0) =
      true :=
  rfl

private theorem tangent_boundary_zero : ∀ s : Fin 210,
    (∑ j, tangentCoeff (extn s j)) = 0 := by
  intro s
  have hchk := beq_iff_eq.mp (by simpa only [Nat.zero_add] using allRange_sound check_tangent_boundary s.val s.isLt)
  have hsum : (∑ j : Fin 6, tangentCoeff (extn s j)) =
      f9OfNat (f9SumAux (fun j =>
        TangentData.mixedCoeff (GlynnIncidenceData.extensions (6 * s.val + j) % 252) % 9) 6) := by
    refine f9OfNat_sum_fin _ _ fun j => ?_
    simp only [tangentCoeff, extn, fin9ToF9_eq_f9OfNat]; rfl
  rw [hsum, hchk, f9OfNat_zero]

private theorem check_tangent_mixed (b : Bool) :
    allRange 0 210 (fun s =>
      let p := GlynnMinorData.pivot s % 10
      f9SumAux (fun j =>
        let d := GlynnIncidenceData.extensions (6 * s + j) % 252
        f9Mul (TangentData.mixedCoeff d % 9) (TangentData.slopes (20 * d + 2 * p + b.toNat) % 9)) 6 == 0) =
      true := by
  cases b <;> rfl

private theorem tangent_mixed_eval (b : Bool) (s : Fin 210) :
    (∑ j, tangentCoeff (extn s j) * tangentSlope (extn s j) (pivotLabel s) b) = 0 := by
  have hchk := beq_iff_eq.mp (by simpa only [Nat.zero_add] using allRange_sound (check_tangent_mixed b) s.val s.isLt)
  have hsum : (∑ j : Fin 6, tangentCoeff (extn s j) * tangentSlope (extn s j) (pivotLabel s) b) =
      f9OfNat (f9SumAux (fun j =>
        let d := GlynnIncidenceData.extensions (6 * s.val + j) % 252
        f9Mul (TangentData.mixedCoeff d % 9)
          (TangentData.slopes (20 * d + 2 * (GlynnMinorData.pivot s.val % 10) + b.toNat) % 9)) 6) := by
    refine f9OfNat_sum_fin _ _ fun j => ?_
    simp only [tangentCoeff, tangentSlope, extn, pivotLabel, fin9ToF9_eq_f9OfNat, f9OfNat_mul]
    rfl
  rw [hsum, hchk, f9OfNat_zero]

private theorem tangent_mixed_constant : ∀ s : Fin 210,
    (∑ j, tangentCoeff (extn s j) * tangentSlope (extn s j) (pivotLabel s) false) = 0 :=
  tangent_mixed_eval false

private theorem tangent_mixed_linear : ∀ s : Fin 210,
    (∑ j, tangentCoeff (extn s j) * tangentSlope (extn s j) (pivotLabel s) true) = 0 :=
  tangent_mixed_eval true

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
