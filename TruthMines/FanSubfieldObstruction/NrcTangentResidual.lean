import TruthMines.FanSubfieldObstruction.NrcTangentMixed
import TruthMines.FanSubfieldObstruction.PuncturedColumnBoundary

/-!
# Vanishing triple star and nonvanishing residual on the rational-tangent line

Every noncentral triple containing the double pole at infinity (`10 : Fin 11`)
has identically vanishing punctured second boundary on the constant mixed kernel
for every pair of determinants, explaining the 36-triple vanishing star of the
rational-tangent stratum. Conversely, the disjoint triple `{1, 2, 3}` with
determinant pair `{4, 5}` evaluates on the mixed kernel to the nonzero subfield
constant `-1 + i` (`⟨2, 1⟩ : F9`) at every parameter.
-/

namespace TruthMines.FanSubfieldObstruction.NrcSecant

open Finset Matrix GlynnBoundary TruthMines.ArcMatrixKernelRigidity

set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def triple : Finset (Fin 11) := {1, 2, 3}
private def site : Fin 7 → Fin 11 := ![4, 5, 6, 7, 8, 9, 10]
private def idx : Fin 7 → Fin 6 → Fin 252 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![1, 6, 11, 12, 13, 14],
    ![2, 7, 11, 15, 16, 17], ![3, 8, 12, 15, 18, 19],
    ![4, 9, 13, 16, 18, 20], ![5, 10, 14, 17, 19, 20]]

private theorem outer : univ.image site = away 0 triple := by decide
private theorem inner : ∀ i : Fin 7, univ.image (fun j => site (i.succAbove j)) =
    away 0 (insert (site i) triple) := by decide
private theorem site_inj : Function.Injective site := by decide
private theorem row_eq : ∀ (i : Fin 7) (j : Fin 6),
    insert (site (i.succAbove j)) (insert (site i) triple) = (row (idx i j)).val := by
  decide +kernel

variable {K : Type*} [Field K]

/-- Every punctured second boundary on any subset containing the double pole at infinity
vanishes identically on `tangentMixedVector`, for arbitrary determinant weights. -/
theorem tangent_infinity_star_vanishes (φ : F9 →+* K) (w : Finset (Fin 11) → K)
    {T : Finset (Fin 11)} (h10 : (10 : Fin 11) ∈ T) :
    outsideBoundary 0 (outsideBoundary 0 (fun C => tangentMixedVector φ C * w C)) T = 0 := by
  simp only [outsideBoundary]
  apply sum_eq_zero
  intro i _
  apply sum_eq_zero
  intro j _
  have hmem : (10 : Fin 11) ∈ insert j (insert i T) :=
    mem_insert_of_mem (mem_insert_of_mem h10)
  rw [tangentMixedVector_vanish_infinity φ hmem, zero_mul]

private theorem link_sum (g : Finset (Fin 11) → K) :
    outsideBoundary 0 (outsideBoundary 0 g) triple =
      ∑ i, ∑ j, g (row (idx i j)).val := by
  simp only [outsideBoundary, ← outer, sum_image site_inj.injOn]
  apply sum_congr rfl
  intro i _
  have hi : Function.Injective (fun j : Fin 6 => site (i.succAbove j)) :=
    site_inj.comp i.succAbove_right_injective
  rw [← inner i, sum_image hi.injOn]
  simp only [row_eq]

private def tangentValue (φ : F9 →+* K) (t : K) (d : Fin 252) (p : Fin 10) : K :=
  φ (tangentSlope d p false) + t * φ (tangentSlope d p true)

/-- Ordered second boundary on `{1, 2, 3}` with determinant pair `{4, 5}` along `tangentLift`. -/
def tangentResidual (φ : F9 →+* K) (t : K) (x : Fin 252 → K) : K :=
  ∑ i : Fin 7, ∑ j : Fin 6, let d := idx i j
    x d * (tangentValue φ t d 3 * tangentValue φ t d 4)

theorem tangent_residual_zero_of_parent (φ : F9 →+* K) (t : K)
    {y : Finset (Fin 11) → K} (hy : InChowdhuryLeftKernel (tangentLift φ t) 2 y) :
    tangentResidual φ t (fun d => puncturedWeight (tangentLift φ t) 0 y (row d).val) = 0 := by
  let v := tangentLift φ t
  have h := chowdhury_punctured_second_boundary hy 0 {4, 5} (by decide) triple (by decide) (by decide)
  rw [link_sum] at h
  rw [← h]
  unfold tangentResidual
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  let d := idx i j
  change puncturedWeight v 0 y (row d).val * (tangentValue φ t d 3 * tangentValue φ t d 4) =
    y (row d).val * ∏ u ∈ ({4, 5} : Finset (Fin 11)), detRow v u (row d).val
  simp only [tangentValue, ← tangent_slope_eq, prod_pair (by decide : (4 : Fin 11) ≠ 5),
    puncturedWeight]
  change _ * (_ * _) = y _ * (detRow v (3 : Fin 10).succ _ * detRow v (4 : Fin 10).succ _)
  have hn : detRow v 0 (row d).val ≠ 0 := tangent_center_det_ne φ t d
  dsimp only [v] at *
  field_simp

private def constTerm (d : Fin 252) : F9 :=
  tangentCoeff d * (tangentSlope d 3 false * tangentSlope d 4 false)

private def linTerm (d : Fin 252) : F9 :=
  tangentCoeff d *
    (tangentSlope d 3 false * tangentSlope d 4 true +
      tangentSlope d 3 true * tangentSlope d 4 false)

private def quadTerm (d : Fin 252) : F9 :=
  tangentCoeff d * (tangentSlope d 3 true * tangentSlope d 4 true)

/-- Nonzero base-field value of the `{1, 2, 3}`, `{4, 5}` second boundary on `tangentMixedWeight`. -/
def tangentResidualUnit : F9 := ⟨2, 1⟩

private theorem sum_constTerm :
    (∑ i, ∑ j, constTerm (idx i j)) = tangentResidualUnit := by decide +kernel
private theorem sum_linTerm : (∑ i, ∑ j, linTerm (idx i j)) = 0 := by decide +kernel
private theorem sum_quadTerm : (∑ i, ∑ j, quadTerm (idx i j)) = 0 := by decide +kernel

theorem tangent_residual_mixedWeight (φ : F9 →+* K) (t : K) :
    tangentResidual φ t (tangentMixedWeight φ) = φ tangentResidualUnit := by
  have expand (d : Fin 252) :
      tangentMixedWeight φ d * (tangentValue φ t d 3 * tangentValue φ t d 4) =
        φ (constTerm d) + t * φ (linTerm d) + t ^ 2 * φ (quadTerm d) := by
    simp only [tangentMixedWeight, tangentValue, constTerm, linTerm, quadTerm, map_mul, map_add]
    ring
  calc
    tangentResidual φ t (tangentMixedWeight φ)
      = (∑ i, ∑ j, φ (constTerm (idx i j))) +
        t * (∑ i, ∑ j, φ (linTerm (idx i j))) +
        t ^ 2 * (∑ i, ∑ j, φ (quadTerm (idx i j))) := by
        simp only [tangentResidual, expand, sum_add_distrib, ← mul_sum]
    _ = φ (∑ i, ∑ j, constTerm (idx i j)) +
        t * φ (∑ i, ∑ j, linTerm (idx i j)) +
        t ^ 2 * φ (∑ i, ∑ j, quadTerm (idx i j)) := by
        simp only [map_sum]
    _ = φ tangentResidualUnit := by
        rw [sum_constTerm, sum_linTerm, sum_quadTerm]
        simp

theorem tangent_residual_mixedWeight_ne (φ : F9 →+* K) (t : K) :
    tangentResidual φ t (tangentMixedWeight φ) ≠ 0 := by
  rw [tangent_residual_mixedWeight]
  exact (map_ne_zero φ).mpr (by decide)

theorem tangent_residual_smul (φ : F9 →+* K) (t z : K) (x : Fin 252 → K) :
    tangentResidual φ t (fun d => z * x d) = z * tangentResidual φ t x := by
  simp only [tangentResidual, mul_sum, mul_assoc]

end TruthMines.FanSubfieldObstruction.NrcSecant
