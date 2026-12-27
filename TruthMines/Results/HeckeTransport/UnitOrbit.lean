module

public import TruthMines.Results.SubWeyl.Fundamental
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Abel

/-! # Unit translation in an additive lift of the ray labels -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.HeckeTransport

open Filter Topology Set
open scoped ComplexConjugate

open SubWeyl.DiscEight

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  (P : H →ₗᵢ[ℝ] H)

theorem unitRelation (z : R) :
    (fundamental:R) * ((fundamental:R) * z) =
      (fundamental:R) * z + (fundamental:R) * z + z := by
  have hu : (fundamental:R) * (fundamental:R) =
       (fundamental:R) + (fundamental:R) + 1 := by
    change (⟨1,1⟩ : R) * (⟨1,1⟩ : R) = (⟨1,1⟩ : R) + (⟨1,1⟩ : R) + (⟨1,0⟩ : R)
    decide
  rw [← mul_assoc, hu, add_mul, add_mul, one_mul]

/-- The exact squared error in imposing the unit equation on an isometry. -/
theorem shiftIdentity (v : H) :
    ‖P (P v) - v - (P v + P v)‖ ^ 2 =
      ‖P (P v) - v‖ ^ 2 + 4 * ‖v‖ ^ 2 := by
  have h : inner ℝ (P (P v)) (P v) = inner ℝ v (P v) := by
    have m := norm_sub_sq_real (P (P v)) (P v)
    rw [← map_sub, P.norm_map, P.norm_map, P.norm_map,
      norm_sub_sq_real, P.norm_map, real_inner_comm v (P v)] at m
    linarith
  rw [norm_sub_sq_real, inner_add_right, inner_sub_left, h, ← two_smul ℝ (P v),
    norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), P.norm_map]
  ring

def error (b : R →+ H) (z : R) : H :=
  b ((fundamental : R)*z) - P (b z)

theorem twoSteps (b : R →+ H) (z : R) :
    2 * ‖b z‖ ≤ 3 * ‖error P b z‖ + ‖error P b ((fundamental:R)*z)‖ := by
  have h := shiftIdentity P (b z)
  have h₀ : 2 * ‖b z‖ ≤ ‖P (P (b z)) - b z - (P (b z) + P (b z))‖ := by
    nlinarith [sq_nonneg ‖P (P (b z)) - b z‖,
      norm_nonneg (P (P (b z)) - b z - (P (b z) + P (b z)))]
  apply h₀.trans
  have he : P (P (b z)) - b z - (P (b z) + P (b z)) =
      error P b z + error P b z - P (error P b z) -
      error P b ((fundamental:R)*z) := by
    simp only [error, unitRelation, map_sub, map_add]
    abel
  rw [he]
  apply (norm_sub_le _ _).trans
  apply add_le_add_left
  apply (norm_sub_le _ _).trans
  rw [P.norm_map]
  linarith [norm_add_le (error P b z) (error P b z)]

end TruthMines.Results.HeckeTransport
