module

public import TruthMines.Results.PlaneRank.Plane
public import Mathlib.Tactic.Ring

/-! # Two-point counts in the residue field -/

@[expose] public section

open Configuration Configuration.ProjectivePlane Configuration.Nondegenerate
open Finset
open scoped Classical

namespace TruthMines.Results.PlaneRank

variable (K : Type*) [Field K] {P L : Type*} [Membership P L]
  [Fintype P] [Fintype L] [ProjectivePlane P L]

omit [Fintype P] in
private theorem common_line (x y : P) (m : L) (hx : x ∈ m) (hy : y ∈ m) (hne : x ≠ y)
    (f : L → K) :
    ∑ l, incidence K P L x l * incidence K P L y l * f l = f m := by
  rw [Fintype.sum_eq_single m]
  · simp [incidence, hx, hy]
  intro l hl
  by_cases h : x ∈ l
  · have hn : y ∉ l := fun h' => hl ((eq_or_eq h h' hx hy).resolve_left hne)
    simp [incidence, hn]
  · simp [incidence, h]

theorem pair_sum (h : (order P L : K) = 0) (x y : P) :
    ∑ l, incidence K P L x l * incidence K P L y l = 1 := by
  by_cases he : x = y
  · subst y
    rw [← pencil_sum K h x]
    apply sum_congr rfl
    intro l _
    by_cases hxl : x ∈ l <;> simp [incidence, hxl]
  · simpa only [mul_one] using
      common_line K x y (mkLine (L := L) he) (mkLine_ax he).1 (mkLine_ax he).2 he (fun _ => 1)

theorem outside_pair_sum (h : (order P L : K) = 0) (l m : L) :
    ∑ x, outside K P L x l * outside K P L x m = 0 := by
  have h' : ∑ x, incidence K P L x l * incidence K P L x m = 1 :=
    pair_sum K (P := Dual L) (L := Dual P) (by rwa [ProjectivePlane.Dual.order]) l m
  simp only [outside_eq, sub_mul, mul_sub, one_mul, mul_one, sum_sub_distrib,
    line_sum K h, h', sum_const, card_univ, nsmul_eq_mul, point_sum K h]
  ring

/-- Count the lines through `z` avoiding two points on a specified line.
The right side handles the diagonal and the two endpoints as well. -/
theorem avoiding (h : (order P L : K) = 0) (x y z : P) (m : L)
    (hx : x ∈ m) (hy : y ∈ m) :
    ∑ l, incidence K P L z l * (outside K P L x l * outside K P L y l) =
      if x = y then 0 else -outside K P L z m := by
  by_cases he : x = y
  · subst y
    have hs (l : L) : outside K P L x l * outside K P L x l = outside K P L x l := by
      by_cases hxl : x ∈ l <;> simp [outside, hxl]
    rw [ite_eq_left rfl]
    simp only [hs]
    simp only [outside_eq, mul_sub, mul_one, sum_sub_distrib, pair_sum K h,
      pencil_sum K h, sub_self]
  · have ht : ∑ l, incidence K P L z l * (incidence K P L x l * incidence K P L y l) =
        incidence K P L z m := by
      simp_rw [mul_comm (incidence K P L z _)]
      exact common_line K x y m hx hy he (incidence K P L z)
    simp only [ite_eq_right he, outside_eq, sub_mul, mul_sub, one_mul, mul_one,
      sum_sub_distrib, ht, pair_sum K h, pencil_sum K h]
    ring

end TruthMines.Results.PlaneRank
