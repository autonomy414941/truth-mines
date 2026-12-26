module

public import TruthMines.Results.MahlerPeriods.OrbitHeights

/-!
# Height of an iterated row

The joint height of the current row enters **once** in the estimate for
the next row. Bounding each entry separately before taking the joint
height could introduce a spurious factor at every step.
-/

public section
noncomputable section

namespace TruthMines.MahlerPeriods

open Core.NumberTheory.Arith Core.NumberTheory.Transcendence

variable {I : Type} [Fintype I] {q : ℕ} {u : ℕ → I → qbar} {A : ℕ → I → I → qbar}

private theorem row_step (v : I → qbar) (M : I → I → qbar) :
    affineHeight (fun j => ∑ i, v i * M i j) ≤ affineHeight v +
      (Real.log (Fintype.card I) + ∑ p : I × I, height (M p.2 p.1)) := by
  let w (p : I × I) := v p.2
  let m (p : I × I) := M p.2 p.1
  refine (affineHeight_sum_le_joint (x := fun j i => v i * M i j)
    (Set.finite_range _) Finset.univ).trans ?_
  rw [Finset.card_univ, add_left_comm]
  apply add_le_add le_rfl
  refine (affineHeight_mul_le (x := w) (y := m) (Set.finite_range _) (Set.finite_range _)).trans ?_
  exact add_le_add (affineHeight_comp_le (Set.finite_range v) Prod.snd) (affineHeight_le_sum m)

private theorem row_bound (hq : 1 < q) (hA : ∀ i j, OrbitBound q (fun k => A k i j))
    (hu : ∀ k j, u (k + 1) j = ∑ i, u k i * A k i j) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ k, affineHeight (u k) ≤ B * (q : ℝ) ^ k := by
  choose H hH h using fun p : I × I => (hA p.2 p.1).bound
  let L := Real.log (Fintype.card I) + ∑ p, H p
  let B := affineHeight (u 0) + L
  have hL : 0 ≤ L := add_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun p _ => hH p)
  have hB : 0 ≤ B := add_nonneg (affineHeight_nonneg _) hL
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  refine ⟨B, hB, fun k => ?_⟩
  induction k with
  | zero => rw [pow_zero, mul_one]; exact le_add_of_nonneg_right hL
  | succ k ih =>
    rw [show u (k + 1) = _ from funext (hu k)]
    refine (row_step (u k) (A k)).trans ?_
    have he : Real.log (Fintype.card I) + ∑ p : I × I, height (A k p.2 p.1) ≤
        L * (q : ℝ) ^ k := by
      unfold L
      rw [add_mul, Finset.sum_mul]
      exact add_le_add (le_mul_of_one_le_right (Real.log_natCast_nonneg _)
        (one_le_pow₀ (by linarith))) (Finset.sum_le_sum (fun p _ => h p k))
    refine (add_le_add ih he).trans ?_
    have hlb : L ≤ B := le_add_of_nonneg_left (affineHeight_nonneg _)
    rw [← add_mul, pow_succ', ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)

private theorem row_field (hA : ∀ i j, OrbitBound q (fun k => A k i j))
    (hu : ∀ k j, u (k + 1) j = ∑ i, u k i * A k i j) :
    ∃ S : Set qbar, S.Finite ∧ ∀ k j, u k j ∈ IntermediateField.adjoin ℚ S := by
  choose T hT ht using fun p : I × I => (hA p.1 p.2).field
  let S := Set.range (u 0) ∪ ⋃ p, T p
  refine ⟨S, (Set.finite_range _).union (Set.finite_iUnion hT), fun k => ?_⟩
  induction k with
  | zero =>
    exact fun j => IntermediateField.subset_adjoin ℚ S (Or.inl (Set.mem_range_self j))
  | succ k ih =>
    intro j
    rw [hu]
    refine (IntermediateField.adjoin ℚ S).sum_mem fun i _ => mul_mem (ih i) ?_
    exact IntermediateField.adjoin.mono ℚ _ _
      ((Set.subset_iUnion T (i, j)).trans Set.subset_union_right) (ht (i, j) k)

/-- Multiplying through an arbitrary sequence of transition matrices of
controlled arithmetic size preserves this size estimate. -/
theorem OrbitBound.row (hq : 1 < q) (hA : ∀ i j, OrbitBound q (fun k => A k i j))
    (hu : ∀ k j, u (k + 1) j = ∑ i, u k i * A k i j) (j : I) :
    OrbitBound q (fun k => u k j) := by
  obtain ⟨B, hB, h⟩ := row_bound hq hA hu
  obtain ⟨S, hS, hm⟩ := row_field hA hu
  exact ⟨⟨B, hB, fun k => (height_le_affineHeight (Set.finite_range (u k)) j).trans (h k)⟩,
    ⟨S, hS, fun k => hm k j⟩⟩

end TruthMines.MahlerPeriods
