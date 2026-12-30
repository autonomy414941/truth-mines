module

public import TruthMines.Results.TolerantRadon.Affine
public import TruthMines.Results.TolerantRadon.Reorientation

/-! # Finite tolerant Radon bounds and counterexamples to the generalized McMullen formula -/

@[expose] public section

namespace TruthMines.Results.TolerantRadon

open TruthMines.Core.Geometry.TolerantTverberg
open TruthMines.Core.Combinatorics (binomialVolume)

/-- Advance through a row of Pascal's triangle, keeping its current entry and partial sum. -/
private def sumRow (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, total => total
  | k + 1, j, entry, total =>
    let next := entry * (n - j) / (j + 1)
    sumRow n k (j + 1) next (total + next)

private theorem sumRow_correct (n k j : ℕ) :
    sumRow n k j (n.choose j) (binomialVolume n j) = binomialVolume n (j + k) := by
  induction k generalizing j with
  | zero => rfl
  | succ k ih =>
    have hentry : n.choose j * (n - j) / (j + 1) = n.choose (j + 1) := by
      rw [← Nat.choose_succ_right_eq, Nat.mul_div_cancel _ (by omega)]
    have hsum : binomialVolume n j + n.choose (j + 1) = binomialVolume n (j + 1) := by
      simp [binomialVolume, Finset.sum_range_succ]
    rw [sumRow, hentry, hsum, ih, Nat.add_right_comm, Nat.add_assoc]

private theorem volume_eq_sumRow (n k : ℕ) : binomialVolume n k = sumRow n k 0 1 1 := by
  simpa [binomialVolume] using (sumRow_correct n k 0).symm

private theorem count_dim_15_tol_3 :
    2 * binomialVolume (64 - 1) 15 * binomialVolume 64 3 < 2 ^ 64 := by
  simp only [volume_eq_sumRow]
  decide +kernel

private theorem count_dim_38_tol_2 :
    2 * binomialVolume (117 - 1) 38 * binomialVolume 117 2 < 2 ^ 117 := by
  simp only [volume_eq_sumRow]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem count_dim_1000_tol_2 :
    2 * binomialVolume (2236 - 1) 1000 * binomialVolume 2236 2 < 2 ^ 2236 := by
  simp only [volume_eq_sumRow]
  decide +kernel

set_option maxRecDepth 8192 in
private theorem count_dim_1000_tol_5 :
    2 * binomialVolume (2387 - 1) 1000 * binomialVolume 2387 5 < 2 ^ 2387 := by
  simp only [volume_eq_sumRow]
  decide +kernel

theorem tolerant_radon_117_aux (P : Fin 117 → Fin 38 → ℝ) :
    ∃ z : Finset (Fin 117), ∀ D : Finset (Fin 117), D.card ≤ 2 →
      (pointHull P (z \ D) ∩ pointHull P (zᶜ \ D)).Nonempty :=
  exists_tolerant_radon_partition P 2 (by simpa only [Fintype.card_fin] using count_dim_38_tol_2)

theorem finite_radon_bounds_aux :
    tolerantTverbergThreshold 15 2 3 ≤ 64 ∧ tolerantTverbergThreshold 38 2 2 ≤ 117 ∧
    tolerantTverbergThreshold 1000 2 2 ≤ 2236 ∧ tolerantTverbergThreshold 1000 2 5 ≤ 2387 :=
  ⟨tolerantRadonThreshold_le (n := 64) (d := 15) (t := 3) count_dim_15_tol_3,
   tolerantRadonThreshold_le (n := 117) (d := 38) (t := 2) count_dim_38_tol_2,
   tolerantRadonThreshold_le (n := 2236) (d := 1000) (t := 2) count_dim_1000_tol_2,
   tolerantRadonThreshold_le (n := 2387) (d := 1000) (t := 5) count_dim_1000_tol_5⟩

theorem finite_neighborliness_bounds_aux :
    64 ≤ neighborlyCapacity 48 3 ∧ 117 ≤ neighborlyCapacity 78 2 := by
  constructor
  · apply le_neighborlyCapacity (n := 64) (r := 48) (by decide) (by decide)
    rw [show 64 - 48 - 1 = 15 by decide]
    exact count_dim_15_tol_3
  · apply le_neighborlyCapacity (n := 117) (r := 78) (by decide) (by decide)
    rw [show 117 - 78 - 1 = 38 by decide]
    exact count_dim_38_tol_2

end TruthMines.Results.TolerantRadon
