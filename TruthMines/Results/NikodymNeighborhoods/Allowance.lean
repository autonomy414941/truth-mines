module

public import TruthMines.Results.NikodymNeighborhoods.Blocks
public import TruthMines.Results.NikodymNeighborhoods.Schedule

/-!
# Residual and amplitude bounds in each block

The extra amplitude at a transition pays for the variation of the
meeting height across one band. Its cost is additive in the sum of
the charges, with the nominal binary scale factored out.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

namespace Schedule

variable (s : Schedule)

def reserve (k : ℕ) := 1 + 4 * ∑ i ∈ Finset.range k, s.charge i

lemma reserve_succ (k : ℕ) : s.reserve (k+1) = s.reserve k + 4 * s.charge k := by
  simp only [reserve,Finset.sum_range_succ,mul_add,add_assoc]

lemma reserve_bounds (k : ℕ) : 1 ≤ s.reserve k ∧ s.reserve k ≤ 2 := by
  have H := Finset.sum_nonneg (s := Finset.range k) (fun i _ => (s.charge_pos i).le)
  have h : (∑ i ∈ Finset.range k, s.charge i) ≤ 1/20 := s.budget _
  unfold reserve
  constructor <;> linarith

def amplitude (k : ℕ) := s.reserve (k+1) * radius k

lemma amplitude_pos (k : ℕ) : 0 < s.amplitude k :=
  mul_pos (zero_lt_one.trans_le (s.reserve_bounds _).1) (radius_pos _)

lemma amplitude_le (k : ℕ) : s.amplitude k ≤ 2 * radius k :=
  mul_le_mul_of_nonneg_right (s.reserve_bounds _).2 (radius_pos k).le

lemma start_allowance {k : ℕ} {t : ℝ} (ht : t ≤ 2*s.charge k) :
    s.reserve k * radius k ≤ s.amplitude k * (1-t) := by
  rw [amplitude,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (radius_pos k).le
  have H := mul_le_mul_of_nonneg_left ht (zero_le_one.trans (s.reserve_bounds (k+1)).1)
  have H' := mul_le_mul_of_nonneg_right (s.reserve_bounds (k+1)).2 (s.charge_pos k).le
  linarith only [s.reserve_succ k,H,H']

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
