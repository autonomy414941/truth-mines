module

public import TruthMines.Results.NikodymNeighborhoods.Blocks
public import TruthMines.Results.NikodymNeighborhoods.Heights

/-!
# A nested schedule for a given accuracy target

At step k the square is divided into bands of width 2⁻ᵃ⁽ᵏ⁾.
The charge for one transition is v(k) times this width. By rescaling
all widths together, we can make the total charge at most 1/20.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

structure Schedule where
  a : ℕ → ℕ
  mono : Monotone a
  v : ℕ → ℝ
  bounds : ∀ k, 1 ≤ v k ∧ v k ≤ size k
  grows : Tendsto v atTop atTop
  budget : ∀ k, (∑ i ∈ Finset.range k, v i * dyad (a i)) ≤ 1/20

namespace Schedule

variable (s : Schedule)

def width (k : ℕ) := dyad (s.a k)

def count (k : ℕ) := 2^(s.a k)

lemma width_pos (k : ℕ) : 0 < s.width k := dyad_pos _

lemma v_pos (k : ℕ) : 0 < s.v k := zero_lt_one.trans_le (s.bounds k).1

lemma count_pos (k : ℕ) : 0 < s.count k := by unfold count; positivity

lemma count_width (k : ℕ) : (s.count k : ℝ)*s.width k = 1 := by
  simp [count,width,dyad]

def charge (k : ℕ) := s.v k * s.width k

lemma charge_pos (k : ℕ) : 0 < s.charge k := mul_pos (s.v_pos k) (s.width_pos k)

lemma charge_bound (k : ℕ) : s.charge k ≤ 1/20 := by
  have H : (∑ i ∈ Finset.range (k+1), s.charge i) ≤ 1/20 := s.budget _
  rw [Finset.sum_range_succ] at H
  exact (le_add_of_nonneg_left (Finset.sum_nonneg fun i _ => (s.charge_pos i).le)).trans H

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
