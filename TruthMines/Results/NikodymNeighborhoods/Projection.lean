module

public import TruthMines.Results.NikodymNeighborhoods.Visibility
public import TruthMines.Results.NikodymNeighborhoods.Weights

/-!
# Bounding the distance to the chosen prefix

Every unused bit has weight 2⁻ⁱ times at most a linear function
of the number of bits since the selected prefix. The geometric sum
costs just twice the coefficient of this linear function.
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal

noncomputable section

namespace TruthMines.Results.NikodymNeighborhoods.Uniform

namespace Schedule

variable (s : Schedule) {k : ℕ} {p : Plane} {y : ℝ}

theorem projection_error (h : (s.v k)⁻¹ ≤ s.height k (s.band k p) y) :
    let j := s.stop k (s.band k p) y
    |eval (s.line p (k+1)) y - eval (s.prefixLine k p j) y| ≤
      4 * price (s.height k (s.band k p) y) * (radius k * dyad j / size k) := by
  let i := s.band k p
  let d := s.height k i y
  let j := s.stop k i y
  let D := price d / size k
  let g := fun m : ℕ => D*((m:ℝ)+1-j)
  have hd : 0 < d := (inv_pos.mpr (s.v_pos k)).trans_le h
  have hj : j ≤ 3 * size k := by have : j ≤ size k := s.stop_le h; omega
  have hs (m : ℕ) (hm : j ≤ m) :
      |eval (s.step k i m) y| ≤ s.amplitude k * dyad (m+1) * g m := by
    have hu := mul_pos (s.amplitude_pos k) (dyad_pos (m+1))
    rw [s.eval_step,abs_mul,abs_of_pos hu]
    exact mul_le_mul_of_nonneg_left
      (after_halt (s.root_pos k) hd (Real.sqrt_le_sqrt h) (size_pos k) hm) hu.le
  have hg (m : ℕ) (_ : j ≤ m) : g (m+1) ≤ g m + D := by
    unfold g
    push_cast
    linarith
  have H := Greedy.tail p (s.line p k) y hj (s.amplitude_pos k) hs hg
  have hp : 0 ≤ price d := by unfold price; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hg' : 0 ≤ g (3*size k) :=
    mul_nonneg hD (sub_nonneg.mpr (by linarith [Nat.cast_le (α := ℝ) |>.mpr hj]))
  have h0 := mul_nonneg (mul_pos (s.amplitude_pos k) (dyad_pos (3*size k))).le
    (add_nonneg hg' hD)
  have he : g j + D = 2*D := by unfold g; ring
  rw [he] at H
  apply ((le_add_of_nonneg_right h0).trans H).trans
  apply (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (s.amplitude_le k) (dyad_pos j).le) (by positivity : 0 ≤ 2*D)).trans
  change _ ≤ 4 * price d * (radius k * dyad j / size k)
  unfold D
  exact le_of_eq (by ring)

end Schedule

end TruthMines.Results.NikodymNeighborhoods.Uniform
