module

public import TruthMines.Results.PositiveTwists.Statement

/-! # The compact parameter box for a real reciprocal polynomial -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

/-- All subsequent applications have b ≥ 7. -/
def width (b : ℕ) := (1 - Real.cos (Real.pi / b)) / 32

abbrev Free (b : ℕ) := Icc (10 * width b) (11 * width b)
abbrev Small (b : ℕ) := Icc (-width b) (width b)
abbrev Box (b : ℕ) := (Small b × Small b) × Free b

def x (c : Box b) : ℝ := c.1.1.val
def y (c : Box b) : ℝ := c.1.2.val
def mid (c : Box b) : ℝ := c.2.val

theorem width_pos (hb : 7 ≤ b) : 0 < width b := by
  have h : (1:ℝ) ≤ b := by exact_mod_cast (show 1 ≤ b by omega)
  have he := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl (0:ℝ))
    (div_le_self Real.pi_pos.le h) (show 0 < Real.pi / b by positivity)
  rw [Real.cos_zero] at he
  exact div_pos (sub_pos.mpr he) (by norm_num)

theorem x_le (c : Box b) : |x c| ≤ width b := abs_le.mpr c.1.1.property
theorem y_le (c : Box b) : |y c| ≤ width b := abs_le.mpr c.1.2.property

theorem x_diff (c d : Box b) : |x c - x d| ≤ dist c d :=
  (le_max_left _ (dist c.1.2 d.1.2)).trans (le_max_left _ (dist c.2 d.2))

theorem y_diff (c d : Box b) : |y c - y d| ≤ dist c d :=
  (le_max_right (dist c.1.1 d.1.1) _).trans (le_max_left _ (dist c.2 d.2))

theorem mid_diff (c d : Box b) : |mid c - mid d| ≤ dist c d :=
  le_max_right (dist c.1 d.1) _

def node (b j : ℕ) : ℝ := j * (Real.pi / b)

theorem node_mono (hb : 7 ≤ b) : StrictMono (node b) := by
  intro j k hjk
  have hp : 0 < b := by omega
  exact mul_lt_mul_of_pos_right (by exact_mod_cast hjk : (j:ℝ) < k) (by positivity)

@[simp] theorem node_zero (b : ℕ) : node b 0 = 0 := by simp [node]

theorem node_end (hb : 7 ≤ b) : node b (2*b) = 2 * Real.pi := by
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  unfold node
  push_cast
  field_simp

theorem node_middle (hb : 7 ≤ b) (j : ℕ) (hj : (-1:ℝ)^j = -1) (hk : j ≤ 2*b) :
    Real.cos (node b j) ≤ Real.cos (Real.pi/b) := by
  have hn := node_mono hb
  have hj0 : j ≠ 0 := by rintro rfl; norm_num at hj
  have hj1 : j ≠ 2*b := by
    rintro rfl
    rw [pow_mul] at hj
    norm_num at hj
  have hl : Real.pi / b ≤ node b j := by
    simpa [node] using hn.monotone (show 1 ≤ j by omega)
  have hr : node b j ≤ 2*Real.pi - Real.pi / b := by
    have hh := hn.monotone (show j+1 ≤ 2*b by omega)
    rw [node_end hb, node, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hh
    exact le_sub_iff_add_le.mpr hh
  have h0 : (0:ℝ) ≤ Real.pi / b := by positivity
  rcases le_total (node b j) Real.pi with h|h
  · exact Real.cos_le_cos_of_nonneg_of_le_pi h0 h hl
  · rw [← Real.cos_two_pi_sub (node b j)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith) (by linarith)

end Local

end TruthMines.Results.PositiveTwists
