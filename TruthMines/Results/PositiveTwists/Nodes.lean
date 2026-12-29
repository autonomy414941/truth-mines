module

public import TruthMines.Results.PositiveTwists.Box

/-! # Alternating signs give one root in every open arc -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory
open scoped ComplexConjugate

namespace Local

variable {b : ℕ}

def profile (c : Box b) (a : ℝ) :=
  2 * Real.cos (b*a) - 2 * (1+x c) * Real.cos ((b-1:ℝ)*a) +
    2 * (x c - y c/2) * Real.cos ((b-2:ℝ)*a) + mid c

theorem profile_cont (b : ℕ) : Continuous (fun q : Box b × ℝ => profile q.1 q.2) := by
  unfold profile x y mid
  fun_prop

private theorem error_le (c : Box b) (u v : ℝ) :
    |-(2*x c) * Real.cos u + 2 * (x c-y c/2) * Real.cos v| ≤ 5 * width b := by
  have hv : |x c - y c/2| ≤ width b + width b / 2 := by
    apply (abs_sub _ _).trans
    rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_le_add (x_le c) (div_le_div_of_nonneg_right (y_le c) (by norm_num))
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul (2 * _) (Real.cos v)]
  apply (add_le_add
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one u))
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one v))).trans
  rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [x_le c]

theorem node_value (hb : 7 ≤ b) (c : Box b) (j : ℕ) :
    |profile c (node b j) -
      (2 * (-1)^j * (1-Real.cos (node b j)) + mid c)| ≤ 5 * width b := by
  have hp : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have he : (b:ℝ)*node b j = j * Real.pi := by unfold node; field_simp
  have h1 : Real.cos (b*node b j) = (-1)^j := by rw [he, Real.cos_nat_mul_pi]
  have h2 : Real.cos ((b-1:ℝ)*node b j) = (-1)^j * Real.cos (node b j) := by
    rw [sub_mul, one_mul, he, Real.cos_sub, Real.cos_nat_mul_pi, Real.sin_nat_mul_pi]
    ring
  refine le_trans (le_of_eq ?_) (error_le c ((b-1:ℝ)*node b j) ((b-2:ℝ)*node b j))
  unfold profile
  rw [h1,h2]
  congr 1
  ring

theorem signs (hb : 7 ≤ b) (c : Box b) (j : ℕ) (hj : j ≤ 2*b) :
    0 < (-1:ℝ)^j * profile c (node b j) := by
  obtain ⟨h1,h2⟩ := abs_le.mp (node_value hb c j)
  have ht : mid c ∈ Icc (10 * width b) (11 * width b) := c.2.property
  have hw := width_pos hb
  rcases neg_one_pow_eq_or ℝ j with h|h
  · rw [h, one_mul]
    rw [h] at h1
    linarith [ht.1, Real.cos_le_one (node b j)]
  · rw [h, neg_one_mul]
    rw [h] at h2
    have hu : 32 * width b ≤ 1 - Real.cos (node b j) := by
      unfold width
      linarith [node_middle hb j h hj]
    linarith [ht.2]

theorem arc_root (hb : 7 ≤ b) (c : Box b) (j : Fin (2*b)) :
    ∃ u ∈ Ioo (node b j.val) (node b (j.val+1)), profile c u = 0 := by
  have hl := signs hb c _ j.isLt.le
  have hr := signs hb c (j.val+1) j.isLt
  rw [pow_succ] at hr
  have hh := (node_mono hb (Nat.lt_succ_self j.val)).le
  have hc : Continuous (profile c) := by unfold profile; fun_prop
  rcases neg_one_pow_eq_or ℝ j.val with h|h
  · rw [h] at hl hr
    exact intermediate_value_Ioo' hh hc.continuousOn (show (0:ℝ) ∈ _ from ⟨by linarith, by linarith⟩)
  · rw [h] at hl hr
    exact intermediate_value_Ioo hh hc.continuousOn (show (0:ℝ) ∈ _ from ⟨by linarith, by linarith⟩)

end Local

end TruthMines.Results.PositiveTwists
