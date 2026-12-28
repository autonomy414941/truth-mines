module

public import TruthMines.Results.DihedralPoints.Growth

/-!
# Counting points in one rational power class
-/

@[expose] public section

open TruthMines.Core.NumberTheory.Campana Finset Real

noncomputable section

namespace DihedralPoints

variable {f : Form} {k A : ℕ} {F : O f} {X : ℝ}

def cost := 9 + 4 * sieveCost

lemma cost_pos : 0 < cost := by
  have := sieveCost_nonneg
  unfold cost
  positivity

lemma axis_error (hF : Admissible k F A) (hX : 1 ≤ X) :
    (2 * (denom f F : ℝ) + 1)^2 ≤
      9 * (denom f F : ℝ)^(2*k+7) * X^(3/2 : ℝ) := by
  have hd : (1 : ℝ) ≤ denom f F := by exact_mod_cast denom_pos _ hF.ne_zero
  have ht := Real.one_le_rpow hX (by norm_num : (0 : ℝ) ≤ 3/2)
  calc
    _ ≤ (3 * (denom f F : ℝ))^2 := by gcongr; linarith
    _ = 9 * (denom f F : ℝ)^2 * 1 := by ring
    _ ≤ _ := by gcongr; omega

lemma lift_error (hk : 0 < k) (hF : Admissible k F A) (hX : 1 ≤ X) :
    |(#(lifts k (X^(2*k)) F) : ℝ) - leading k F A * X^2| ≤
      cost * (denom f F : ℝ)^(2*k+7) * X^(3/2 : ℝ) := by
  have hx := lt_of_lt_of_le zero_lt_one hX
  refine (abs_sub_le _ _ _).trans ((add_le_add
    ((sample_error hk hF hx).trans (axis_error hF hX))
    (all_charts_error hF hx)).trans_eq ?_)
  rw [cost,add_mul,add_mul]

def contribution (k : ℕ) (F : O f) (A : ℕ) := leading k F A / multiplicity f k

lemma contribution_nonneg (hF : Admissible k F A) :
    0 ≤ contribution k F A := div_nonneg (leading_nonneg hF) (by positivity)

lemma contribution_pos (hk : 0 < k) (hF : Admissible k F A) {B : ℝ}
    (h : (points k B F).Nonempty) : 0 < contribution k F A := by
  have hm := multiplicity_pos f hk
  have hh : (lifts k B F).Nonempty :=
    card_pos.mp ((lifts_count hk hF B).symm ▸ Nat.mul_pos (card_pos.mpr h) hm)
  exact div_pos (leading_pos hF (chart_exists hk hF hh)) (by positivity)

theorem power_class_error (hk : 0 < k) (hF : Admissible k F A) (hX : 1 ≤ X) :
    |(#(points k (X^(2*k)) F) : ℝ) - contribution k F A * X^2| ≤
      cost * (base f : ℝ)^((k+2)*(2*k+7)) * X^(3/2 : ℝ) := by
  have hm : (1 : ℝ) ≤ multiplicity f k := by exact_mod_cast multiplicity_pos f hk
  have hp := lt_of_lt_of_le zero_lt_one hm
  have hd : (denom f F : ℝ) ≤ (base f : ℝ)^(k+2) := by exact_mod_cast denominator_bound hF
  have hh := lift_error hk hF hX
  rw [lifts_count hk hF,Nat.cast_mul] at hh
  have hc := cost_pos
  have hx := lt_of_lt_of_le zero_lt_one hX
  have he (a b : ℝ) : a - b / multiplicity f k =
      (a * multiplicity f k - b) / multiplicity f k := by
    rw [sub_div,mul_div_cancel_right₀ _ hp.ne']
  rw [contribution,div_mul_eq_mul_div,he,abs_div,abs_of_pos hp,
      pow_mul (base f : ℝ)]
  exact (div_le_self (abs_nonneg _) hm).trans (hh.trans (by gcongr))

end DihedralPoints
