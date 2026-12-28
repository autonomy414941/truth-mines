module

public import TruthMines.Results.SquarefulTriples.Statement
public import TruthMines.Results.SquarefulTriples.GridMobius
public import TruthMines.Results.SquarefulTriples.CoprimeZeta

/-!
# Positivity of the sieve multipliers

At the two main exponents the squarefree restriction contributes a
Möbius series at 3 and 2, respectively. Bounding the tail by the
Basel sum suffices for both signs.
-/

open Filter Finset Real Topology ArithmeticFunction

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {s : ℝ}

lemma mu_le (d : ℕ) : |(moebius d : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := d)

lemma factor_bound (s : ℝ) (d : ℕ) : |factor s d| ≤ 1/(d:ℝ)^s := by
  rw [factor,abs_div,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)^s)]
  exact div_le_div_of_nonneg_right (mu_le d) (by positivity)

lemma summable_factor (hs : 1 < s) : Summable (factor s) := by
  apply Summable.of_norm_bounded (Real.summable_one_div_nat_rpow.mpr hs)
  intro d
  rw [Real.norm_eq_abs]
  exact factor_bound _ _

lemma multiplier_pos (hs : 2 ≤ s) : 0 < multiplier s := by
  have hh (n : ℕ) : |factor s n| ≤ 1/(n:ℝ)^2 := by
    rcases eq_or_ne n 0 with rfl|hn
    · simp [factor]
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
    refine (factor_bound _ _).trans ?_
    rw [← rpow_two]
    exact one_div_le_one_div_of_le (by positivity) (rpow_le_rpow_of_exponent_le hn' hs)
  have he (n : ℕ) : 0 ≤ factor s n + 1/(n:ℝ)^2 := by linarith [(abs_le.mp (hh n)).1]
  have hu := summable_factor (show 1 < s by linarith)
  have ht := (hu.add hasSum_zeta_two.summable).sum_le_tsum {1} (fun n _ => he n)
  rw [hu.tsum_add hasSum_zeta_two.summable,hasSum_zeta_two.tsum_eq,sum_singleton] at ht
  have hf : factor s 1 = 1 := by simp [factor]
  change factor s 1 + 1/((1:ℕ):ℝ)^2 ≤ multiplier s + π^2/6 at ht
  rw [hf] at ht
  norm_num at ht
  nlinarith [pi_lt_d2,pi_pos]

end SquarefulTriples.Hyperbola
