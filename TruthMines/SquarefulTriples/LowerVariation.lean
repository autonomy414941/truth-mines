import TruthMines.SquarefulTriples.MissingMass

/-!
# A quantitative obstruction to improved total variation

This concerns the sum of absolute errors over the squarefree labels.
It permits cancellation in the signed sum.
-/

open Filter Finset Real Topology

noncomputable section

namespace SquarefulTriples

variable {σ X : ℝ}

lemma Gap.lower_at_sixth_power (hX : 1 < X) (hσ : 0 ≤ σ) (hs : σ < 1/2)
    (hp : X/log X ≤ (#(block X) : ℝ)) :
    3/(8*π)*(X^6)^(5/12+σ/6)/log (X^6) ≤ ∑' f, error σ (X^6) f := by
  have hx : 0 < X := zero_lt_one.trans hX
  refine le_trans ?_ (error_sum hσ hs hX.le)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ X^σ * √(X^3) / (16*π)))
  have ht : (X^6)^(5/12+σ/6) = X * X^σ * √(X^3) := by
    rw [sqrt_eq_rpow,← rpow_natCast_mul hx.le,← rpow_natCast_mul hx.le,← rpow_one X]
    simp only [rpow_one]
    rw [mul_comm X (X^σ),← rpow_add_one hx.ne',← rpow_add hx]
    congr 1
    push_cast
    ring
  rw [ht,log_pow]
  push_cast
  ring_nf
  exact le_rfl

theorem lower_variation (hσ : 0 ≤ σ) (hs : σ < 1/2) :
    ∀ᶠ B : ℝ in atTop, 3/(8*π)*B^(5/12+σ/6)/log B ≤ ∑' f, error σ B f := by
  have ht := tendsto_rpow_atTop (show (0:ℝ) < 1/6 by norm_num)
  filter_upwards [eventually_gt_atTop 0,ht.eventually (eventually_gt_atTop 1),
    ht.eventually Gap.many_primes] with B hB hx hp
  have h := Gap.lower_at_sixth_power hx hσ hs hp
  rwa [← rpow_mul_natCast hB.le,show (1:ℝ)/6 * ↑(6:ℕ) = 1 by norm_num,rpow_one] at h

end SquarefulTriples
