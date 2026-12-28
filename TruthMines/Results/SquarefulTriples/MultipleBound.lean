module

public import TruthMines.Results.SquarefulTriples.ProductWeights

/-!
# A uniform one-sided bound and the residual recurrence

Dropping the negative contribution of the exact third-power correction
gives a convenient bound even for a short interval.
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Hyperbola

variable {p d : ℕ} {t : ℝ}

lemma unit_bound (ht : 0 ≤ t) : total (multiple 1) t ≤ majorant * t^((1:ℝ)/2) := by
  rcases le_or_gt 1 t with h|h
  · have hh := (abs_le.mp (squareful_estimate ht)).2
    have hu := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le h
      (show (1:ℝ)/5 ≤ 1/2 by norm_num)) cost_nonneg
    have hn (r : ℝ) : second*t^r ≤ 0 := mul_nonpos_of_nonpos_of_nonneg second_neg.le (by positivity)
    rw [majorant]
    linarith [hn (1/3),hn (1/2),show 0 ≤ t^((1:ℝ)/2) by positivity]
  rw [total_small _ h]
  exact mul_nonneg majorant_pos.le (by positivity)

theorem multiple_bound (hd : Squarefree d) (ht : 0 ≤ t) :
    total (multiple d) t ≤ majorant * weight mainWeight d * t^((1:ℝ)/2) := by
  refine induction_sqfree (P := fun d => ∀ t : ℝ, 0 ≤ t →
    total (multiple d) t ≤ majorant * weight mainWeight d * t^((1:ℝ)/2)) ?_ ?_ hd t ht
  · intro t ht; rw [weight_one,mul_one]; exact unit_bound ht
  · intro p d hp hc hd ih t ht
    rw [prime_recurrence hp hc,weight_mul _ hp (Nat.pos_of_ne_zero hd.ne_zero) hc]
    refine le_trans (sub_le_self _ (total_nonneg _ _)) ?_
    have h₁ := ih (t/(p:ℝ)^2) (by positivity)
    have h₂ := ih (t/(p:ℝ)^3) (by positivity)
    refine (add_le_add h₁ h₂).trans ?_
    rw [decay_scale _ _ ht,decay_scale _ _ ht]
    push_cast
    have hx := mul_le_mul_of_nonneg_left (decay_bound hp.pos
      (show (1:ℝ)/3 ≤ 1/2 by norm_num))
      (show 0 ≤ majorant * weight mainWeight d * t^((1:ℝ)/2) from
        mul_nonneg (mul_pos majorant_pos (main_pos d)).le (by positivity))
    linarith only [hx]

def discrepancy (d : ℕ) (t : ℝ) := total (multiple d) t -
  firstCoeff d * t^((1:ℝ)/2) - nextCoeff d * t^((1:ℝ)/3)

lemma discrepancy_step (hp : p.Prime) (hc : p.Coprime d) (hd : 0 < d) (ht : 0 ≤ t) :
    discrepancy (p*d) t = discrepancy d (t/(p:ℝ)^2) + discrepancy d (t/(p:ℝ)^3) -
      discrepancy (p*d) (t/(p:ℝ)^3) := by
  have he (r : ℝ) :
      (t/(p:ℝ)^2)^r + (t/(p:ℝ)^3)^r =
        localMass r p * (t^r + (t/(p:ℝ)^3)^r) := by
    rw [decay_scale _ _ ht,decay_scale _ _ ht,← add_mul]
    push_cast
    rw [localMass_eq hp.pos]
    ring
  unfold discrepancy firstCoeff nextCoeff
  rw [prime_recurrence hp hc,weight_mul _ hp hd hc,weight_mul _ hp hd hc]
  linear_combination
    leading * weight (localMass (1/2)) d * he (1/2) +
    second * weight (localMass (1/3)) d * he (1/3)

end SquarefulTriples.Hyperbola
