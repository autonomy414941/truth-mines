module

public import TruthMines.Results.IntegralTwists.Statement
public import TruthMines.Results.IntegralTwists.PairSum

/-!
# Balancing the extraction cutoff

Put r = k/n and a = 1 + max(1,r). Writing X = T^b, the choice
b = a + k - 1 - r matches X T^(r-(k-1)) from the tails with T^a
from the collisions. The sieve term (X T^r)^(1/k) is smaller.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists


lemma balance_gt {k r : ℝ} (hg : r < k-1) : cost r < balance k r := by
  unfold balance
  linarith

theorem balance_errors {k r ε : ℝ} (hk : 2 ≤ k) (hr : 0 < r)
    (hg : r < k-1) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ r ≤ (k-1)-δ ∧ r*(1+δ) < k-1 ∧ ∀ T : ℝ, 1 ≤ T →
      let X := T^(balance k r)
      let E := T^(cost r + ε)
      T + (X * T^r)^(1/k+δ) ≤ 2*E ∧
      X * T^(r-((k-1)-δ)) ≤ E ∧
      X^δ * T^(cost r+δ) ≤ E ∧
      X^(1+δ) * T^(r*(1+δ)-(k-1)) ≤ E := by
  have ha := cost_two r
  let δ := min ((k-1-r)/(2*(1+r))) (ε/(cost r+k))
  have hd : 0 < δ := lt_min (div_pos (by linarith) (by positivity))
    (div_pos he (by linarith))
  have hd' : δ * (2*(1+r)) ≤ k-1-r :=
    (le_div_iff₀ (by positivity)).mp (min_le_left ..)
  have he' : δ * (cost r+k) ≤ ε :=
    (le_div_iff₀ (by linarith : 0 < cost r+k)).mp (min_le_right ..)
  have hu : δ ≤ ε := (le_mul_of_one_le_right hd.le (by linarith : 1 ≤ cost r+k)).trans he'
  have hv := mul_pos hd hr
  have hs : (cost r + (k-1))/k ≤ cost r := by
    rw [div_le_iff₀ (by linarith : 0 < k)]
    nlinarith
  refine ⟨δ,hd,by linarith,by linarith,?_⟩
  intro T hT
  have ht := zero_lt_one.trans_le hT
  dsimp only
  unfold balance
  rw [← rpow_add ht,sub_add_cancel,← rpow_mul ht.le,← rpow_add ht,
    ← rpow_mul ht.le,← rpow_add ht,← rpow_mul ht.le,← rpow_add ht,two_mul]
  refine ⟨add_le_add ((rpow_one T).symm.le.trans
    (rpow_le_rpow_of_exponent_le hT (by linarith))) ?_,?_,?_,?_⟩ <;>
    apply rpow_le_rpow_of_exponent_le hT
  · rw [mul_add,mul_one_div]
    linarith
  · linarith
  · linarith
  · linarith

end IntegralTwists
