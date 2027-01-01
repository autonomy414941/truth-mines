module

public import TruthMines.Results.RoundAverage.Decoder

/-!
# Precision for short-word tests and the local comparison
-/

@[expose] public section

namespace TruthMines.Results.RoundAverage

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {x y w u U V : Bits} {p : Parameter} {i j k l m n N R M r s d : ℕ}
variable {a b c t δ ε E H B L K A S X Y : ℝ} {z v q α β γ : ℂ}
variable {P Q : Experiment Bits} {f g : Test} {σ τ : Sym}

def impact (p : Parameter) (m : ℕ) := (rate p)⁻¹ * m
def magnitude (p : Parameter) (m : ℕ) := (rate p)⁻¹ ^ 2 * m
def logCost (p : Parameter) (m : ℕ) := 10^6*magnitude p m
def tolerance (p : Parameter) (m : ℕ) := exp (-logCost p m)
def depthCost (p : Parameter) (m : ℕ) := 10*impact p m

lemma impact_lower (p : Parameter) (m : ℕ) : (m:ℝ) ≤ impact p m :=
  le_mul_of_one_le_left (Nat.cast_nonneg _) (one_le_inv₀ (rate_pos _)|>.mpr (rate_lt p).le)

lemma magnitude_lower (p : Parameter) (m : ℕ) : impact p m ≤ magnitude p m := by
  rw [magnitude,sq,impact, mul_assoc]
  have hp := rate_pos p
  exact le_mul_of_one_le_left (by positivity) ((one_le_inv₀ hp).mpr (rate_lt p).le)

lemma cost_lower (p : Parameter) (m : ℕ) : 100*m ≤ logCost p m := by
  unfold logCost
  linarith [impact_lower p m,magnitude_lower p m,(Nat.cast_nonneg (α := ℝ) m)]

lemma inverse_power (p : Parameter) (hm : 192 ≤ (m:ℝ)) :
    (rate p)⁻¹ ^ (m+1) ≤ exp (2*impact p m) := by
  have hp := rate_pos p
  refine (power_exp _ (by positivity) _).trans (exp_le_exp.mpr ?_)
  rw [Nat.cast_succ,impact]
  nlinarith [inv_pos.mpr hp]

lemma unit_slack (hm : 192 ≤ (m:ℝ)) : 8 ≤ exp m := by linarith [add_one_le_exp (m:ℝ)]

lemma accuracy (p : Parameter) (hm : 192 ≤ (m:ℝ)) :
    Accuracy p (m+1) (depthCost p m) (4*tolerance p m) := by
  have hp := rate_pos p
  have hu := impact_lower p m
  have hv := magnitude_lower p m
  have he := unit_slack hm
  have hi := inverse_power p hm
  refine ⟨by unfold tolerance; positivity,by rw [depthCost]; linarith,?_,?_⟩
  · refine (mul_le_mul (by linarith : 2 ≤ exp m) hi (by positivity) (exp_pos _).le).trans ?_
    rw [← exp_add,exp_le_exp,depthCost]
    linarith
  have hh : (2:ℝ)^(m+1) ≤ exp (3*m) :=
    (power_exp 2 (by norm_num) _).trans (exp_le_exp.mpr (by rw [Nat.cast_succ]; linarith))
  rw [← div_lt_iff₀' (by positivity : 0 < rate p ^ (m+1)),div_eq_mul_inv,← inv_pow,
    show (2:ℝ)^(m+1)*2*(4*tolerance p m) = (2:ℝ)^(m+1)*8*tolerance p m by ring]
  refine lt_of_le_of_lt (mul_le_mul
    (mul_le_mul_of_nonneg_right (mul_le_mul hh he (by norm_num) (exp_pos _).le)
      (by unfold tolerance; positivity : 0 ≤ tolerance p m)) hi (by positivity)
    (by unfold tolerance; positivity)) ?_
  rw [tolerance,← exp_add,← exp_add,← exp_add,exp_lt_exp,logCost]
  rw [show -(8000*depthCost p m/rate p) = -80000*magnitude p m by
    unfold depthCost magnitude impact
    ring]
  linarith

lemma tolerance_small (p : Parameter) (hm : 192 ≤ (m:ℝ)) :
    tolerance p m ≤ gap m / 32 := by
  refine le_trans ?_ (precision_cost (by linarith : 32 ≤ (m:ℝ)) le_rfl)
  rw [tolerance,exp_le_exp]
  linarith [cost_lower p m]

lemma precision_small (m : ℕ) : precision m ≤ exp (-(m:ℝ)/2) := by
  rw [precision,neg_div,exp_neg]
  refine inv_anti₀ (exp_pos _) ?_
  rw [show (m:ℝ)/2 = (m:ℝ)*(1/2) by ring,exp_nat_mul]
  exact pow_le_pow_left₀ (exp_pos _).le
    ((le_log_iff_exp_le (by norm_num : (0:ℝ) < 2)).mp (by linarith [log_two_gt_d9])) _

lemma tiny_gap (m : ℕ) : gap m / 32 ≤ exp (-(m:ℝ)/2) := by
  refine le_trans ?_ (precision_small m)
  exact (div_le_self (gap_pos _).le (by norm_num)).trans
    (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) (by norm_num) _))

end

end TruthMines.Results.RoundAverage
