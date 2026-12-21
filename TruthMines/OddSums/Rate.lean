module

public import TruthMines.OddSums.Balance

/-!
# A uniform rate bound for all odd subset sizes from three onwards
-/

@[expose] public section

noncomputable section

namespace TruthMines.OddSums

open Finset Function Real
open scoped Classical

open EvenSums TruthMines.Core.InformationTheory.SubsetSum

open Filter

variable {s : ℕ} {t R p r : ℝ}

theorem eventual_tests (hs : 2 ≤ s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h1 : p * log (base s) ≤ s * R) (h2 : (1-p)*log (budget s t) ≤ (s-1:ℝ) * R)
    (hr : R < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests (2*s-1) f → (Fintype.card A : ℝ) ≤ exp (n*r) := by
  let K := constant s t + 2 * labels s * budget s t
  have hb : 0 < budget s t := lt_of_lt_of_le zero_lt_one (budget_ge hs ht)
  have hl := labels_nonneg s
  have hc : 0 < K := add_pos_of_pos_of_nonneg (constant_pos _ ht) (by positivity)
  have hsp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  apply eventually_atTop.1
  filter_upwards [BinarySidon.exponential_decay s (mul_pos hsp (sub_pos.mpr hr))
    (inv_pos.mpr hc)] with n hn
  intro A _ f hf
  by_cases hm : (Fintype.card A : ℝ) ≤ exp (n*R)
  · exact hm.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr.le (Nat.cast_nonneg _)))
  have hh : K * ((n:ℝ)+1)^s ≤ exp (n * (s * (r-R))) := by
    rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
      inv_mul_eq_div, le_div_iff₀ hc, mul_comm] at hn
    exact hn
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  obtain ⟨a,b,he,h3,h4⟩ := split_length hs ht hp hp' h1 h2 n
  have hz : 2 * labels s * budget s t + coeff s b t ^ s ≤ K * ((n:ℝ)+1)^s := by
    have hg := poly_bound (s := s) ht (show b ≤ n by omega)
    have hma := mass_pos s t
    have hn' := mul_le_mul_of_nonneg_left (one_le_pow₀ (by simp : (1:ℝ) ≤ n+1) (n := s))
      (show 0 ≤ 2 * labels s * budget s t by positivity)
    unfold K
    linarith [show 0 ≤ 2 * labels s * mass s t by positivity]
  refine le_trans (b := (2 * labels s * budget s t + coeff s b t ^ s) * exp (n*R)^s) ?_ ?_
  · subst n
    exact above hs ht hf (exp_pos _) (lt_of_not_ge hm) h3 h4
  refine (mul_le_mul_of_nonneg_right (hz.trans hh) (by positivity)).trans_eq ?_
  rw [← exp_nat_mul, ← exp_nat_mul, ← exp_add]
  congr 1
  ring

/-- Upper rate in nats for identifying any 2s−1 defective items from
nonadaptive tests that report ordinary integer counts. -/
def oddBound (s : ℕ) (t : ℝ) :=
  log (base s) * log (budget s t) /
    (s * log (budget s t) + ((s:ℝ)-1) * log (base s))

theorem odd_design_rate (hs : 2 ≤ s) (ht : 0 ≤ t) (hr : oddBound s t < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Word n),
      Tests (2*s-1) f → (Fintype.card A : ℝ) ≤ exp (n*r) := by
  let X := log (base s)
  let Y := log (budget s t)
  have hx : 0 < X := log_pos (base_gt hs)
  have hy : 0 ≤ Y := log_nonneg (budget_ge hs ht)
  have hh : (2:ℝ) ≤ s := by exact_mod_cast hs
  have h' : 0 < (s:ℝ)-1 := by linarith
  have hz : 0 < s*Y + ((s:ℝ)-1)*X := by positivity
  have hp : (s:ℝ)*Y / (s*Y + ((s:ℝ)-1)*X) ≤ 1 :=
    (div_le_one hz).mpr (le_add_of_nonneg_right (by positivity))
  refine eventual_tests hs ht (div_nonneg (by positivity) hz.le) hp ?_ ?_ hr
  · change _ * X ≤ s * (X*Y / (s*Y + ((s:ℝ)-1)*X))
    exact le_of_eq (by ring)
  · change _ * Y ≤ ((s:ℝ)-1) * (X*Y / (s*Y + ((s:ℝ)-1)*X))
    exact le_of_eq (by field_simp; ring)

end TruthMines.OddSums
