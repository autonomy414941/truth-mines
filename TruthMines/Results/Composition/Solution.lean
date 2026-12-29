module

import TruthMines.Core.Analysis.PolynomialExponentialDecay
public import TruthMines.Results.Composition.Statement
import TruthMines.Results.Composition.Packing
import TruthMines.Results.Composition.Head
import TruthMines.Results.Composition.Suffix
import TruthMines.Results.Composition.Generating

/-!
# Proofs for separable codes on the compositional channel
-/

noncomputable section

namespace TruthMines.Results.Composition

open Finset Function Real Filter
open scoped Classical
open EvenSums TruthMines.Core.InformationTheory.SubsetSum

section
variable {q s : ℕ} {t R p r : ℝ}

private def overhead (q s : ℕ) (t : ℝ) :=
  2 * labels s * partition q s t + constant s (4*t)

private theorem overhead_bound (hq : 2 ≤ q) (hs : 2 ≤ s) (ht : 0 ≤ t) {b n : ℕ} (hb : b ≤ n) :
    2 * labels s * partition q s t + (1 + coeff s b (4*t)^s) ≤
      overhead q s t * ((n:ℝ)+1)^s := by
  have hh := poly_bound (s := s) (show 0 ≤ 4*t by positivity) hb
  have hh' := one_le_pow₀ (by simp : (1:ℝ) ≤ n+1) (n := s)
  have := labels_nonneg s
  have := mass_pos s (4*t)
  have := zero_lt_one.trans_le (partition_ge hq hs ht)
  unfold overhead
  linarith [mul_le_mul_of_nonneg_left hh'
    (show 0 ≤ 2 * labels s * partition q s t by positivity),
    show 0 ≤ 2 * labels s * mass s (4*t) by positivity]

private theorem rate_at (hq : 2 ≤ q) (hs : 2 ≤ s) (ht : 0 ≤ t) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (h1 : p * log (inverseChance q s) ≤ s * R)
    (h2 : (1-p)*log (partition q s t) ≤ s * R) (hr : R < r) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Type) [Fintype A] (f : A → Column q n),
      Separates (2*s) f → (Fintype.card A : ℝ) ≤ exp (n*r) := by
  have hc : 0 < overhead q s t := by
    have := labels_nonneg s
    have := zero_lt_one.trans_le (partition_ge hq hs ht)
    exact add_pos_of_nonneg_of_pos (by positivity) (constant_pos _ (by positivity))
  have hsp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  apply eventually_atTop.1
  filter_upwards [TruthMines.Core.Analysis.eventually_pow_add_one_mul_exp_neg_le s (mul_pos hsp (sub_pos.mpr hr))
    (inv_pos.mpr hc)] with n hn
  intro A _ f hf
  obtain ⟨a,b,rfl,h3,h4⟩ := round_costs (prefix_gt hq hs).le (partition_ge hq hs ht)
    hp hp' h1 h2 n
  have he := finite_separation hq hs ht hf
  have hl := mul_le_mul_of_nonneg_left h4 (mul_nonneg (by norm_num : (0:ℝ) ≤ 2)
    (labels_nonneg s))
  have hu := mul_le_mul_of_nonneg_right h3 (show 0 ≤ 1+coeff s b (4*t) ^ s by
    unfold coeff loss; positivity)
  have hh := overhead_bound hq hs ht (Nat.le_add_left b a)
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _),
    inv_mul_eq_div, le_div_iff₀ hc, mul_comm] at hn
  apply le_of_pow_le_pow_left₀ (show s ≠ 0 by omega) (by positivity)
  refine (he.trans (add_le_add hl hu)).trans (le_trans (le_of_eq (by ring))
    ((mul_le_mul_of_nonneg_right (hh.trans hn) (exp_pos _).le).trans_eq ?_))
  rw [← exp_add,← exp_nat_mul]
  congr 1
  ring

end

/-- For every even number 2s ≥ 4 of active items and every alphabet
size q ≥ 2, all rates above the stated bound in nats are impossible. -/
public theorem compositional_rate : Claim.compositional_rate := by
  intro q s t r hq hs ht hr
  let X := log (inverseChance q s)
  let Y := log (partition q s t)
  have hx : 0 < X := log_pos (prefix_gt hq hs)
  have hy : 0 ≤ Y := log_nonneg (partition_ge hq hs ht)
  have hz : 0 < X+Y := by positivity
  have hsp : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  have he : (s:ℝ)*bound q s t = X * Y / (X+Y) := by
    change (s:ℝ) * (X*Y / ((X+Y)*s)) = _
    field_simp
  refine rate_at hq hs ht (div_nonneg hy hz.le) ((div_le_one hz).mpr (by linarith)) ?_ ?_ hr
  · rw [he]
    change Y/(X+Y) * X ≤ _
    exact le_of_eq (by ring)
  · rw [he]
    change (1-Y/(X+Y)) * Y ≤ _
    exact le_of_eq (by field_simp; ring)


section
variable {q : ℕ}

private theorem old_bound (hq : 10000 ≤ q) : 0.80 < benchmark q (2*q) := by
  refine lt_of_lt_of_le ?_ (entropy_lower (by omega : 2 ≤ q) (by omega : 2 ≤ 2*q))
  apply (lt_div_iff₀ (Nat.cast_pos.mpr (by omega : 0 < 2*q))).mpr
  push_cast
  linarith [benchmark_cost hq]

end

/-- At every alphabet size q ≥ 10000 the per-test entropy bound at
order 2q exceeds 0.80 nats, but the code rate is at most 0.74 nats. -/
public theorem compositional_gap : Claim.compositional_gap := by
  intro q hq
  have hp : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have he : 2 ≤ q := by omega
  refine ⟨old_bound hq, rate_at (p := 0.5815) (R := 0.7397) he he tilt_pos.le
    (by norm_num) (by norm_num) ?_ ?_ (by norm_num)⟩
  · linarith [head_cost hq]
  · linarith [suffix_cost he]

end TruthMines.Results.Composition
