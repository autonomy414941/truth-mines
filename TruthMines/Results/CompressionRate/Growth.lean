module

public import TruthMines.Results.CompressionRate.Cutoff

/-!
# Growth of the weighted success bound

For words with a positive fraction of large domains, the total bonus
is linear in the word length. The designated positions and the cost
potential together subtract a constant from the logarithm.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

open Filter

noncomputable section

variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ} {F : Finset (Finset X)}

theorem eventually_mul_gt {b : ℝ} (hb : 0 < b) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, A < n * b := by
  obtain ⟨N, hN⟩ := exists_nat_gt (A / b)
  filter_upwards [eventually_ge_atTop N] with n hn
  exact (div_lt_iff₀ hb).1 (hN.trans_le (by exact_mod_cast hn))

/-- The exponentially many weighted successes eventually suffice for
rounding, even after subtracting the discarded tail. -/
theorem eventually_enough {η : ℝ} (hη : 0 < η) (A E : ℝ) :
    ∀ᶠ n : ℕ in atTop, 2 * (n * A) + 4 ≤ exp (n * η - E) := by
  have hpos : 0 < η / 4 := by positivity
  filter_upwards [eventually_mul_gt (half_pos hη) E,
    eventually_mul_gt (sq_pos_of_pos hpos) (2 * A + 4), eventually_ge_atTop 1] with n he hn h1
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast h1
  have hq : (n : ℝ) * (η / 4) ≤ exp (n * (η / 4)) := by
    linarith [add_one_le_exp ((n : ℝ) * (η / 4))]
  calc
    _ ≤ (n : ℝ) * (2 * A + 4) := by linarith
    _ ≤ (n : ℝ) * (n * (η / 4)^2) := mul_le_mul_of_nonneg_left hn.le (Nat.cast_nonneg _)
    _ = ((n : ℝ) * (η / 4)) ^ 2 := by ring
    _ ≤ exp (n * (η / 4)) ^ 2 := pow_le_pow_left₀ (by positivity) hq _
    _ ≤ _ := by
      rw [sq, ← exp_add, exp_le_exp]
      linarith

/-- An upper bound for the logarithm to base two of the number of inputs
times the number of possible messages, divided by the word length. -/
def width (F : Finset (Finset X)) : ℝ := Fintype.card (Obs F) + (Fintype.card X : ℝ)

omit [DecidableEq X] in
theorem width_nonneg (F : Finset (Finset X)) : 0 ≤ width F := by unfold width; positivity

omit [DecidableEq X] in
theorem width_bound {Z : Type*} [Fintype Z] (hz : Z ↪ (Fin n → Obs F)) :
    (Fintype.card Z : ℝ) * Fintype.card (Word X n) ≤ exp (log 2 * (n * width F)) := by
  have hc : Fintype.card Z ≤ Fintype.card (Fin n → Obs F) := Fintype.card_le_of_embedding hz
  let k := Fintype.card (Obs F)
  have hl : k ≤ 2 ^ k := (Nat.lt_two_pow_self (n := k)).le
  have he : log 2 * (n * width F) =
      (n : ℝ) * (k * log 2) + n * (Fintype.card X * log 2) := by
    unfold width k
    ring
  apply le_trans (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hc) (Nat.cast_nonneg _))
  unfold Word
  rw [he, exp_add, exp_nat_mul, exp_nat_mul, exp_nat_mul, exp_nat_mul, exp_log (by norm_num),
    Fintype.card_pi_const, Fintype.card_pi_const, Fintype.card_finset]
  push_cast
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hl) _

/-- Net exponent of the product estimate after accounting for all
ordinary and forced positions and all tangent errors. -/
theorem net_gain (s : Fin n → Obs F) (p : Fin n → Option (Finset X)) {δ c a C K η : ℝ}
    (hn : 0 < (n : ℝ)) (hc : 0 ≤ c) (hk : 0 ≤ K) (hη : η = δ * c / 2)
    (hs : (n : ℝ) * δ ≤ (large s).card)
    (hp : (forced p).card ≤ Fintype.card (Finset X) + 1) :
    n * η - (C * (Fintype.card X + a)^2 + (Fintype.card (Finset X) + 1 : ℝ) * K) ≤
      ∑ i, (charge c η K (s i) (p i) - C / n * (Fintype.card X + a)^2) := by
  have hbonus : ∑ i, bonus c (s i) = (large s).card * c := by
    unfold bonus large
    rw [← sum_filter, sum_const, nsmul_eq_mul]
  have hcharge : ∑ i, (if p i = none then (0 : ℝ) else K) = (forced p).card * K := by
    simp only [← ite_not (p _ = none), ← sum_filter, sum_const, nsmul_eq_mul, forced]
  have hcost : (n : ℝ) * (C / n * (Fintype.card X + a)^2) =
      C * (Fintype.card X + a)^2 := by field_simp
  have hp' : ((forced p).card : ℝ) ≤ Fintype.card (Finset X) + (1 : ℝ) := by exact_mod_cast hp
  simp only [charge, sum_sub_distrib, hbonus, hcharge, sum_const, nsmul_eq_mul, card_univ,
    Fintype.card_fin, hcost]
  rw [hη]
  linarith [mul_le_mul_of_nonneg_right hs hc, mul_le_mul_of_nonneg_right hp' hk]

end

end TruthMines.Results.CompressionRate
