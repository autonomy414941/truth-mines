module

public import TruthMines.Results.CompressionRate.Paths

/-!
# Discarding all messages above the budget

An overrun by more than b per block costs a factor at most exp(−Cnb²).
Choose C so that even after summing over all messages the discarded
weight is at most the initial total weight.
-/

@[expose] public section

namespace TruthMines.Results.CompressionRate

open Finset Real

noncomputable section

variable {X Z : Type*} [Fintype X] [DecidableEq X] [Fintype Z]
    {F : Finset (Finset X)} {n : ℕ} {a b C : ℝ}

def Capped (s : Fin n → Obs F) (p : Fin n → Option (Finset X)) (budget : ℝ)
    (u g : Word X n) : Prop :=
  (cost u : ℝ) ≤ budget ∧ ∀ i, Accept (s i) (p i) (u i) (g i)

instance (s : Fin n → Obs F) (p : Fin n → Option (Finset X)) (budget : ℝ)
    (u g : Word X n) : Decidable (Capped s p budget u g) := by
  unfold Capped
  infer_instance

omit [DecidableEq X] in
theorem card_word_le (X : Type*) [Fintype X] (n : ℕ) :
    (Fintype.card (Word X n) : ℝ) ≤ exp (n * Fintype.card X) := by
  unfold Word
  rw [Fintype.card_pi_const, Fintype.card_finset, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_ofNat, exp_nat_mul]
  have h2 : (2 : ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]
  apply pow_le_pow_left₀ (by positivity)
  simpa only [← exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) h2 (Fintype.card X)

private theorem tail {m : ℝ} (hn : 0 < (n : ℝ)) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hcost : n * (a + b) < m) :
    potential (C / n) (m - n * a) ≤ exp (-(n * (C * b^2))) := by
  have he : n * b ≤ max (m - n * a) 0 := le_max_of_le_left (by linarith)
  unfold potential
  rw [neg_mul, exp_le_exp, neg_le_neg_iff]
  calc
    _ = C / n * (n * b)^2 := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 2) (by positivity)

omit [Fintype X] in
private theorem word_term (hn : 0 < (n : ℝ)) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (s : Fin n → Obs F) (p : Fin n → Option (Finset X)) (u g : Word X n)
    {w : ℝ} (hw : 0 ≤ w) :
    (if ∀ i, Accept (s i) (p i) (u i) (g i) then
      w * potential (C / n) (0 + (cost u - n * a)) else 0) ≤
    (if Capped s p (n * (a + b)) u g then w else 0) + w * exp (-(n * (C * b^2))) := by
  rw [zero_add]
  by_cases hit : ∀ i, Accept (s i) (p i) (u i) (g i)
  · rw [ite_eq_left hit]
    by_cases h : (cost u : ℝ) ≤ n * (a + b)
    · rw [ite_eq_left (show Capped s p (n * (a + b)) u g from ⟨h, hit⟩)]
      exact le_add_of_le_of_nonneg
        (mul_le_of_le_one_right hw (potential_le_one (by positivity) _)) (by positivity)
    exact le_add_of_nonneg_of_le (by split <;> simp [hw])
      (mul_le_mul_of_nonneg_left (tail hn hb hC (lt_of_not_ge h)) hw)
  · rw [ite_eq_right hit]
    exact add_nonneg (by split <;> simp [hw]) (by positivity)

theorem drop_tail (hn : 0 < (n : ℝ)) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hscale : Fintype.card X ≤ C * b^2)
    (s : Z → Fin n → Obs F) (p : Z → Fin n → Option (Finset X))
    (w : Z → ℝ) (hw : ∀ z, 0 ≤ w z) (D : Word X n → Word X n) :
    paths s p w a (C / n) 0 D ≤
      (∑ u, ∑ z, if Capped (s z) (p z) (n * (a + b)) u (D u) then w z else 0) + ∑ z, w z := by
  have hc : (Fintype.card (Word X n) : ℝ) ≤ exp (n * (C * b^2)) :=
    (card_word_le X n).trans (exp_le_exp.2 (mul_le_mul_of_nonneg_left hscale hn.le))
  apply le_trans (sum_le_sum (s := univ) (fun u _ =>
    sum_le_sum (s := univ) (fun z _ => word_term (a := a) hn hb hC (s z) (p z) u (D u) (hw z))))
  simp only [sum_add_distrib]
  apply add_le_add (le_refl _)
  rw [sum_const, nsmul_eq_mul, card_univ, ← sum_mul, mul_left_comm, exp_neg,
    ← div_eq_mul_inv]
  exact mul_le_of_le_one_right (sum_nonneg fun _ _ => hw _) ((div_le_one (exp_pos _)).2 hc)

end

end TruthMines.Results.CompressionRate
