module

public import TruthMines.ManyAdder.Induction
public import TruthMines.ManyAdder.Uniform

/-!
# Rényi entropy below order one for any number of binary vectors
-/

@[expose] public section

noncomputable section

namespace TruthMines.ManyAdder

open Finset Function Real
open scoped Classical

variable {h n : ℕ}

/-- The Rényi entropy in nats of the coordinatewise integer sum of the
independent words. At order zero use the logarithm of the support size. -/
def sumEntropy (a : ℝ) (p : Laws h n) : ℝ :=
  if a = 0 then log ((univ.filter fun s ↦ 0 < mass (weights p) s).card : ℝ)
  else log (∑ s, mass (weights p) s ^ a) / (1 - a)

private theorem exists_pos (p : Laws h n) : ∃ s, 0 < mass (weights p) s := by
  by_contra! h
  exact one_pos.not_ge ((mass_total (weights_valid p)).symm.trans_le
    (sum_nonpos (fun s _ ↦ h s)))

theorem fair_entropy (h n : ℕ) {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) :
    sumEntropy a (fair h n) = n * (log (binPowers h a (1/2)) / (1-a)) := by
  rw [sumEntropy]
  split
  next he =>
    subst a
    have hs : (univ.filter fun s ↦ 0 < mass (weights (fair h n)) s) = univ :=
      filter_true_of_mem fun s _ ↦ fair_mass_pos s
    rw [hs, card_univ, Fintype.card_fun, Fintype.card_fin n, Nat.cast_pow, log_pow]
    simp [binPowers]
  next =>
    rw [fair_power_sum, log_pow, mul_div_assoc]

/-- Gu's Conjecture 5.4 for orders below one, allowing different input laws.
There is no independence hypothesis on the coordinates within a word. -/
theorem uniform_maximizes (p : Laws h n) (hh : 0 < h) {a : ℝ} (ha : 0 ≤ a) (hu : a < 1) :
    sumEntropy a p ≤ sumEntropy a (fair h n) := by
  obtain ⟨s, hs⟩ := exists_pos p
  by_cases he : a = 0
  · have hf : (univ.filter fun t ↦ 0 < mass (weights (fair h n)) t) = univ :=
      filter_true_of_mem fun t _ ↦ fair_mass_pos t
    simp only [sumEntropy, he, ite_true, hf]
    exact log_le_log (by exact_mod_cast card_pos.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, hs⟩⟩)
      (Nat.cast_le.mpr (card_le_univ _))
  have hp := weights_valid p
  have ht : 0 < ∑ t, mass (weights p) t ^ a :=
    sum_pos' (fun t _ ↦ rpow_nonneg (mass_nonneg hp t) _)
      ⟨s, mem_univ _, rpow_pos_of_pos hs a⟩
  simp only [sumEntropy, he, ite_false, fair_power_sum]
  exact div_le_div_of_nonneg_right
    (log_le_log ht (power_sum hh (lt_of_le_of_ne ha (Ne.symm he)) hu hp)) (sub_pos.mpr hu).le

end TruthMines.ManyAdder
