module

public import TruthMines.Results.ManyAdder.Statement
import TruthMines.Results.ManyAdder.Induction
import TruthMines.Results.ManyAdder.Uniform

/-!
# Proofs for Rényi entropy below order one for any number of binary vectors
-/

noncomputable section

namespace TruthMines.Results.ManyAdder

open Finset Function Real
open scoped Classical

open TruthMines.Core.InformationTheory TruthMines.Core.InformationTheory.BinaryAdder

private theorem exists_pos {h n : ℕ} (p : Laws h n) : ∃ s, 0 < mass (weights p) s := by
  by_contra! h
  exact one_pos.not_ge ((mass_total (weights_valid p)).symm.trans_le
    (sum_nonpos (fun s _ ↦ h s)))

public theorem fair_entropy : Claim.fair_entropy := by
  intro h n a ha hu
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
public theorem uniform_maximizes : Claim.uniform_maximizes := by
  intro h n p hh a ha hu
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

end TruthMines.Results.ManyAdder

end
