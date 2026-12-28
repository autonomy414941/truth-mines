module

public import TruthMines.Results.SquarefulTriples.Uniform
public import TruthMines.Results.SquarefulTriples.Tail
public import TruthMines.Core.NumberTheory.Campana.LabelVariation

/-!
# Summing the local errors for small labels

Take the height to be `T^144`. Up to product `T` even a cubic bound on
the number of labels suffices for a normalized error of order `1/T`.
-/

open Finset Real
open TruthMines.Core.NumberTheory.Campana (labels_bound)

@[expose] public noncomputable section

namespace SquarefulTriples

variable {S : Finset Form} {T : ℝ}

lemma single_small (hT : 1 ≤ T) (f : Form) (hf : (f.weight : ℝ) ≤ T) :
    |mass (T ^ 36) f - f.coefficient| ≤ Form.cost / T ^ 4 := by
  have ht := zero_lt_one.trans_le hT
  have h := f.uniform (X := T ^ 36) (one_le_pow₀ hT)
  have he : (T ^ 36) ^ (3 / 2 : ℝ) = T ^ 54 := by
    simpa [← pow_mul] using TruthMines.Core.NumberTheory.Campana.power_scale 14 hT
  rw [he] at h
  have hc := Form.cost_pos
  unfold mass
  rw [div_sub' (by positivity), mul_comm _ f.coefficient, abs_div,
    abs_of_pos (by positivity : 0 < (T ^ 36) ^ 2)]
  calc
    _ ≤ (Form.cost * T ^ 14 * T ^ 54) / (T ^ 36) ^ 2 :=
      div_le_div_of_nonneg_right (h.trans (by gcongr)) (sq_nonneg _)
    _ = _ := by field_simp

lemma small (hT : 1 ≤ T) (hS : ∀ f ∈ S, (f.weight : ℝ) ≤ T) :
    ∑ f ∈ S, |mass (T ^ 36) f - f.coefficient| ≤ Form.cost / T := by
  have ht := zero_lt_one.trans_le hT
  have hc := Form.cost_pos
  refine (sum_le_sum (fun f hf => single_small hT f (hS f hf))).trans ?_
  rw [sum_const, nsmul_eq_mul]
  calc
    _ ≤ T ^ 3 * (Form.cost / T ^ 4) :=
      mul_le_mul_of_nonneg_right (labels_bound hT hS) (by positivity)
    _ = _ := by field_simp

end SquarefulTriples
