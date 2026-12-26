module

public import TruthMines.Results.HybridDensity.Statement
public import TruthMines.Results.HybridDensity.Euler
public import TruthMines.Results.HybridDensity.MeanSquare
public import TruthMines.Results.HybridDensity.Gram
import Mathlib.Analysis.PSeries

/-! # Energy of the original coefficients and of the detector -/

@[expose] public noncomputable section

namespace TruthMines.Results.HybridDensity

open ArithmeticFunction Finset Complex

variable {d : ℕ} {F : Family d}

def remainderCoeff (a b : ArithmeticFunction ℂ) (X : ℝ) (n : ℕ) : ℂ :=
  if n = 1 then 0 else (a * trunc b X) n

theorem trunc_product_small {a b : ArithmeticFunction ℂ} (hab : a * b = 1) {X : ℝ}
    {n : ℕ} (hn : (n : ℝ) ≤ X) :
    (a * trunc b X) n = (1 : ArithmeticFunction ℂ) n := by
  rw [← hab, mul_apply, mul_apply]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨he, hne⟩ := Nat.mem_divisorsAntidiagonal.mp hi
  have hi' : i.2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) ⟨i.1, he.symm.trans (mul_comm _ _)⟩
  have hle : (i.2 : ℝ) ≤ X := le_trans (by exact_mod_cast hi') hn
  simp [trunc, hle]

theorem remainder_small {a b : ArithmeticFunction ℂ} (hab : a * b = 1) {X : ℝ}
    {n : ℕ} (hn : (n : ℝ) ≤ X) : remainderCoeff a b X n = 0 := by
  rw [remainderCoeff, trunc_product_small hab hn, one_apply]
  split <;> simp

theorem Family.Admissible.mean (h : F.Admissible) : finiteMean (absolute F.a) :=
  h.second

theorem Family.Admissible.invMean (h : F.Admissible) : finiteMean (absolute F.b) := by
  intro δ hδ
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
    (h.mean.pow d δ hδ)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_inverse_le h.mult h.invMult h.inverse h.localDegree n) _

theorem Family.Admissible.energy_bound (h : F.Admissible) {δ : ℝ} (hδ : 0 < δ) :
    ∃ E : ℝ, 1 ≤ E ∧ (∀ N : ℕ, energy F.a δ N ≤ E) ∧
      ∀ (X : ℝ) (N : ℕ), energy (remainderCoeff F.a F.b X) δ N ≤ E := by
  let A := absolute F.a ^ (d + 1)
  let B := ∑' n : ℕ, ‖F.a n‖ ^ 2 / (n : ℝ) ^ (1 + δ)
  let C := ∑' n : ℕ, A n ^ 2 / (n : ℝ) ^ (1 + δ)
  refine ⟨max 1 (max B C), le_max_left _ _, ?_, ?_⟩
  · intro N
    exact (Summable.sum_le_tsum (Icc 1 N) (fun _ _ => by positivity) (h.second δ hδ)).trans
      ((le_max_left B C).trans (le_max_right _ _))
  · intro X N
    have hs : finiteMean A := h.mean.pow _
    refine le_trans ?_ ((le_max_right B C).trans (le_max_right _ _))
    refine le_trans ?_ (Summable.sum_le_tsum (Icc 1 N) (fun _ _ => by positivity) (hs δ hδ))
    refine Finset.sum_le_sum fun n _ => ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
    rw [remainderCoeff]
    split
    · rw [norm_zero]
      exact absolute_pow_nonneg _ _ _
    · exact norm_product_trunc h.mult h.invMult h.inverse h.localDegree X n

theorem summable_weight_two {a : ArithmeticFunction ℂ} (h : finiteMean (absolute a)) :
    Summable (fun n : ℕ => ‖a n‖ / (n : ℝ) ^ 2) := by
  have hs := h 1 one_pos
  norm_num [absolute_apply] at hs
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun n => ?_)
    (hs.add (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))))
  simp only [← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith [sq_nonneg (‖a n‖ - 1)]

end TruthMines.Results.HybridDensity

