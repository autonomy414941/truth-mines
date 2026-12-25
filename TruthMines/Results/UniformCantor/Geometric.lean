module

public import TruthMines.Results.UniformCantor.Moments
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Int.Interval

/-!
# Geometric weights for integer-valued outputs
-/

@[expose] public noncomputable section

namespace TruthMines.Results.UniformCantor

open scoped Classical
open Finset

open Real

private theorem finite_geometric (k : ℝ) (m : ℕ) :
    (∑ j ∈ Icc (-(m:ℤ)) m, exp (-|(j:ℝ)| / k)) * (exp (1/k)-1) =
      exp (1/k)+1-2*exp (-(m:ℝ)/k) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    have he : Icc (-((m+1:ℕ):ℤ)) ((m+1:ℕ):ℤ) =
        insert (-((m+1:ℕ):ℤ)) (insert ((m+1:ℕ):ℤ) (Icc (-(m:ℤ)) m)) := by
      ext i
      simp only [mem_Icc,mem_insert]
      omega
    rw [he,sum_insert (by simp only [mem_Icc,mem_insert]; omega),
      sum_insert (by simp only [mem_Icc]; omega)]
    push_cast
    rw [abs_neg,abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)+1)]
    have hx : exp (-((m:ℝ)+1)/k) * exp (1/k) = exp (-(m:ℝ)/k) := by
      rw [← exp_add]; congr 1; ring
    linear_combination ih + 2*hx

/-- A sufficient condition for the weights with offset c and scale k
to sum to at most one on any finite set of integers. -/
theorem geometric {c k : ℝ} (hk : 0 < k)
    (hc : 2 ≤ (exp c - 1) * (exp (1/k) - 1)) (s : Finset ℤ) :
    ∑ j ∈ s, exp (-(c + |(j:ℝ)|/k)) ≤ 1 := by
  let m := s.sup Int.natAbs
  have hs : s ⊆ Icc (-(m:ℤ)) m := by
    intro i hi
    have hm : i.natAbs ≤ m := le_sup (f := Int.natAbs) hi
    rw [mem_Icc]; omega
  have he : 0 < exp (1/k)-1 := sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))
  apply le_of_mul_le_mul_left _ (exp_pos c)
  rw [mul_one,mul_sum]
  have hw (j : ℤ) : exp c * exp (-(c + |(j:ℝ)|/k)) = exp (-|(j:ℝ)|/k) := by
    rw [← exp_add]; congr 1; ring
  simp_rw [hw]
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => (exp_pos _).le)).trans ?_
  apply le_of_mul_le_mul_right _ he
  rw [finite_geometric]
  linarith only [hc,exp_pos (-(m:ℝ)/k)]

theorem wide {k : ℝ} (hk : 1 ≤ k) (s : Finset ℤ) :
    ∑ j ∈ s, exp (-(log k + 2 + |(j:ℝ)|/k)) ≤ 1 := by
  have hp := zero_lt_one.trans_le hk
  apply geometric hp
  have h₁ : 2*k ≤ exp (log k+2) - 1 := by
    rw [exp_add,exp_log hp]
    linarith only [hk,mul_le_mul_of_nonneg_left (add_one_le_exp 2) hp.le]
  have h₂ : 1/k ≤ exp (1/k)-1 := by linarith only [add_one_le_exp (1/k)]
  exact le_trans (by field_simp; exact le_rfl) (mul_le_mul h₁ h₂ (by positivity)
    (by linarith only [h₁,hk]))

theorem narrow {w : ℝ} (hw : 0 < w) (s : Finset ℤ) :
    ∑ j ∈ s, exp (-(8*w + |(j:ℝ)|/√w)) ≤ 1 := by
  apply geometric (sqrt_pos.mpr hw)
  have h₁ : 8*w ≤ exp (8*w)-1 := by linarith only [add_one_le_exp (8*w)]
  let t := 1/√w
  have ht : 0 ≤ t := by unfold t; positivity
  have h₂ : (1/√w/2)^2 ≤ exp (1/√w)-1 := by
    have he : exp (1/√w) = exp (t/2)^2 := by rw [sq,← exp_add,add_halves]
    rw [he]
    nlinarith only [ht,pow_le_pow_left₀ (by positivity) (add_one_le_exp (t/2)) 2]
  refine le_trans ?_ (mul_le_mul h₁ h₂ (sq_nonneg _) (by linarith))
  rw [div_pow,div_pow,sq_sqrt hw.le]
  field_simp
  norm_num

end TruthMines.Results.UniformCantor
