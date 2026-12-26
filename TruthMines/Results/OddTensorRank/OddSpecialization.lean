module

public import TruthMines.Results.OddTensorRank.Rectangular

/-!
# Consequence for equal odd formats

The leading coefficient in the upper bound for the excess in order
`2m+1` is at most `5/16` in units of `1/m`.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.OddTensorRank

variable {S : Type} [Fintype S] {m : ℕ}

private theorem uniform_gap (h : Fintype.card S = 2*m+1) :
    imbalance (fun _ : S => (1:ℝ)/(2*m+1)) = 1/(2*(2*m+1)) := by
  have hn : (0:ℝ) < 2*m+1 := by positivity
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq
    (show m ≤ (univ : Finset S).card by rw [card_univ,h]; omega)
  apply le_antisymm
  · refine (gap_le _ s).trans ?_
    rw [sum_const,hs,nsmul_eq_mul,abs_le]
    constructor <;> field_simp <;> linarith
  apply le_inf'
  intro u _
  rw [sum_const,nsmul_eq_mul,le_abs]
  by_cases hu : u.card ≤ m
  · left
    field_simp
    linarith [show (u.card:ℝ) ≤ m by exact_mod_cast hu]
  · right
    field_simp
    linarith [show (m:ℝ)+1 ≤ u.card by exact_mod_cast (show m+1 ≤ u.card by omega)]

/-- A sharper quantitative bound for odd-order tensors, over any field. -/
theorem odd_expansion {K : Type} [Field K] {A : S → Type} [∀ i, Fintype (A i)]
    (h : Fintype.card S = 2*m+1) (T : (∀ i, A i) → K)
    {d : ℕ} (hd : 0 < d) (size : ∀ i, Fintype.card (A i) ≤ d) :
    asymptoticRank T ≤ (d:ℝ) ^ ((m:ℝ) + 5/(8*(2*m+1)) + 22/(2*m+1)^2) := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have hL : 0 ≤ Real.logb 2 d := Real.logb_nonneg (by norm_num) (by exact_mod_cast hd)
  let a := fun _ : S => (1:ℝ) / (2*m+1)
  have ha : ∑ i, a i = 1 := by
    rw [sum_const,card_univ,h,nsmul_eq_mul]
    push_cast
    field_simp
  have hsize (i : S) : Real.logb 2 (Fintype.card (A i)) ≤
      Real.logb 2 d * (2*m+1) * a i := by
    unfold a
    rw [mul_assoc, mul_div_cancel₀ _ (by positivity), mul_one]
    rcases (Nat.zero_le (Fintype.card (A i))).eq_or_lt with h'|h'
    · simpa [← h'] using hL
    exact Real.logb_le_logb_of_le (by norm_num) (Nat.cast_pos.mpr h') (by exact_mod_cast size i)
  refine (weighted_rank T a (fun i => by unfold a; positivity) ha (by positivity) hsize).trans ?_
  unfold a
  rw [uniform_gap h,mul_assoc,Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd)
  refine (mul_le_mul_of_nonneg_left (rate_expansion _) (by positivity : 0 ≤ (2:ℝ)*m+1)).trans_eq ?_
  field_simp
  ring

end TruthMines.OddTensorRank
