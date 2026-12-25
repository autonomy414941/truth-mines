module

public import TruthMines.Results.Green87LowerMeasure.Blocks
public import TruthMines.Results.Green87LowerMeasure.Tail

@[expose] public section

noncomputable section
namespace TruthMines.Results.Green87LowerMeasure

/-- A lower bound uniform in every sufficiently long horizon, in the
normalized m = 0 summand of the Green–Sawhney lower measure (15.24). -/
theorem lowerMeasure_concentration (n L : ℕ) (hn : 1 ≤ n) (hL : 1060 + 1000*n ≤ L)
    (c : ℝ) (hc : c ≤ 1) :
    (1/3 : ℝ)^1060 * ((1/2 : ℝ)^120)^n ≤ walk (payoff n c) L 0 [] := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hL
  rw [Nat.add_assoc 1060]
  refine le_trans ?_ (empty_blocks (payoff_nonneg n c) 1060 (1000*n+l) 0)
  rw [zero_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : Full [] := by simp [Full, sums]
  have hs := sparse_prefix (payoff_nonneg n c) n l 0 he rfl
  simp only [Nat.mul_zero, add_zero, zero_add] at hs
  apply hs
  intro a ha hf
  have hh : margin n a = 1 := by
    have ht : tau a = 1 := by
      rw [tau, hf, Nat.cast_pow, Nat.cast_ofNat, div_self (by positivity)]
    simp [margin, ht]
  refine le_trans ?_ (tail_lower n hn hc l 20 _ a (by omega))
  rw [hh]
  norm_num [pen]

end TruthMines.Results.Green87LowerMeasure
