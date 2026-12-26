module

public import TruthMines.Results.CyclicTripleBasis.Statement

/-! # Choosing a scale for an arbitrary size budget -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

/-- Fit the budget between consecutive upper bounds in an arithmetic
progression of scales. -/
lemma sandwich {C p k : ℕ} (hC : 0 < C) (hp : 0 < p) (hk : 0 < k) (M : ℕ) :
    ∃ N : ℕ, ∀ d ≥ N, ∃ L ≥ M, p ∣ L ∧ C * (L + 1) ^ k ≤ d ^ 3 ∧
      d ^ 3 < C * (L + p + 1) ^ k := by
  refine ⟨C * (p * M + 1)^k, fun d hd => ?_⟩
  have H : ∃ r : ℕ, d ^ 3 < C * (p * r + 1)^k := by
    refine ⟨d ^ 3, ?_⟩
    exact (Nat.lt_succ_of_le (Nat.le_mul_of_pos_left _ hp)).trans_le
      ((Nat.le_self_pow hk.ne' _).trans (Nat.le_mul_of_pos_left _ hC))
  let r := Nat.find H
  have hr : d ^ 3 < C * (p * r + 1)^k := Nat.find_spec H
  have hM : M < r := by
    by_contra! h
    apply hr.not_ge
    apply le_trans _ (hd.trans (Nat.le_self_pow (by decide : 3 ≠ 0) d))
    gcongr
  refine ⟨p * (r-1), (show M ≤ r-1 by omega).trans (Nat.le_mul_of_pos_left _ hp),
    dvd_mul_right _ _, ?_, ?_⟩
  · exact le_of_not_gt (Nat.find_min H (m := r-1) (by change r-1 < r; omega))
  · rw [← Nat.mul_succ, show (r-1).succ = r by omega]
    exact hr

end TruthMines.Results.CyclicTripleBasis
