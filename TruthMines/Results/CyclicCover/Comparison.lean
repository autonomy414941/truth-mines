module

public import TruthMines.Results.CyclicCover.Family

/-! A linear lower bound on the constant comparing analytic rank with
geometric rank, even with the ground field fixed. -/

@[expose] public section

namespace TruthMines.Results.CyclicCover
noncomputable section

variable {s : ℕ} {c : ℝ}

private theorem choose_size (hs : 2 ≤ s) (hc : 0 ≤ c) (h : 2*c < s) :
    ∃ n : ℕ, 0 < n ∧ c * low n (s*n) < high s (s*n) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (((s:ℝ)+c)/(s-2*c))
  rw [div_lt_iff₀ (by linarith : 0 < (s:ℝ)-2*c)] at hn
  have hp : 0 < n := by
    by_contra! hh
    rw [show n = 0 by omega] at hn
    simp at hn
    linarith [Nat.cast_nonneg (α := ℝ) s]
  refine ⟨n,hp,?_⟩
  have hh := mul_lt_mul_of_pos_left hn (show 0 < (s:ℝ)*n by positivity)
  unfold low high
  push_cast
  linarith only [hh]

/-- For any fixed finite field and s ≥ 2, no constant smaller than s/2
can bound analytic rank by that constant times geometric rank in order s+1. -/
theorem linear_lower_proof (F : Type) [Field F] [Fintype F] (hs : 2 ≤ s)
    (hc : 0 ≤ c) (h : 2*c < s) :
    ∃ (n : ℕ) (T : Output s n (s*n) → (Fin s → Input (s*n)) → F),
      ∀ r, GeomAtLeast T r → c * r < analyticRank T := by
  obtain ⟨n,hn,hh⟩ := choose_size hs hc h
  obtain ⟨T,ht⟩ := family_proof F (rfl : s*n = s*n) hs hn
  refine ⟨n,T,fun r hr => lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hc)
    (hh.trans_le ht.ground)⟩
  unfold low
  exact_mod_cast ht.geom r hr

/-- In particular, the reverse inequality in Chen–Zhao §7.3 cannot
hold with an absolute constant, even for one prescribed finite field. -/
theorem unbounded_proof (F : Type) [Field F] [Fintype F] (hc : 0 ≤ c) :
    ∃ (s n : ℕ) (T : Output s n (s*n) → (Fin s → Input (s*n)) → F),
      3 ≤ s ∧ ∀ r, GeomAtLeast T r → c * r < analyticRank T := by
  obtain ⟨k,hk⟩ := exists_nat_gt (2*c)
  obtain ⟨n,T,h⟩ := linear_lower_proof F (s := k+3) (by omega) hc (by push_cast; linarith)
  exact ⟨k+3,n,T,by omega,h⟩

end
end TruthMines.Results.CyclicCover
