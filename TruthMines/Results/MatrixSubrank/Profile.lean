module

public import TruthMines.Results.MatrixSubrank.Variation
import Mathlib.Tactic.Linarith

/-! Adding the support estimates along two opposite flags. -/

@[expose] public section

open Finset Module

namespace TruthMines.Results.MatrixSubrank
noncomputable section


variable {n r : ℕ} {d s t : ℕ → ℕ}

private theorem telescope (h : ∀ k < n, (k + 1) * d k ≤ s k + k * d (k + 1))
    (m : ℕ) (hm : m ≤ n) :
    2 * ∑ k ∈ range (m + 1), d k ≤ ∑ k ∈ range m, s k + d 0 + (m+1) * d m := by
  induction m with
  | zero => simp [two_mul]
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ s]
    linarith only [ih (by omega),h m hm]

/-- At most n independent equations arrive at any one row. -/
theorem one_flag (h : ∀ k < n, (k + 1) * d k ≤ s k + k * d (k + 1))
    (h0 : d 0 ≤ r) (hn : d n = 0) (hd : ∀ k ≤ n, r ≤ k * n + d k)
    (m : ℕ) (hm : m ≤ n) :
    2 * (m+1) * r ≤ (∑ k ∈ range (n+1), s k) + r + (m+1)*m*n := by
  have hc := telescope h n le_rfl
  rw [hn,mul_zero,add_zero] at hc
  have hb : ∑ _k ∈ range (m+1), r ≤ ∑ k ∈ range (m+1), (k*n + d k) :=
    sum_le_sum fun k hk => hd k (le_trans (Nat.le_of_lt_succ (mem_range.mp hk)) hm)
  rw [sum_const,card_range,smul_eq_mul,sum_add_distrib,← sum_mul] at hb
  have hs := sum_range_id_mul_two (m+1)
  rw [Nat.add_sub_cancel] at hs
  have he : (m+1)*m*n = 2 * ((∑ k ∈ range (m+1), k) * n) := by
    rw [← hs]
    ring
  rw [he]
  have hi := sum_le_sum_of_subset (f := d) (range_mono (Nat.succ_le_succ hm))
  have hj := sum_le_sum_of_subset (f := s) (range_mono (Nat.le_succ n))
  linarith only [hi,hj,h0,hb,hc]

theorem two_flags (h : ∀ k ≤ n, s k + t (n-k) ≤ r)
    (hs : ∀ m ≤ n, 2 * (m+1) * r ≤ (∑ k ∈ range (n+1), s k) + r + (m+1)*m*n)
    (ht : ∀ m ≤ n, 2 * (m+1) * r ≤ (∑ k ∈ range (n+1), t k) + r + (m+1)*m*n)
    (m : ℕ) (hm : m ≤ n) :
    4 * (m+1) * r ≤ (n+3)*r + 2*(m+1)*m*n := by
  have hb : ∑ k ∈ range (n+1), (s k + t (n-k)) ≤ ∑ _k ∈ range (n+1), r :=
    sum_le_sum fun k hk => h k (Nat.le_of_lt_succ (mem_range.mp hk))
  have he := sum_range_reflect t (n+1)
  rw [Nat.add_sub_cancel] at he
  rw [sum_add_distrib,he,sum_const,card_range,smul_eq_mul] at hb
  linarith only [hs m hm,ht m hm,hb]

theorem half_bound (hsmall : r ≤ n*n)
    (h : ∀ m ≤ n, 4 * (m+1) * r ≤ (n+3)*r + 2*(m+1)*m*n) :
    2*r ≤ n*(n+1) ∧ (0 < n → Even n → 2*r < n*(n+1)) := by
  rcases Nat.even_or_odd n with ⟨m,hm⟩|⟨m,hm⟩
  · subst n
    by_cases hz : m = 0
    · subst m
      simp_all
    have le := h m (by omega)
    have lt : 2*r < (m+m)*(m+m+1) := by
      apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*m+1))
      linarith only [le,show 0 < m by omega]
    exact ⟨lt.le,fun _ _ => lt⟩
  · subst n
    refine ⟨?_,fun _ he => ?_⟩
    · by_cases hz : m = 0
      · subst m
        simp at hsmall ⊢
        omega
      apply Nat.le_of_mul_le_mul_left (c := m) _ (by omega)
      linarith only [h m (by omega)]
    · obtain ⟨a,ha⟩ := he
      omega

end
end TruthMines.Results.MatrixSubrank
