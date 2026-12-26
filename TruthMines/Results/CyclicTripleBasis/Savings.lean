module

public import TruthMines.Results.CyclicTripleBasis.Compression

/-! # The gain per main digit beats the fixed cost of the starters -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

variable {L K C R : ℕ}

private lemma gain (s : Scale C R) (hr : 4 * (C + 1) ≤ R) :
    (((s.N + 1).choose 2 : ℕ) : ℝ) * s.top ≤ 4 / 5 * (s.N : ℝ) ^ 3 := by
  have hn := s.le_N
  have hk := (Nat.mul_le_mul_right s.K hr).trans s.bound
  have h1 : (s.N : ℝ) + 1 ≤ 5 / 4 * s.N := by
    have H : (4 : ℝ) ≤ s.N := by exact_mod_cast (show 4 ≤ s.N by omega)
    linarith
  have h2 : (s.top : ℝ) ≤ 5 / 4 * s.N := by
    have H : 4 * s.top ≤ 5 * s.N := by unfold Scale.top; rw [mul_add, ← mul_assoc]; omega
    have hh : 4 * (s.top : ℝ) ≤ 5 * s.N := by exact_mod_cast H
    linarith
  have h3 : (((s.N + 1).choose 2 : ℕ) : ℝ) ≤ (s.N + 1 : ℝ) * s.N / 2 := by
    rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    exact_mod_cast (show (s.N + 1).choose 2 * 2 ≤ (s.N + 1) * s.N by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.div_mul_le_self _ _)
  calc
    _ ≤ (5 / 4 * s.N : ℝ) * s.N / 2 * (5 / 4 * s.N : ℝ) := by
      apply mul_le_mul _ h2 (by positivity) (by positivity)
      exact h3.trans (by gcongr)
    _ ≤ _ := by nlinarith [show 0 ≤ (s.N : ℝ) ^ 3 by positivity]

lemma choose_length (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℕ, (4 / 5 : ℝ) ^ (L + 1) * 2 ^ (K + 1) ≤ ε := by
  obtain ⟨L, h⟩ := exists_pow_lt_of_lt_one (show 0 < ε / 2 ^ (K + 1) by positivity)
    (show (4 / 5 : ℝ) < 1 by norm_num)
  refine ⟨L, ?_⟩
  rw [← le_div_iff₀ (by positivity)]
  exact (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ L)).trans h.le

namespace Encoding

variable {T : Type} {w : T} (E : Encoding w L K C R)

theorem sparse (hr : 4 * (C + 1) ≤ R) {ε : ℝ} (hε : 0 < ε)
    (hl : (4 / 5 : ℝ) ^ (L + 1) * 2 ^ (K + 1) ≤ ε) :
    ((outputs (overlap E.points (.inl true) (.inl false) (.inr w))).card : ℝ) ≤ ε * E.Q := by
  apply (Nat.cast_le.mpr E.overlap_bound).trans
  push_cast
  let n : ℝ := E.s.N
  let m : ℝ := (E.s.N + 1).choose 2
  let b : ℝ := E.s.top
  have h : m * b ≤ 4 / 5 * n ^ 3 := gain E.s hr
  have hm : 0 ≤ m := by unfold m; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hn : 0 ≤ n := by unfold n; positivity
  have hq : n ^ (digits L K * 3) ≤ (E.Q : ℝ) := by unfold n; exact_mod_cast E.Q_bounds.1
  calc
    _ = (m * b) ^ (L + 1) * (2 * n ^ 3) ^ (K + 1) := by
      unfold m b n
      simp only [mul_pow]
      ring
    _ ≤ (4 / 5 * n ^ 3) ^ (L + 1) * (2 * n ^ 3) ^ (K + 1) := by gcongr
    _ = ((4 / 5 : ℝ) ^ (L + 1) * 2 ^ (K + 1)) * n ^ (digits L K * 3) := by
      unfold digits
      simp only [mul_pow, pow_add, pow_mul]
      ring
    _ ≤ _ := mul_le_mul hl hq (by positivity) hε.le

end Encoding

end TruthMines.Results.CyclicTripleBasis
