module

public import TruthMines.Results.RamseyMultiplicity.RedBound

/-!
# Bounding the product of the blue pair factors

After each pair the absolute bias doubles. A geometric sum controls all
the remaining factors, including the possible last unpaired vertex.
-/

@[expose] public section

namespace TruthMines.Results.RamseyMultiplicity

def cost (n : ℕ) : ℚ := 4 * 2^(n/2) - 3

theorem cost_ge (n : ℕ) : 1 ≤ cost n := by
  unfold cost
  linarith [one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n := n/2)]

theorem cost_step (n : ℕ) : cost (n+2) = 2*cost n + 3 := by
  unfold cost
  rw [show (n+2)/2 = n/2+1 by omega, pow_succ]
  ring

theorem blue_product (n : ℕ) (g h x : ℚ) (hg : g = x ∨ g = -x)
    (hh : h = 1 ∨ h = -1) (hx : 0 ≤ x) (hb : cost n * x < 1) :
    0 ≤ blue n h g ∧ blue n h g * (1 - cost n * x) ≤ 1 := by
  induction n using Nat.twoStepInduction generalizing g h x with
  | zero =>
    rw [blue, show cost 0 = 1 by norm_num [cost]]
    constructor <;> linarith
  | one =>
    rw [blue, show cost 1 = 1 by norm_num [cost]]
    norm_num [cost] at hb
    rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;>
      constructor <;> nlinarith
  | more n ih _ =>
    rw [blue, cost_step]
    rw [cost_step] at hb
    have hc : 0 ≤ cost n * x := mul_nonneg (by linarith [cost_ge n]) hx
    have hs : 3*x < 1 := by linarith
    have he : 2*h*g = 2*x ∨ 2*h*g = -(2*x) := by
      rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;> simp
    obtain ⟨hl,hu⟩ := ih _ (-h) _ he (by rcases hh with rfl|rfl <;> simp)
      (by positivity) (by linarith)
    have hpair : 0 ≤ pairs h g ∧ pairs h g ≤ 1+3*x+2*x*x := by
      unfold pairs
      rcases hg with rfl|rfl <;> rcases hh with rfl|rfl <;>
        constructor <;> nlinarith
    refine ⟨mul_nonneg hpair.1 hl, ?_⟩
    have hf : pairs h g * (1 - (2 * cost n + 3) * x) ≤ 1 - cost n * (2*x) := by
      apply le_trans (mul_le_mul_of_nonneg_right hpair.2 (by linarith))
      linarith [sq_nonneg x, mul_nonneg (sq_nonneg x) hx, mul_nonneg hc hx,
        mul_nonneg hc (sq_nonneg x)]
    linarith only [hu, mul_le_mul_of_nonneg_left hf hl]

theorem cost_d (n : ℕ) : cost n * d n < 4 * d ((n+1)/2) := by
  have he : (2:ℚ)^(n/2) * d n = d ((n+1)/2) := by
    conv => lhs; rhs; arg 1; rw [show n = n/2 + (n+1)/2 by omega]
    unfold d
    rw [pow_add, ← mul_assoc, ← mul_pow]
    norm_num
  unfold cost
  linarith [d_pos n]

theorem ratio_strict {n k : ℕ} (hn : 16 ≤ n) (hk : k ≤ (n+1)/2) (c : ℚ)
    (hpos : 0 < 1 - 4*d k) (hc : 1 ≤ (2*c - 520876742 / 1000000000) * (1 - 4*d k)) :
    ratio n < c := by
  have hr : red n (-d n) < 520876742 / 1000000000 := by
    by_cases h : n < 30
    · exact red_middle n hn h
    · linarith [red_tail n (by omega), d_pos n]
  have hb : cost n * d n < 4*d k := by linarith [cost_d n, d_mono hk]
  obtain ⟨hl,hu⟩ := blue_product n (-d n) (-1) (d n) (.inr rfl) (.inr rfl)
    (d_pos _).le (by linarith)
  have he : blue n (-1) (-d n) ≤ 2*c - 520876742 / 1000000000 := by
    apply le_of_mul_le_mul_right _ hpos
    exact (mul_le_mul_of_nonneg_left (by linarith) hl).trans (hu.trans hc)
  unfold ratio; linarith

/-- The worst ratio in this sequence is attained at clique size twelve. -/
theorem ratio_le_peak (n : ℕ) (hn : 5 ≤ n) : ratio n ≤ ratio 11 := by
  by_cases h : n < 16
  · exact small_ratio n hn h
  · have hb : ratio n < 77636 / 100000 := by
      apply ratio_strict (k := 8) (by omega) (by omega) <;> norm_num [d]
    exact hb.le.trans (by decide +kernel)

theorem ratio_peak :
    ratio 11 = 1922185718573554914036055405 / 2475880078570760549798248448 := by
  decide +kernel

theorem ratio_uniform (n : ℕ) (hn : 5 ≤ n) : ratio n < 776365 / 1000000 :=
  (ratio_le_peak n hn).trans_lt (by rw [ratio_peak]; norm_num)

theorem ratio_large (n : ℕ) (hn : 63 ≤ n) : ratio n < 760438372 / 1000000000 := by
  apply ratio_strict (k := 32) (by omega) (by omega) <;> norm_num [d]

end TruthMines.Results.RamseyMultiplicity
