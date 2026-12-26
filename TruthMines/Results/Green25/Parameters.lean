module

public import TruthMines.Results.Green25.Transfer
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Parameters for the ball coloring

Choose the least positive bit length L for which the dimension d = t L²
gives a box with Ld at least four times the natural logarithm of N.
The integer t controls the fraction of exceptional points.
-/

@[expose] public section

open Real

namespace TruthMines.Results.Green25

variable {N A t L d : ℕ}

private theorem choose_length {n : ℝ} (hn : 1 ≤ n) (ht : 0 < t) (hu : (t:ℝ) ≤ 32*n) :
    ∃ L : ℕ, 0 < L ∧ 4*n ≤ (t:ℝ)*L^3 ∧ (t:ℝ)*L^3 ≤ 32*n := by
  classical
  have he : ∃ L : ℕ, 4*n ≤ (t:ℝ)*L^3 := by
    obtain ⟨L,hL⟩ := exists_nat_gt (4*n)
    have h₁ : (L:ℝ) ≤ (L:ℝ)^3 := by exact_mod_cast Nat.le_self_pow (by decide : 3 ≠ 0) L
    exact ⟨L, hL.le.trans (h₁.trans (le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast ht : (1:ℝ) ≤ t)))⟩
  let L := Nat.find he
  have hv : 4*n ≤ (t:ℝ)*L^3 := Nat.find_spec he
  have hl : 0 < L := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at hv
    norm_num at hv
    linarith
  refine ⟨L, hl, hv, ?_⟩
  by_cases h : L = 1
  · simpa [h] using hu
  have hprev : (t:ℝ)*↑(L-1 : ℕ)^3 < 4*n :=
    lt_of_not_ge (Nat.find_min he (show L-1 < L by omega))
  have hle : (L:ℝ) ≤ 2*↑(L-1 : ℕ) := by exact_mod_cast (show L ≤ 2*(L-1) by omega)
  linarith only [hprev, mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle 3)
    (Nat.cast_nonneg (α := ℝ) t)]

private theorem volume_bound (hN : 0 < N) (hn : 1 ≤ log (N:ℝ))
    (hl : 4*log (N:ℝ) ≤ (L:ℝ)*d) : 2*N ≤ (2^L)^d := by
  have hb : log (2*(N:ℝ)) ≤ log (((2:ℝ)^L)^d) := by
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow]
    linarith only [hn, hl, log_two_lt_d9,
      mul_le_mul_of_nonneg_left log_two_gt_d9.le (show 0 ≤ (L:ℝ)*d by positivity)]
  exact_mod_cast (log_le_log_iff (by positivity) (by positivity)).mp hb

private theorem penalty_bound {n : ℝ} (hn : 1 ≤ n) (hd : 0 < d)
    (hu : (L:ℝ)*d ≤ 32*n) (ht : 192*(1 + log n + log ((A:ℝ)+1)) ≤ t) :
    6 * (2 + 2*(A:ℝ)*(L*d)) * L < exp ((t:ℝ)/16) := by
  have hn' : 0 < n := by linarith
  have hA : 0 < (A:ℝ)+1 := by positivity
  have hL : (L:ℝ) ≤ 32*n := (le_mul_of_one_le_right (by positivity)
    (by exact_mod_cast hd : (1:ℝ) ≤ d)).trans hu
  have he : 14 * log 2 + log ((A:ℝ)+1) + 2*log n ≤ (t:ℝ)/16 := by
    linarith only [ht, log_two_lt_d9, log_nonneg hn,
      log_nonneg (show (1:ℝ) ≤ (A:ℝ)+1 by simp)]
  apply lt_of_lt_of_le _ (exp_le_exp.mpr he)
  rw [exp_add, exp_add, exp_log hA, show (14:ℝ) = ↑(14:ℕ) by norm_num,
    exp_nat_mul, exp_log (by norm_num : (0:ℝ) < 2), two_mul (log n), exp_add, exp_log hn']
  calc
    _ ≤ 6 * (2*(A+1:ℝ)*(32*n)) * (32*n) := by
      apply mul_le_mul _ hL (by positivity) (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      linarith [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) A)]
    _ < _ := by linarith only [show 0 < ((A:ℝ)+1)*n^2 by positivity]

private theorem small_exception {L d t A : ℕ} {D : Finset (Box L d)}
    (hb : exp ((t:ℝ)/16) * D.card ≤ 3 * L * (↑(2^L : ℕ) : ℝ)^d)
    (ht : 6 * (2 + 2*(A:ℝ)*(L*d)) * L < exp ((t:ℝ) / 16)) :
    2 * ((2 + 2*A*(L*d)) * D.card) < (2^L)^d := by
  have he : 2 * ((2 + 2*(A:ℝ)*(L*d)) * D.card) < (↑(2^L : ℕ) : ℝ)^d := by
    apply lt_of_mul_lt_mul_left _ (exp_pos ((t:ℝ)/16)).le
    linarith only [mul_lt_mul_of_pos_right ht (show 0 < (↑(2^L : ℕ) : ℝ)^d by positivity),
      mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * (2 + 2*(A:ℝ)*(L*d)) by positivity)]
  exact_mod_cast he

private theorem color_cost (hd : 0 < d) (hl : L ≤ d) (hL : 0 < L) :
    log (↑(L*d * 2^(9*d) : ℕ) : ℝ) ≤ 8*d := by
  have hh : d ≤ 2^d := Nat.lt_two_pow_self.le
  have hv : L*d * 2^(9*d) ≤ 2^(11*d) := by
    calc
      _ ≤ (2^d * 2^d) * 2^(9*d) := Nat.mul_le_mul_right _ (Nat.mul_le_mul (hl.trans hh) hh)
      _ = _ := by rw [← pow_add, ← pow_add, show d+d+9*d=11*d by omega]
  apply (log_le_log (by positivity) (show (↑(L*d * 2^(9*d) : ℕ) : ℝ) ≤ 2^(11*d) by
    exact_mod_cast hv)).trans
  rw [log_pow]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left log_two_lt_d9.le (Nat.cast_nonneg (α := ℝ) d),
    Nat.cast_nonneg (α := ℝ) d]

/-- At fixed t, the log of the palette size is at most 8d, and
d³ = t(Ld)². This gives a cubic inequality with no rounding of roots. -/
theorem parameter_bound (hN : 0 < N) (hn : 1 ≤ log (N:ℝ)) (ht : 0 < t)
    (hu : (t:ℝ) ≤ 32*log (N:ℝ))
    (ht' : 192*(1 + log (log (N:ℝ)) + log ((A:ℝ)+1)) ≤ t) :
    ∃ k : ℕ, (log (k:ℝ))^3 ≤ 8^3 * t * (32*log (N:ℝ))^2 ∧
      ∃ c : ℕ → Fin k, A * (sums N c).card < N := by
  obtain ⟨L,hL,hlo,hhi⟩ := choose_length hn ht hu
  let d := t*L^2
  have hd : 0 < d := by unfold d; positivity
  have hl : L ≤ d := (Nat.le_self_pow (by decide : 2 ≠ 0) L).trans
    (Nat.le_mul_of_pos_left _ ht)
  have he : (t:ℝ)*L^3 = (L:ℝ)*d := by unfold d; push_cast; ring
  rw [he] at hlo hhi
  obtain ⟨D,p,hD,hp⟩ := box_coloring hL rfl hd
  obtain ⟨c,hc⟩ := transfer hN (Nat.mul_pos hL hd) (volume_bound hN hn hlo) rfl D p hp
    (small_exception hD (penalty_bound hn hd hhi ht'))
  refine ⟨_, ?_, c, hc⟩
  have hk : (1:ℝ) ≤ ↑(L*d*2^(9*d) : ℕ) := by
    exact_mod_cast (show 0 < L*d*2^(9*d) by positivity)
  calc
    _ ≤ (8*(d:ℝ))^3 := pow_le_pow_left₀ (log_nonneg hk) (color_cost hd hl hL) _
    _ = 8^3 * (t:ℝ) * ((L:ℝ)*d)^2 := by unfold d; push_cast; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hhi _) (by positivity)

end TruthMines.Results.Green25
