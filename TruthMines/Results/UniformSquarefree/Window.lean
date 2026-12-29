module

public import TruthMines.Results.UniformSquarefree.Detection

/-! # Separating the length of the interval from the height of the coefficients -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

def window (k N : ℕ) := (N : ℝ) ^ (1 / (k : ℝ))

lemma window_ge {N : ℕ} (hN : 0 < N) (k : ℕ) : 1 ≤ window k N :=
  one_le_rpow (by exact_mod_cast hN) (by positivity)

lemma window_pos {N : ℕ} (hN : 0 < N) (k : ℕ) : 0 < window k N :=
  zero_lt_one.trans_le (window_ge hN k)

lemma window_le {k : ℕ} (hk : 0 < k) {N : ℕ} (hN : 0 < N) :
    window k N ≤ (N : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact rpow_le_self_of_one_le (by exact_mod_cast hN) (by simpa using
    (div_le_self (show (0 : ℝ) ≤ 1 by norm_num) hk'))

lemma window_pow (r N : ℕ) :
    window (r+1) N ^ r * window (r+1) N = (N : ℝ) := by
  rw [← pow_succ,window,← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  rw [one_div, inv_mul_cancel₀ (by positivity), Real.rpow_one]

def incurs (f : ℤ[X]) (k N D n : ℕ) :=
  value f n ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ window k N < (residual m D : ℝ) ∧ m^k ∣ value f n

open scoped Classical in
def many (f : ℤ[X]) (k N D : ℕ) :=
  (range (2*N)).filter (incurs f k N D)

end UniformSquarefree
