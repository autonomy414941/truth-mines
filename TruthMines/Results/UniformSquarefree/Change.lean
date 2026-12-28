module

public import TruthMines.Results.UniformSquarefree.Height
public import TruthMines.Results.UniformSquarefree.Precision

/-! # Comparing observed counts on two consecutive scales -/

@[expose] public section

open Real Finset SquarefreeBoxes Polynomial TruthMines.Core.NumberTheory.PowerFree
open scoped Classical
noncomputable section
namespace UniformSquarefree

def changeAt (f : ℤ[X]) (k N m : ℕ) :=
  |actual f k (2*N) m - 2 * actual f k N m|

lemma change_small {f : ℤ[X]} (hf : f ≠ 0) {d : ℕ} (hd : f.natDegree ≤ d)
    (k N : ℕ) {m : ℕ} (hm : 0 < m) :
    changeAt f k N m ≤ 3 * ((d + 1 : ℝ)^#m.primeFactors + d) := by
  have he (Y : ℕ) : discrepancy f k Y m ≤ (d + 1 : ℝ)^#m.primeFactors + d := by
    refine (local_error hf k Y hm).trans ?_
    have ht := Nat.cast_le (α := ℝ) |>.mpr hd
    exact add_le_add (pow_le_pow_left₀ (by positivity) (by linarith) _) ht
  have h₁ := he N
  have h₂ := he (2*N)
  unfold TruthMines.Core.NumberTheory.PowerFree.discrepancy at h₁ h₂
  push_cast at h₂
  rw [changeAt,abs_sub_le_iff]
  constructor <;> linarith [(abs_sub_le_iff.mp h₁).1,(abs_sub_le_iff.mp h₁).2,
    (abs_sub_le_iff.mp h₂).1,(abs_sub_le_iff.mp h₂).2]

lemma change_large (f : ℤ[X]) (k N m : ℕ) : changeAt f k N m ≤ actual f k (2*N) m := by
  have he : actual f k N m ≤ actual f k (2*N) m :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun _ _ _ => hit_nonneg ..)
  rw [changeAt,abs_sub_le_iff]
  constructor <;> linarith [actual_nonneg f k N m]

lemma change_triangle (f : ℤ[X]) (k N m : ℕ) :
    2 * discrepancy f k N m ≤ changeAt f k N m + discrepancy f k (2*N) m := by
  rw [TruthMines.Core.NumberTheory.PowerFree.discrepancy,changeAt,TruthMines.Core.NumberTheory.PowerFree.discrepancy]
  push_cast
  rw [mul_assoc 2 (N : ℝ)]
  have hh := abs_sub_le (2 * actual f k N m) (actual f k (2*N) m)
    (2 * N * frequency f k m)
  rwa [abs_sub_comm (2 * actual f k N m) (actual f k (2*N) m),
    mul_assoc 2 (N : ℝ), ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hh

end UniformSquarefree
