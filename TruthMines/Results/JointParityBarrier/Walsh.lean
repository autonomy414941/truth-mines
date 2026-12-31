module
public import TruthMines.Results.JointParityBarrier.Statement.Plan
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The Walsh transform on Hilbert-space-valued functions. Orthogonality is inherited from the core sign matrix. -/

open scoped Matrix InnerProductSpace
open Finset

namespace TruthMines.Results.JointParityBarrier
noncomputable section

open TruthMines.Core.Complexity.Threshold

variable {n : ℕ}

public theorem label_card (n : ℕ) : Fintype.card (Label n) = 2^n := by
  simp [Label]

public theorem bit_cases (s t : Label n) : bit s t = 1 ∨ bit s t = -1 := by
  rcases ipSign_eq s t with h|h <;> simp [bit, h]

public theorem rows (s r : Label n) :
    ∑ t, bit s t * bit r t = if s = r then 2^n else 0 := by
  have h := congrArg (fun z : ℤ => (z:ℝ)) (sum_ipSign_mul s r)
  simp only [Fintype.card_fin] at h
  push_cast at h
  exact h

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[expose] public def walsh (X : Label n → V) (t : Label n) : V := ∑ s, bit s t • X s

private theorem inner_row (X : Label n → V) (s : Label n) :
    ∑ t, ⟪bit s t • X s, walsh X t⟫_ℝ = 2^n * ‖X s‖^2 := by
  simp only [walsh, inner_sum, real_inner_smul_right, real_inner_smul_left]
  rw [sum_comm]
  simp only [← mul_assoc, ← sum_mul, rows]
  simp

public theorem isometry (X : Label n → V) :
    ∑ t, ‖walsh X t‖^2 = 2^n * ∑ s, ‖X s‖^2 := by
  calc
    _ = ∑ t, ∑ s, ⟪bit s t • X s, walsh X t⟫_ℝ := by
      simp only [← sum_inner, ← real_inner_self_eq_norm_sq, walsh]
    _ = _ := by rw [sum_comm]; simp only [inner_row, mul_sum]

public theorem inner_estimate {I : Type} [Fintype I]
    (X Y : I → Label n → V) {M : ℝ} (hm : 0 ≤ M)
    (hx : ∑ i, ∑ s, ‖X i s‖^2 ≤ M) (hy : ∑ i, ∑ t, ‖Y i t‖^2 ≤ M) :
    ∑ i, ∑ s, ∑ t, bit s t * ⟪X i s, Y i t⟫_ℝ ≤ Real.sqrt (2^n) * M := by
  let f := fun p : I × Label n => ‖walsh (X p.1) p.2‖
  let g := fun p : I × Label n => ‖Y p.1 p.2‖
  have hf : ∑ p, (f p)^2 ≤ 2^n * M := by
    rw [Fintype.sum_prod_type]
    simp only [f, isometry, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hg : ∑ p, (g p)^2 ≤ M := by rw [Fintype.sum_prod_type]; exact hy
  calc
    _ ≤ ∑ p, f p * g p := by
      rw [Fintype.sum_prod_type]
      refine sum_le_sum fun i _ => ?_
      rw [sum_comm]
      apply sum_le_sum
      intro t _
      simp only [← real_inner_smul_left, ← sum_inner]
      exact real_inner_le_norm _ _
    _ ≤ _ := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity), sq M, ← mul_assoc]
      exact (sum_mul_sq_le_sq_mul_sq univ f g).trans
        (mul_le_mul hf hg (by positivity) (by positivity))

end
end TruthMines.Results.JointParityBarrier
