module

public import TruthMines.Results.TwistDisks.Weight
public import TruthMines.Results.TwistDisks.Coefficients

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # Cost of the coprimality restriction in primitive orthogonality -/

variable {δ B H Q ε : ℝ} {F : Family 3} {m X N : ℕ}

def Harmonic (Q H : ℝ) :=
  ∀ N : ℕ, (N:ℝ) ≤ Q → (∑ r ∈ Icc 1 N, 1/(r:ℝ)) ≤ H

private theorem rescale {e : ℕ} (he : 0 < e) (hδ : δ < 1/4) :
    ((↑(m*e:ℕ)):ℝ)^(1/2-δ) * ((↑(X/e:ℕ)):ℝ)^(1-δ) ≤
      (m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ) / (e:ℝ)^(1/2:ℝ) := by
  have hp : 0 < (e:ℝ) := by exact_mod_cast he
  push_cast
  refine le_trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) Nat.cast_div_le (show 0 ≤ 1-δ by linarith))
    (by positivity)) ?_
  rw [Real.mul_rpow (by positivity) hp.le,Real.div_rpow (by positivity) hp.le]
  have heq : (e:ℝ)^(1-δ) = (e:ℝ)^(1/2-δ) * (e:ℝ)^(1/2:ℝ) := by
    rw [← Real.rpow_add hp]
    ring_nf
  rw [heq]
  exact le_of_eq (by field_simp)

theorem restricted (hf : F.Admissible) (h : Correlation F.a δ B)
    (hB : 0 < B) (hδ : δ < 1/4) (hH : 0 ≤ H) (hh : Harmonic Q H)
    (hm : 0 < m) {r : ℕ} (hr : 0 < r) (hN : (N:ℝ) ≤ Q) :
    ‖∑ n ∈ Icc 1 X, sift r F.a n * T N (m*n)‖ ≤
      (∑ e ∈ (r^3).divisors, ‖F.b e‖ / (e:ℝ)^(1/2:ℝ)) *
        (H * (2 * N * (B * (m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ)))) := by
  rw [sift_sum hf hr X (fun n => T N (m*n)),sum_mul]
  refine norm_sum_le_of_le _ fun e he => ?_
  rw [norm_mul]
  simp_rw [← mul_assoc m e]
  rcases eq_or_ne (X/e) 0 with h₀|h₀
  · rw [h₀,Icc_eq_empty (by decide : ¬ 1 ≤ (0:ℕ)),sum_empty,norm_zero,mul_zero]
    positivity
  have hp := Nat.pos_of_mem_divisors he
  have h₁ := totient_bound h hB (Nat.mul_pos hm hp) (Nat.pos_of_ne_zero h₀) N
  refine (mul_le_mul_of_nonneg_left h₁ (norm_nonneg _)).trans ?_
  rw [mul_assoc B, mul_assoc B ((m:ℝ) ^ (1/2-δ))]
  have h₂ := rescale (m := m) (X := X) hp hδ
  calc
    _ ≤ ‖F.b e‖ * (H * (2*N * (B * ((m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ) / (e:ℝ)^(1/2:ℝ))))) := by
      gcongr
      exact hh _ hN
    _ = _ := by ring

end TruthMines.Results.TwistDisks
