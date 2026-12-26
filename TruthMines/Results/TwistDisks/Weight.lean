module

public import TruthMines.Results.TwistDisks.Orthogonality

@[expose] public noncomputable section

namespace TruthMines.Results.TwistDisks

open HybridDensity Complex Finset MeasureTheory
open scoped Classical

/-! # From a shifted divisor count to a totient weight -/

open ArithmeticFunction

private theorem by_parts (f : ℕ → ℂ) (N : ℕ) :
    (∑ j ∈ Icc 1 N, (j:ℂ) * f j) =
      (N:ℂ) * (∑ j ∈ Icc 1 N, f j) - ∑ k ∈ range N, ∑ j ∈ Icc 1 k, f j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_Icc_succ_top (by omega : 1 ≤ N+1),ih,
      sum_Icc_succ_top (by omega : 1 ≤ N+1),sum_range_succ]
    push_cast
    ring

private theorem by_parts_le {f : ℕ → ℂ} {B : ℝ}
    (h : ∀ N, ‖∑ j ∈ Icc 1 N, f j‖ ≤ B) (N : ℕ) :
    ‖∑ j ∈ Icc 1 N, (j:ℂ) * f j‖ ≤ 2 * N * B := by
  rw [by_parts]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul,norm_natCast]
  have ht := norm_sum_le_of_le (range N) (fun k _ => h k)
  simp only [sum_const,card_range,nsmul_eq_mul] at ht
  linarith [mul_le_mul_of_nonneg_left (h N) (Nat.cast_nonneg (α := ℝ) N)]

def Correlation (a : ArithmeticFunction ℂ) (δ B : ℝ) : Prop :=
  ∀ m ℓ X D : ℕ, 0 < m → 0 < ℓ → 0 < X →
    ‖∑ n ∈ Icc 1 X, a n * ∑ d ∈ Icc 1 D, hit (ℓ*d) (m*n)‖ ≤
      B * (m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ)

variable {a : ArithmeticFunction ℂ} {δ B : ℝ} {m ℓ X : ℕ}

theorem weighted (h : Correlation a δ B) (hm : 0 < m) (hℓ : 0 < ℓ) (hX : 0 < X) (D : ℕ) :
    ‖∑ n ∈ Icc 1 X, a n * ∑ d ∈ Icc 1 D, (d:ℂ) * hit (ℓ*d) (m*n)‖ ≤
      2 * D * (B * (m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ)) := by
  let f (d : ℕ) := ∑ n ∈ Icc 1 X, a n * hit (ℓ*d) (m*n)
  have hf (N : ℕ) : ‖∑ d ∈ Icc 1 N, f d‖ ≤ B * (m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ) := by
    unfold f
    rw [sum_comm]
    simpa only [mul_sum] using h m ℓ X N hm hℓ hX
  refine le_of_eq_of_le ?_ (by_parts_le hf D)
  unfold f
  simp_rw [mul_sum]
  rw [sum_comm]
  congr 1
  exact sum_congr rfl fun d _ => sum_congr rfl fun n _ => by ring

def T (N u : ℕ) := ∑ d ∈ Icc 1 N, (d.totient:ℂ) * hit d u

theorem totient_bound (h : Correlation a δ B) (hB : 0 < B) (hm : 0 < m) (hX : 0 < X)
    (N : ℕ) :
    ‖∑ n ∈ Icc 1 X, a n * T N (m*n)‖ ≤
      (∑ j ∈ Icc 1 N, 1/(j:ℝ)) * (2 * N * (B * (m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ))) := by
  simp_rw [T,phi_expand,mul_sum (s := Icc 1 N)]
  rw [sum_comm,sum_mul]
  refine norm_sum_le_of_le _ fun j hj => ?_
  have he : 0 < j := (mem_Icc.mp hj).1
  have h' := weighted h hm he hX (N/j)
  simp_rw [mul_left_comm (a _) (moebius j : ℂ),← mul_sum]
  rw [norm_mul]
  refine ((mul_le_of_le_one_left (norm_nonneg _) (mu_norm j)).trans h').trans ?_
  rw [show (1/(j:ℝ)) * (2 * N * (B * (m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ))) =
    2 * ((N:ℝ)/j) * (B * (m:ℝ)^(1/2-δ) * (X:ℝ)^(1-δ)) by ring]
  gcongr
  exact Nat.cast_div_le

end TruthMines.Results.TwistDisks
