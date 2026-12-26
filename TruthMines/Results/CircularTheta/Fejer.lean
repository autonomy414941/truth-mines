module

public import TruthMines.Results.CircularTheta.Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

@[expose] public noncomputable section

open Finset Real
open scoped Classical
namespace TruthMines.Results.CircularTheta

/-!
## A discrete Fejér kernel

Here `q` is the coarse grid size. Weights on the refinement of size
`q * Q` give piecewise linear interpolation on the dual group.
-/

def U (q Q : ℕ) (n : ℤ) : ℝ :=
  (∑ i ∈ range Q, ∑ j ∈ range Q, W (q*Q) (((i : ℤ)-j)*n)) / Q^2

theorem U_zero (q : ℕ) {Q : ℕ} (hQ : 0 < Q) : U q Q 0 = 1 := by
  simp only [U, mul_zero, W_zero, sum_const, card_range, nsmul_eq_mul, mul_one]
  rw [← sq, div_self (by positivity)]

theorem U_congr {q Q : ℕ} (hq : 0 < q) (hQ : 0 < Q) {i j : ℤ}
    (h : i ≡ j [ZMOD (↑(q * Q) : ℤ)]) : U q Q i = U q Q j := by
  unfold U
  congr 1
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  rw [W_congr (Nat.mul_pos hq hQ) (h.mul_left (k-l : ℤ))]

theorem U_squares (q Q : ℕ) (n : ℤ) :
    U q Q n =
    ((∑ i ∈ range Q, C (q*Q) ((2*i+1-Q : ℤ)*n)) ^ 2 +
     (∑ i ∈ range Q, S (q*Q) ((2*i+1-Q : ℤ)*n)) ^ 2) / Q^2 := by
  unfold U
  congr 1
  simp only [sq, sum_mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  unfold W C S
  rw [← cos_sub]
  congr 1; push_cast; ring

theorem U_nonneg (q Q : ℕ) (n : ℤ) : 0 ≤ U q Q n := by
  rw [U_squares]
  positivity

theorem centered_sum (q Q : ℕ) (n : ℤ) :
    (∑ i ∈ range Q, C (q*Q) ((2*i+1-Q : ℤ)*n)) * S (q*Q) n =
      S (q*Q) ((Q : ℤ)*n) := by
  let f (i : ℕ) := S (q*Q) ((2*i-Q : ℤ)*n)
  have he (i : ℕ) :
      2 * C (q*Q) ((2*i+1-Q : ℤ)*n) * S (q*Q) n = f (i+1) - f i := by
    dsimp [f]
    rw [← S_add_sub]
    congr 2 <;> ring
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  rw [← mul_assoc, mul_sum, sum_mul]
  simp_rw [he]
  rw [sum_range_sub]
  simp only [f, Nat.cast_zero, mul_zero, zero_sub, neg_mul, S_neg]
  rw [show (2*(Q : ℤ)-Q) = Q by ring]
  ring

theorem U_sine_bound {Q : ℕ} (hQ : 0 < Q) (q : ℕ) (n : ℤ) :
    S q n ^ 2 ≤ U q Q n * ((Q : ℝ) * S (q*Q) n) ^ 2 := by
  have he : S q n = S (q*Q) ((Q : ℤ)*n) := by
    unfold S
    congr 1; push_cast
    rw [div_mul_eq_div_div]
    field_simp
  rw [he, ← centered_sum q Q n, U_squares, mul_pow, mul_pow,
      ← mul_assoc, div_mul_cancel₀ _ (by positivity : (Q : ℝ)^2 ≠ 0)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (sq_nonneg _)

/-- Modulation merely shifts the frequencies in the double sum. -/
theorem U_modulate {q Q : ℕ} (hq : 0 < q) (a n : ℤ) :
    U q Q n * W Q (a*n) =
    (∑ i ∈ range Q, ∑ j ∈ range Q, W (q*Q) ((q*a+i-j : ℤ)*n)) / Q^2 := by
  have he : W Q (a*n) = W (q*Q) ((q : ℤ)*a*n) := by
    rw [W_alt, W_alt]
    congr 1; push_cast
    rw [mul_comm (q : ℝ) (Q : ℝ), div_mul_eq_div_div]; field_simp
  rw [U, he, div_mul_eq_mul_div]
  congr 1
  apply mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0)
  let F (i j : ℕ) := W (q*Q) ((q*a+i-j : ℤ)*n)
  have h (i j : ℕ) :
      2 * (W (q*Q) (((i : ℤ)-j)*n) * W (q*Q) ((q : ℤ)*a*n)) = F i j + F j i := by
    rw [mul_comm (W _ _) (W _ _), ← mul_assoc, W_W]
    dsimp [F]
    congr 2 <;> ring
  rw [sum_mul]
  conv_lhs => arg 2; arg 2; ext; rw [sum_mul]
  simp only [mul_sum, h, sum_add_distrib]
  change (∑ i ∈ range Q, ∑ j ∈ range Q, F i j) +
    (∑ i ∈ range Q, ∑ j ∈ range Q, F j i) = _
  rw [sum_comm (f := fun i j => F j i), ← two_mul]
  simp only [F, mul_sum]

theorem phase_sum {q Q : ℕ} (hq : 0 < q) (hQ : 0 < Q) (t k : ℤ) :
    ∑ b ∈ range Q, W (q*Q) (t*(k+b*q)) =
      if t % Q = 0 then (Q : ℝ) * W q (t / Q * k) else 0 := by
  let x := 2 * π * (t : ℝ) * (k : ℝ) / ↑(q*Q : ℕ)
  have he (b : ℕ) :
      W (q*Q) (t*(k+b*q)) = cos (x + (2 * π * t / Q) * (b : ℝ)) := by
    rw [W_alt]
    dsimp [x]
    congr 1; push_cast; field_simp
  simp_rw [he]
  rw [wave_sum hQ]
  split_ifs with h
  · rw [W_alt]
    congr 2
    have hh := Int.ediv_mul_cancel (show (Q : ℤ) ∣ t from Int.dvd_of_emod_eq_zero h)
    unfold x
    conv_lhs => rw [← hh]
    push_cast; field_simp
  rfl

/-- All the weights over one residue add up to one. -/
theorem U_total {q Q : ℕ} (hq : 0 < q) (hQ : 0 < Q) (k : ℤ) :
    ∑ b ∈ range Q, U q Q (k+b*q) = 1 := by
  unfold U
  rw [← sum_div, sum_comm]
  have h (i : ℕ) (hi : i ∈ range Q) :
      (∑ b ∈ range Q, ∑ j ∈ range Q, W (q*Q) (((i : ℤ)-j)*(k+b*q))) = Q := by
    rw [sum_comm]
    simp_rw [phase_sum hq hQ]
    rw [sum_eq_single_of_mem i hi]
    · simp
    intro j hj hn
    rw [mem_range] at hi hj
    have he : ((i : ℤ) - j) % Q ≠ 0 := by
      intro hh
      have hm : (i : ℤ) - j ≡ 0 [ZMOD Q] := by simp [Int.ModEq,hh]
      have h' : (i : ℤ) ≡ j [ZMOD Q] := by simpa using hm.add_right (j : ℤ)
      have := modEq_small h' (by omega) (by omega) (by omega) (by omega)
      omega
    rw [ite_eq_right he]
  rw [sum_congr rfl h, sum_const, card_range, nsmul_eq_mul, ← sq, div_self (by positivity)]

end TruthMines.Results.CircularTheta
