module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A finite kernel on the closed unit disk

The real part of the triangular sum is bounded below on the disk
by an elementary form of Fejér positivity. The saving of two powers
at zero, after taking out the linear term, will allow us to sum the
kernel over a divisor of convergence exponent one.
-/

@[expose] public noncomputable section

open Complex Finset

namespace TruthMines.ZetaMultiplicity

/-- Triangularly weighted powers, without the constant term. -/
def fejer (N : ℕ) (z : ℂ) : ℝ :=
  ∑ n ∈ range N, ((N : ℝ) - n) * (z ^ (n + 1)).re

private lemma fejer_succ (N : ℕ) (z : ℂ) :
    fejer (N+1) z = fejer N z + (z * ∑ n ∈ range (N+1), z ^ n).re := by
  rw [mul_sum, re_sum]
  simp only [← pow_succ', fejer, sum_range_succ, Nat.cast_add, Nat.cast_one]
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  · exact sum_congr rfl fun i _ => by ring
  · ring

theorem fejer_pos {z : ℂ} (hz : ‖z‖ ≤ 1) (N : ℕ) :
    normSq (∑ i ∈ range (N+1), z ^ i) ≤ N + 1 + 2 * fejer N z := by
  induction N with
  | zero => simp [fejer]
  | succ N ih =>
    rw [geom_sum_succ, normSq_add, normSq_mul, normSq_one, map_one, mul_one, fejer_succ]
    have hn : normSq z ≤ 1 := by rw [normSq_eq_norm_sq]; nlinarith [norm_nonneg z]
    push_cast
    linarith [mul_le_of_le_one_left (normSq_nonneg (∑ i ∈ range (N+1), z ^ i)) hn]

theorem fejer_lower {z : ℂ} (hz : ‖z‖ ≤ 1) {N : ℕ} (hn : 1 ≤ N) :
    -(N : ℝ) ≤ fejer N z := by
  have hb : (1 : ℝ) ≤ N := by exact_mod_cast hn
  linarith [(normSq_nonneg _).trans (fejer_pos hz N)]

private lemma mass (N : ℕ) :
    ∑ n ∈ range N, ((N : ℝ) - n) = N * ((N : ℝ) + 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    push_cast
    simp_rw [show ∀ x : ℝ, N + 1 - x = (N : ℝ) - x + 1 from fun x => by ring]
    rw [sum_add_distrib, ih, sum_const, card_range, nsmul_eq_mul]
    ring

private lemma power_bound {z : ℂ} (hz : ‖z‖ ≤ 1) (n : ℕ) :
    ‖z ^ n - 1‖ ≤ n * ‖z - 1‖ := by
  rw [← geom_sum_mul, norm_mul]
  refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans ?_) (norm_nonneg _)
  simpa using sum_le_sum (s := range n) (f := fun i => ‖z ^ i‖) (g := fun _ => (1 : ℝ))
    (fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz)

theorem fejer_near {z : ℂ} (hz : ‖z‖ ≤ 1) {N : ℕ} (h : N * ‖z - 1‖ ≤ 1 / 2) :
    (N : ℝ) ^ 2 / 4 ≤ fejer N z := by
  calc
    _ ≤ (∑ n ∈ range N, ((N : ℝ) - n)) * (1 / 2) := by
      rw [mass]
      nlinarith [(Nat.cast_nonneg N : 0 ≤ (N : ℝ))]
    _ ≤ _ := by
      rw [sum_mul]
      refine sum_le_sum fun i hi => ?_
      have hN : ((i+1 : ℕ) : ℝ) ≤ N := by exact_mod_cast mem_range.mp hi
      have hb := (abs_re_le_norm _).trans <| (power_bound hz (i+1)).trans
        ((mul_le_mul_of_nonneg_right hN (norm_nonneg _)).trans h)
      rw [sub_re, one_re, abs_le] at hb
      push_cast at hN
      exact mul_le_mul_of_nonneg_left (by linarith [hb.1]) (by linarith)

private lemma geom_bound {x : ℝ} (h : 0 ≤ x) (h' : x ≤ 1 / 2) (N : ℕ) :
    ∑ i ∈ range N, x ^ i ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [geom_sum_succ]
    linarith [mul_le_mul_of_nonneg_left ih h]

theorem fejer_tail {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) (N : ℕ) :
    |fejer N z - N * z.re| ≤ 2 * N * ‖z‖ ^ 2 := by
  cases N with
  | zero => simp [fejer]
  | succ N =>
    rw [fejer, sum_range_succ']
    simp only [Nat.cast_zero, sub_zero, zero_add, pow_one, add_sub_cancel_right]
    refine (abs_sum_le_sum_abs ..).trans ?_
    calc
      _ ≤ ∑ i ∈ range N, (((N+1 : ℕ) : ℝ) * ‖z‖ ^ 2) * ‖z‖ ^ i := by
        refine sum_le_sum fun i hi => ?_
        have h : ((i+1 : ℕ) : ℝ) ≤ ((N+1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (mem_range.mp hi).le
        rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr h)]
        refine (mul_le_mul (sub_le_self _ (Nat.cast_nonneg _)) (abs_re_le_norm _)
          (abs_nonneg _) (Nat.cast_nonneg _)).trans_eq ?_
        rw [norm_pow, show i + 1 + 1 = i + 2 by omega, pow_add]
        ring
      _ ≤ _ := by
        rw [← mul_sum]
        exact (mul_le_mul_of_nonneg_left (geom_bound (norm_nonneg _) hz N)
          (by positivity)).trans_eq (by ring)

end TruthMines.ZetaMultiplicity
