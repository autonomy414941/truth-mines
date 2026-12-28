module

public import TruthMines.Results.ZetaMultiplicity.Truncate
import Mathlib.Tactic.Linarith

/-! # Cancellation between different frequencies on an arithmetic progression

The step is chosen so that the exponential map is bi-Lipschitz on the
whole range of frequency differences after rescaling.
-/

@[expose] public noncomputable section

open Finset Real

namespace TruthMines.ZetaMultiplicity

/-- Reciprocal of the mesh size. -/
def mesh (N : ℕ) : ℝ := 64 * N

/-- A grid starting at `-T`. -/
def grid (N : ℕ) (T : ℝ) (k : ℕ) : ℝ := -T + k / mesh N

theorem mesh_pos {N : ℕ} (hN : 0 < N) : 0 < mesh N := by unfold mesh; positivity

theorem mesh_le {N : ℕ} (hN : 0 < N) : 64 ≤ mesh N := by
  unfold mesh
  have h : (1:ℝ) ≤ N := by exact_mod_cast hN
  linarith

private lemma log_gap {m n : ℕ} {X : ℝ} (hm : 0 < m) (hmn : m < n) (hn : (n : ℝ) ≤ X) :
    1 ≤ X * (log n - log m) := by
  have hn' := hm.trans hmn
  have hle : (m:ℝ) + 1 ≤ n := by exact_mod_cast hmn
  have he := log_le_sub_one_of_pos (show (0:ℝ) < m/n by positivity)
  rw [log_div (by positivity) (by positivity)] at he
  have hb : (1 : ℝ) / n ≤ log n - log m := by
    have hu : (m:ℝ)/n + 1/n ≤ 1 := by
      rw [← add_div, div_le_one (by positivity)]
      exact hle
    linarith
  exact ((div_le_iff₀' (by positivity : 0 < (n : ℝ))).mp hb).trans
    (mul_le_mul_of_nonneg_right hn (le_trans (by positivity) hb))

private lemma norm_lower {x : ℝ} (hx : |x| ≤ 1/2) :
    |x| ≤ 2 * ‖Complex.exp (↑x * Complex.I) - 1‖ := by
  let z := (x : ℂ) * Complex.I
  have he : ‖z‖ = |x| := by simp [z]
  have hu : ‖z‖ - ‖Complex.exp z - 1‖ ≤ ‖z‖^2 := by
    apply (norm_sub_norm_le z _).trans
    rw [norm_sub_rev]
    exact Complex.norm_exp_sub_one_sub_id_le (by rw [he]; linarith)
  change |x| ≤ 2 * ‖Complex.exp z - 1‖
  rw [he] at hu
  nlinarith [abs_nonneg x]

private lemma geometric {H X x : ℝ} (hH : 0 < H) (hX : 0 < X)
    (hu : |x| ≤ H/2) (hl : 1 ≤ X * |x|) (L : ℕ) :
    ‖∑ k ∈ range L, (phase x (1/H))^k‖ ≤ 4 * H * X := by
  let z := phase x (1/H)
  let a := ∑ k ∈ range L, z^k
  have hn := norm_lower (x := -x * (1/H)) (by
    rw [← div_eq_mul_one_div, abs_div, abs_neg, abs_of_pos hH, div_le_iff₀ hH]; linarith)
  change |-x * (1/H)| ≤ 2 * ‖z - 1‖ at hn
  rw [← div_eq_mul_one_div, abs_div, abs_neg, abs_of_pos hH, div_le_iff₀ hH] at hn
  have h1 := hl.trans (mul_le_mul_of_nonneg_left hn hX.le)
  have h2 : ‖a‖ * ‖z - 1‖ ≤ 2 := by
    rw [← norm_mul, show a * (z - 1) = _ from geom_sum_mul z L]
    exact (norm_sub_le _ _).trans (by simp [z, norm_pow]; norm_num)
  change ‖a‖ ≤ _
  calc
    ‖a‖ ≤ ‖a‖ * (X * (2 * ‖z - 1‖ * H)) := le_mul_of_one_le_right (norm_nonneg _) h1
    _ = 2 * H * X * (‖a‖ * ‖z - 1‖) := by ring
    _ ≤ 2 * H * X * 2 := by gcongr
    _ = _ := by ring

private lemma phase_grid (x : ℝ) (N : ℕ) (T : ℝ) (k : ℕ) :
    phase x (grid N T k) = phase x (-T) * (phase x (1 / mesh N)) ^ k := by
  rw [phase, phase, phase, ← Complex.exp_nat_mul, ← Complex.exp_add, grid]
  push_cast
  congr 1
  ring

theorem different_frequencies {N m n : ℕ} (hN : 0 < N) (hm : m ∈ cutoff N)
    (hn : n ∈ cutoff N) (hne : m ≠ n) (T : ℝ) (L : ℕ) :
    ‖∑ k ∈ range L, phase (log m - log n) (grid N T k)‖ ≤
      4 * mesh N * exp (32 * N) := by
  have hu : |log m - log n| ≤ mesh N / 2 := by
    unfold mesh
    rw [abs_le]
    constructor <;> linarith [cutoff_log hm, cutoff_log hn,
      log_natCast_nonneg m, log_natCast_nonneg n]
  have hl : 1 ≤ exp (32 * N) * |log m - log n| := by
    obtain ⟨hlm, hum⟩ := mem_cutoff.mp hm
    obtain ⟨hln, hun⟩ := mem_cutoff.mp hn
    rcases lt_or_gt_of_ne hne with h|h
    · rw [abs_sub_comm]
      exact (log_gap hlm h hun).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le)
    exact (log_gap hln h hum).trans (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le)
  simp_rw [phase_grid]
  rw [← mul_sum, norm_mul, phase_norm, one_mul]
  exact geometric (mesh_pos hN) (exp_pos _) hu hl L

end TruthMines.ZetaMultiplicity
