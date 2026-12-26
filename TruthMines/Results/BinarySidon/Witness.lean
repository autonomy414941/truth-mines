module

public import TruthMines.Results.BinarySidon.Parameters

/-!
# Asymptotic matrix witness for the binary distance distribution
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix Filter

variable {n : ℕ}

def diagBound (n : ℕ) : ℝ := ((n:ℝ)+1)^4 * exp (-0.42527654 * n * log 2)

structure Witness (X : Cube n) (ρ : ℝ) : Prop where
  psd : X.PosSemidef
  unit : mass X = 1
  bound : ∑ x, X x x ^ 2 ≤ diagBound n
  high : 0.70110606 * n ≤ ρ
  positive : (tilt X - ρ • X).PosSemidef

theorem diagBound_of {X : Cube n}
    (h : minSize induced n * (∑ x, X x x ^ 2) ≤ ((n:ℝ)+1)^4 * (spectral bias angle n).rank) :
    ∑ x, X x x ^ 2 ≤ diagBound n := by
  apply le_of_mul_le_mul_left _ (show 0 < minSize induced n from exp_pos _)
  refine h.trans ((mul_le_mul_of_nonneg_left (spectral_rank bias_range angle n)
    (by positivity)).trans ?_)
  rw [minSize, diagBound, mul_left_comm (exp _), ← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply exp_le_exp.mpr
  linarith [mul_le_mul_of_nonneg_left entropy_gap (Nat.cast_nonneg (α := ℝ) n)]

theorem trial_energy (n : ℕ) :
    0.70110609 * n ≤ pair (trial bias angle n) (tilt (trial bias angle n)) := by
  rw [trial, tensor_tilt (seed_mass bias_range angle_range), mul_comm]
  exact mul_le_mul_of_nonneg_left contrast_lower (Nat.cast_nonneg _)

theorem eventually_witness : ∀ᶠ n : ℕ in atTop, ∃ (X : Cube n) (ρ : ℝ), Witness X ρ := by
  filter_upwards [eventually_gt_atTop 0,
    loss_small bias_range (by norm_num : (0:ℝ) < 0.00000000000000000001),
    retained_small induced_range] with n hn hs hd
  let d := mask (retained induced : Word n → Prop)
  have he : Fixed (diagonal d) := by
    apply fixed_diagonal
    intro σ x
    simp only [d, mask, retained_shuffle]
  have h1 := spectral_loss bias_range angle_range n
  have h2 := spatial_loss bias_range angle_range (retained induced : Word n → Prop)
  obtain ⟨X, ρ, hi, hx, hu, hr, ht, hρ, hp⟩ :=
    compressed_witness hn (trial_psd bias angle n) (tensor_mass (seed_mass bias_range angle_range) n)
      (fixed_tensor n _) (trial_energy n) (spectral_fixed bias angle n)
      (spectral_proj angle_range bias n) (h1.trans_le hs) (mask_proj _) he (h2.trans_le hd)
  exact ⟨X, ρ, hx, hu, diagBound_of ((diagonal_mass hi hx hr).trans ht), hρ, hp⟩

end TruthMines.Results.BinarySidon
