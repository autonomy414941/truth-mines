module

public import TruthMines.Results.BinarySidon.Seed
public import TruthMines.Results.BinarySidon.Levels

/-!
# Spectral and diagonal restrictions of the product trial matrix
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BinarySidon

open Finset Function Real
open scoped Classical

open Matrix

def trial (q s : ℝ) (n : ℕ) := tensor n (seed q s)

def spectral (q s : ℝ) (n : ℕ) : Cube n :=
  tensor n (rot s) * diagonal (mask (typical q)) * (tensor n (rot s))ᵀ

variable {q s p : ℝ} {n : ℕ}

theorem mask_proj {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → Prop) :
    Proj (diagonal (mask f)) := proj_diag f

theorem mask_trace (f : Word n → Prop) {A : Cube n} (ha : ∀ x, A x x = prob p x) :
    (diagonal (mask f) * A).trace = 1 - loss p f := by
  rw [← prob_total p n, loss, ← sum_sub_distrib, trace]
  apply sum_congr rfl
  intro i _
  simp only [Matrix.diag_apply, diagonal_mul, ha, mask]
  split <;> simp

theorem trial_psd (q s : ℝ) (n : ℕ) : (trial q s n).PosSemidef := by
  rw [trial, seed, tensor_mul, tensor_mul, tensor_transpose, eig, tensor_diagonal]
  apply sandwich_psd
  apply PosSemidef.diagonal
  intro x
  exact prod_nonneg fun _ _ ↦ sqrt_nonneg _

theorem trial_sq (hq : q ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    trial q s n * (trial q s n)ᵀ = tensor n (rot s) * diagonal (prob q) * (tensor n (rot s))ᵀ := by
  rw [transpose_of_psd (trial_psd _ _ _), trial, ← tensor_mul, seed_sq hq hs,
    tensor_mul, tensor_mul, tensor_transpose, tensor_diagonal]
  rfl

theorem trial_diag (hq : q ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) (x : Word n) :
    (trial q s n * (trial q s n)ᵀ) x x = prob (spatial q s) x := by
  rw [transpose_of_psd (trial_psd _ _ _), trial, ← tensor_mul]
  simp only [tensor, of_apply, seed_diag hq hs, prob, product]

theorem spectral_fixed (q s : ℝ) (n : ℕ) : Fixed (spectral q s n) := by
  have he : Fixed (diagonal (mask (typical q : Word n → Prop))) :=
    fixed_diagonal fun σ x ↦ by simp only [mask, typical_shuffle]
  exact ((fixed_tensor n _).mul he).mul (fixed_tensor n _).trans

theorem spectral_proj (hs : s ∈ Set.Ioo (0:ℝ) 1) (q : ℝ) (n : ℕ) : Proj (spectral q s n) :=
  proj_rotate (tensor_orthogonal (rot_orthogonal hs) n) (mask_proj _)

theorem spectral_rank (hq : q ∈ Set.Ioo (0:ℝ) 1) (s : ℝ) (n : ℕ) :
    ((spectral q s n).rank : ℝ) ≤ exp (n * (binEntropy q + tol)) := by
  have h : (spectral q s n).rank ≤ (diagonal (mask (typical q : Word n → Prop))).rank :=
    (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
  rw [rank_diagonal, Fintype.card_subtype] at h
  have he (x : Word n) : mask (typical q) x ≠ 0 ↔ typical q x := by simp [mask]
  simp only [he] at h
  exact (Nat.cast_le.mpr h).trans (typical_count hq n)

theorem spectral_loss (hq : q ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1) (n : ℕ) :
    mass (trial q s n - spectral q s n * trial q s n) = loss q (typical q : Word n → Prop) := by
  have hu := tensor_orthogonal (rot_orthogonal hs) n
  have hp := spectral_proj hs q n
  have hm : mass (trial q s n) = 1 := tensor_mass (seed_mass hq hs) n
  rw [hp.pythagoras, hp.traced, hm, trial_sq hq hs, spectral, rotate_mul hu, rotate_trace hu,
      mask_trace _ (fun x ↦ diagonal_apply_eq _ _), sub_sub_cancel]

theorem spatial_loss (hq : q ∈ Set.Ioo (0:ℝ) 1) (hs : s ∈ Set.Ioo (0:ℝ) 1)
    (f : Word n → Prop) :
    mass (trial q s n - diagonal (mask f) * trial q s n) = loss (spatial q s) f := by
  have hp := mask_proj f
  have hm : mass (trial q s n) = 1 := tensor_mass (seed_mass hq hs) n
  rw [hp.pythagoras, hp.traced, hm, mask_trace _ (trial_diag hq hs), sub_sub_cancel]

end TruthMines.Results.BinarySidon
