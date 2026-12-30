module
public import TruthMines.Results.DistributedReadoutBarrier.CornerSpectrum
public import TruthMines.Results.DistributedReadoutBarrier.CornerSupport
public import TruthMines.Results.DistributedReadoutBarrier.CornerAngles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Averaging opposite rotations multiplies each block by a cosine. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

open Real
variable {α : Type} [Fintype α] [DecidableEq α] {S : ℕ → ColSpace α}
  {d i j : ℕ} {A B x θ φ ψ : ℝ} {C D X : Op α}

@[expose] public def turn (S : ℕ → ColSpace α) (d : ℕ) (θ φ : ℝ) :=
  spectral S d (fun i => phase (arg d θ φ i))

@[expose] public def scaleOp (S : ℕ → ColSpace α) (d : ℕ) (x : ℝ) :=
  spectral S d (fun i => (scale d x i : ℂ))

@[expose] public def Z (S : ℕ → ColSpace α) (d : ℕ) := spectral S d (fun i => (alternating i:ℂ))

@[expose] public def ends (S : ℕ → ColSpace α) (d : ℕ) := P S d 0 + P S d d

@[expose] public def both (U L : Op α) := Uᴴ * L * U + U * L * Uᴴ

public theorem turn_unitary (hs : Monotone S) (d : ℕ) (θ φ : ℝ) :
    (turn S d θ φ)ᴴ * turn S d θ φ = 1 := by
  exact isometry hs (fun i _ => phase_norm (arg d θ φ i))

public theorem z_unitary (hs : Monotone S) (d : ℕ) : (Z S d)ᴴ * Z S d = 1 := by
  apply isometry hs
  intro i _
  simp [alternating,norm_pow]

public theorem z_adj (S : ℕ → ColSpace α) (d : ℕ) : (Z S d)ᴴ = Z S d :=
  (real_adj S d alternating).eq

public theorem scale_adj (S : ℕ → ColSpace α) (d : ℕ) (x : ℝ) :
    (scaleOp S d x)ᴴ = scaleOp S d x := (real_adj S d (scale d x)).eq

public theorem ends_adj (S : ℕ → ColSpace α) (d : ℕ) : (ends S d)ᴴ = ends S d := by
  simp only [ends,Matrix.conjTranspose_add,P_adj]

public theorem turn_block (hs : Monotone S) (hi : i ≤ d) (hj : j ≤ d)
    (θ φ : ℝ) (L : Op α) :
    P S d i * both (turn S d θ φ) L * P S d j =
      (↑(2*cos (arg d θ φ j - arg d θ φ i)):ℂ) • (P S d i * L * P S d j) := by
  rw [both,turn,adj,Matrix.mul_add,Matrix.add_mul,block_spectral hs hi hj,
    block_spectral hs hi hj,← add_smul,paired_cos]

public theorem both_fixed (hs : Monotone S) (hd : fixed S d D) (θ φ : ℝ) :
    both (turn S d θ φ) D = (2:ℂ) • D := by
  apply by_layers S d
  intro i hi j hj
  rw [turn_block hs hi hj, Matrix.mul_smul, Matrix.smul_mul]
  by_cases h : i = j
  · simp [h]
  · rw [fixed_block hs hd h,smul_zero,smul_zero]

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
