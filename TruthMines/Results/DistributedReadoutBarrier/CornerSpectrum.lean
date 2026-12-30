module
public import TruthMines.Results.DistributedReadoutBarrier.CornerLayers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

import Mathlib.Tactic.FieldSimp
/-! Scalar multiplication on each layer, and the two-sided block formula. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section


namespace Corner

variable {α : Type} [Fintype α] [DecidableEq α] {S : ℕ → ColSpace α}
  {d i j : ℕ} {A B x θ φ ψ : ℝ} {C D X : Op α}

@[expose] public def spectral (S : ℕ → ColSpace α) (d : ℕ) (a : ℕ → ℂ) : Op α :=
  ∑ i ∈ range (d+1), (a i) • (P S d i)

public theorem left (hs : Monotone S) (hi : i ≤ d) (a : ℕ → ℂ) :
    P S d i * spectral S d a = a i • P S d i := by
  simp only [spectral,Matrix.mul_sum,Matrix.mul_smul,P_mul hs,smul_ite,smul_zero]
  rw [sum_ite_eq,ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hi))]

public theorem right (hs : Monotone S) (hi : i ≤ d) (a : ℕ → ℂ) :
    spectral S d a * P S d i = a i • P S d i := by
  simp only [spectral,Matrix.sum_mul,Matrix.smul_mul,P_mul hs,smul_ite,smul_zero]
  rw [sum_ite_eq',ite_eq_left (mem_range.mpr (Nat.lt_succ_of_le hi))]

public theorem adj (S : ℕ → ColSpace α) (d : ℕ) (a : ℕ → ℂ) :
    (spectral S d a)ᴴ = spectral S d (fun k => star (a k)) := by
  simp only [spectral,Matrix.conjTranspose_sum,Matrix.conjTranspose_smul,P_adj]

public theorem same_blocks (S : ℕ → ColSpace α) {L R : Op α} (d : ℕ)
    (he : ∀ i ≤ d, P S d i * L = P S d i * R) :
    L = R := by
  apply by_layers S d
  intro i hi j _
  rw [he i hi]

public theorem isometry (hs : Monotone S) {a : ℕ → ℂ} (ha : ∀ i ≤ d, ‖a i‖ = 1) :
    (spectral S d a)ᴴ * spectral S d a = 1 := by
  apply same_blocks S d
  intro i hi
  rw [adj,← Matrix.mul_assoc,left hs hi,Matrix.smul_mul,left hs hi,smul_smul,
    Complex.star_def,Complex.conj_mul',ha i hi]
  simp

public theorem real_adj (S : ℕ → ColSpace α) (d : ℕ) (a : ℕ → ℝ) :
    spectral S d (fun j => (a j:ℂ)) |>.IsHermitian := by
  rw [Matrix.IsHermitian,adj]
  simp

public theorem block_spectral (hs : Monotone S) (hi : i ≤ d) (hj : j ≤ d)
    (a b : ℕ → ℂ) (L : Op α) :
    P S d i * (spectral S d a * L * spectral S d b) * P S d j =
      (a i * b j) • (P S d i * L * P S d j) := by
  rw [← Matrix.mul_assoc (P S d i), Matrix.mul_assoc _ (spectral S d b),
    ← Matrix.mul_assoc (P S d i), left hs hi,right hs hj,
    Matrix.smul_mul,Matrix.smul_mul,Matrix.mul_smul,smul_smul]

end Corner

end
end TruthMines.Results.DistributedReadoutBarrier
