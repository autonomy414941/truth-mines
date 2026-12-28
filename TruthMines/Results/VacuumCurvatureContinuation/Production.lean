module

public import TruthMines.Results.VacuumCurvatureContinuation.Current
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Summing the lower curvature products -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open Average
open TruthMines.Results.VacuumCurvatureContinuation.Frame
namespace Energy

def quadratic (A : ℕ → V → ℝ) (j : ℕ) (p : V) :=
  ∑ i ∈ Finset.range j, A i p * A (j-1-i) p

def source (g : Tensor) (E : Tetrad) (j : ℕ) (p : V) := quadratic (amplitude g E) j p

def divergence (J : Idx → V → ℝ) (p : V) := ∑ i, pderivE4 i (J i) p

variable {g : Tensor} {E : Tetrad} {u : V → Col} {R Λ z : ℝ} {p : V}

theorem source_nn (g : Tensor) (E : Tetrad) (j : ℕ) (p : V) :
    0 ≤ source g E j p :=
  Finset.sum_nonneg (s := Finset.range j) fun i _ =>
    mul_nonneg (amp_nn g E i p) (amp_nn g E (j-1-i) p)

theorem source_cont (h : Data g E R Λ) (j : ℕ) : ContinuousOn (source g E j) (cone R) :=
  continuousOn_finsetSum (Finset.range j) fun i _ => (h.amp_cont i).mul (h.amp_cont (j-1-i))

theorem adjust_mono {i j : ℕ} (hi : i ≤ j) : adjust i ≤ adjust j :=
  pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 8) (Nat.add_le_add_right hi _)

theorem source_le (h : Data g E R Λ) (hp : p ∈ cone R) (f : Fit g E p u z) (j : ℕ) :
    quadratic (normAt g u) j p ≤ adjust j ^ 2 * source g E j p := by
  have he (i : ℕ) (hi : i ≤ j) : normAt g u i p ≤ adjust j * amplitude g E i p :=
    (compare_norm h hp f i).forward.trans
      (mul_le_mul_of_nonneg_right (adjust_mono hi) (amp_nn _ _ _ _))
  rw [source,quadratic,quadratic,Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  have hs := Finset.mem_range.mp hi
  refine (mul_le_mul (he i hs.le) (he _ (by omega : j-1-i ≤ j)) (norm_nn _ _ _ _)
    (mul_nonneg (adjust_pos _).le (amp_nn _ _ _ _))).trans_eq ?_
  ring

def production (g : Tensor) (E : Tetrad) (j : ℕ) (z : ℝ) (p : V) :=
  z * amplitude g E j p ^ 2 + amplitude g E j p * source g E j p

theorem production_nn (hz : 0 ≤ z) (g : Tensor) (E : Tetrad) (j : ℕ) (p : V) :
    0 ≤ production g E j z p :=
  add_nonneg (mul_nonneg hz (sq_nonneg _)) (mul_nonneg (amp_nn _ _ _ _) (source_nn _ _ _ _))

def price (Λ C : ℝ) (j : ℕ) :=
  (8 * (j:ℝ) + 18) * loss Λ * adjust j ^ 2 + C * adjust j ^ 3

theorem price_pos (hl : 0 < Λ) {C : ℝ} (hc : 0 ≤ C) (j : ℕ) : 0 < price Λ C j := by
  have := loss_pos hl
  have := adjust_pos j
  unfold price
  positivity

end Energy

end TruthMines.Results.VacuumCurvatureContinuation
