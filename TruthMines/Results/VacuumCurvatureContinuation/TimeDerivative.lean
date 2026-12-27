module

public import TruthMines.Results.VacuumCurvatureContinuation.ParallelTime
public import TruthMines.Results.VacuumCurvatureContinuation.Pointwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integration up one order on the original coordinate lines -/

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
open TruthMines.Results.VacuumCurvatureContinuation.Energy
namespace Estimates

open Time

def softened (g : Tensor) (E : Tetrad) (j : ℕ) (p : V) := Real.sqrt (1+square g E j p)

variable {g : Tensor} {E : Tetrad} {R Λ t : ℝ} {p : V}

theorem soft_cont (h : Data g E R Λ) (j : ℕ) : ContinuousOn (softened g E j) (cone R) :=
  fun _ hp => ((h.square_deriv hp j).continuousAt.const_add 1).sqrt.continuousWithinAt

theorem soft_lower (h : Data g E R Λ) (hp : p ∈ cone R) (j : ℕ) :
    amplitude g E j p ≤ softened g E j p := by
  rw [softened,← h.squared hp]
  exact (Real.sqrt_sq (amp_nn g E j p)).symm.trans_le
    (Real.sqrt_le_sqrt (le_add_of_nonneg_left zero_le_one))

theorem soft_deriv (h : Data g E R Λ) (j : ℕ) {x : Space} (hp : event t x ∈ cone R) :
    ∃ d, HasDerivAt (fun s => softened g E j (event s x)) d t ∧
      d ≤ scale Λ * amplitude g E (j+1) (event t x) := by
  let q := event t x
  have hp' : 0 < 1 + square g E j q := by rw [← h.squared hp];positivity
  have hd : HasDerivAt (fun s => square g E j (event s x)) (pderivE4 0 (square g E j) q) t :=
    by
      have he := (h.square_deriv hp j).hasFDerivAt.comp_hasDerivAt
        (l := Frame.square g E j) t (time_deriv x t)
      exact he
  have hs := Real.sqrt_pos.mpr hp'
  refine ⟨_,(hd.const_add 1).sqrt hp'.ne',?_⟩
  rw [div_le_iff₀ (mul_pos (by norm_num) hs)]
  have hh := mul_le_mul_of_nonneg_right (soft_lower h hp j)
    (mul_nonneg (scale_pos h.positive).le (amp_nn g E (j+1) q))
  change _ ≤ scale Λ * amplitude g E (j+1) q * (2 * softened g E j q)
  refine (le_abs_self _).trans ((time_gradient h hp j).trans ?_)
  unfold q at *
  linarith only [hh]

theorem below {s : ℝ} (hp : p ∈ cone R) (hs : s ∈ Icc (-R) (p 0)) :
    event s (space p) ∈ cone R := by
  refine ⟨hs.1,hs.2.trans_lt hp.2.1,?_⟩
  rw [event_time,space_event]
  exact hp.2.2.trans (neg_le_neg hs.2)

end Estimates

end TruthMines.Results.VacuumCurvatureContinuation
