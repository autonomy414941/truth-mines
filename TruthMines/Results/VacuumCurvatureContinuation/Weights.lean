module

public import TruthMines.Results.VacuumCurvatureContinuation.Budget
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Powers of time remaining to the end -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCurvatureContinuation

open TruthMines.Results.VacuumCumulativeContinuation

namespace Time

def weight (d t : ℝ) := (-t)^d

variable {t : ℝ}

theorem weight_pos (ht : t < 0) (d : ℝ) : 0 < weight d t :=
  Real.rpow_pos_of_pos (neg_pos.mpr ht) d

theorem weight_cont (R d : ℝ) : ContinuousOn (weight d) (span R) :=
  continuousOn_id.neg.rpow_const fun _ ht => .inl (neg_pos.mpr ht.2).ne'

theorem weight_mul (ht : t < 0) (a b : ℝ) :
    weight a t * weight b t = weight (a+b) t :=
  (Real.rpow_add (neg_pos.mpr ht) a b).symm

theorem weight_time (ht : t < 0) (d : ℝ) : (-t) * weight d t = weight (d+1) t := by
  rw [← weight_mul ht, mul_comm]
  simp [weight]

theorem weight_diff (ht : t < 0) (d : ℝ) :
    HasDerivAt (weight d) (-d * weight (d-1) t) t := by
  unfold weight
  simpa only [Pi.neg_apply,neg_mul,one_mul] using
    ((hasDerivAt_id' t).neg.rpow_const (p := d) (.inl (neg_pos.mpr ht).ne'))

end Time

end TruthMines.Results.VacuumCurvatureContinuation
