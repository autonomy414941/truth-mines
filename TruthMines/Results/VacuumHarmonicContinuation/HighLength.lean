module

public import TruthMines.Results.VacuumHarmonicContinuation.TraceControl
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! # Smooth length at the intermediate order -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

def highLen (g : Sym2Field4) (q : V) := Real.sqrt (1 + mag g 4 q ^ 2)

def highRate (g : Sym2Field4) (p : V) (d : Idx) :=
  ip (T g 4 p) (delta g 4 p d) / highLen g p

theorem high_pos (g : Sym2Field4) (p : V) : 0 < highLen g p := by
  unfold highLen
  positivity

theorem high_sq (g : Sym2Field4) (p : V) : highLen g p ^ 2 = 1 + mag g 4 p ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem high_le (g : Sym2Field4) (p : V) : mag g 4 p ≤ highLen g p :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_left zero_le_one)

theorem high_cont (h : Region g U) : ContinuousOn (highLen g) U :=
  (continuousOn_const.add ((mag_cont h 4).pow 2)).sqrt

theorem high_rate (h : Region g U) (hp : p ∈ U) (d : Idx) :
    Rate g p d (highLen g) (highRate g p d) := by
  have he := (Rate.const g p d 1).add (mag_sq_rate h hp 4 d)
  refine (along_sqrt he (by positivity)).congr ?_
  rw [zero_add,highRate,highLen]
  have hv := high_pos g p
  unfold highLen at hv
  field_simp

namespace Patch
variable {R Λ : ℝ} (b : Patch g U R Λ) (hp : p ∈ outer R)
include b hp

theorem high_rate_bound (d : Idx) :
    |highRate g p d| ≤ trackK Λ * (mag g 5 p + mag g 2 p * mag g 4 p) := by
  rw [highRate,abs_div,abs_of_pos (high_pos g p),div_le_iff₀ (high_pos g p),mul_comm]
  refine (ip_size _ _).trans (mul_le_mul (high_le _ _) ?_ (size_nn _) (high_pos _ _).le)
  refine (delta_bound b.geo (b.mem hp) (b.lapse_pos hp) (b.upper hp) 4 d).trans ?_
  have hl := b.pos
  have hy := mag_nn g 2 p
  have hj := mag_nn g 4 p
  have hv := mag_nn g 5 p
  apply sub_nonneg.mp
  unfold trackK
  push_cast
  ring_nf
  positivity

theorem high_recover :
    highLen g p ^ 2 ≤ 1 + 2*energyK Λ^2 *
      (side (T g 4 p)^2 + (mag g 2 p * mag g 3 p)^2) := by
  rw [high_sq]
  have he := pow_le_pow_left₀ (mag_nn g 4 p)
    (recover_time b.geo (b.mem hp) (b.lapse_pos hp) (b.upper hp) b.wave) 2
  linarith only [he,mul_nonneg (sq_nonneg (energyK Λ))
    (sq_nonneg (side (T g 4 p) - mag g 2 p * mag g 3 p))]

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
