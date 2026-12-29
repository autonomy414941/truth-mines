module

public import TruthMines.Results.VacuumHarmonicContinuation.SpatialCurrent
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Observer and connection costs of the spatial current -/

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

def extra (Λ : ℝ) (r : ℕ) (y x : ℝ) := 2^r * (r*(4*(Λ*y*x)))

def divSpace (g : Sym2Field4) (r : ℕ) := divergence g (vector g (spatialFlow g r))

namespace Patch

variable {R Λ : ℝ} (b : Patch g U R Λ) (hp : p ∈ outer R)
include b hp

theorem spatial_error (r : ℕ) :
    let y := mag g 2 p
    let x := mag g r p
    let u := mag g (r+1) p
    let v := mag g (r+2) p
    |divSpace g r p - side (T g (r+1) p)^2| ≤
      3 * (extra Λ r y x * u + x * (v + extra Λ (r+1) y u)) + 16 * (Λ*y*(x*u)) := by
  dsimp only [divSpace]
  rw [div_step b.geo (b.mem hp) (spatial_step b.geo (b.mem hp) r),trace_spatial,
    add_assoc,add_sub_cancel_left]
  refine bound_add (sum_abs3 fun i => ?_) (div_error b.geo (b.mem hp) (b.lapse_pos hp)
    (b.upper hp) fun i => (spatial_bound g p r i).trans
      (mul_le_mul_of_nonneg_left (side_le _) (mag_nn _ _ _)))
  have he := shift_bound b.geo (b.mem hp) (b.lapse_pos hp) (b.upper hp) r i.succ
  have hd := delta_bound b.geo (b.mem hp) (b.lapse_pos hp) (b.upper hp) (r+1) i.succ
  refine bound_add ((ip_size _ _).trans ?_) ((ip_size _ _).trans ?_)
  · exact mul_le_mul he (cut_size _ _) (size_nn _) ((size_nn _).trans he)
  exact mul_le_mul_of_nonneg_left ((cut_size _ _).trans hd) (size_nn _)

theorem low_spatial :
    |divSpace g 2 p - side (T g 3 p)^2| ≤
    trackK Λ * mag g 2 p * sourceJ g p := by
  refine (b.spatial_error hp 2).trans ?_
  have hl := b.pos
  have hy := mag_nn g 2 p
  have hs := mag_nn g 3 p
  have hj := mag_nn g 4 p
  apply sub_nonneg.mp
  dsimp only [sourceJ,extra,trackK]
  push_cast
  ring_nf
  positivity

theorem high_spatial :
    |divSpace g 3 p - side (T g 4 p)^2| ≤
    trackK Λ * mag g 3 p * (mag g 5 p + mag g 2 p * mag g 4 p) := by
  refine (b.spatial_error hp 3).trans ?_
  have hl := b.pos
  have hy := mag_nn g 2 p
  have hs := mag_nn g 3 p
  have hj := mag_nn g 4 p
  have hv := mag_nn g 5 p
  apply sub_nonneg.mp
  dsimp only [extra,trackK]
  push_cast
  ring_nf
  positivity

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
