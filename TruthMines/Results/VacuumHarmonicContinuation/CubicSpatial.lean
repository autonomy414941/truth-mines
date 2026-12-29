module

public import TruthMines.Results.VacuumHarmonicContinuation.TensorSpatial
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Integration at the intermediate derivative order -/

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

variable {w u : V → ℝ} {z R Λ : ℝ}
namespace Patch

variable (b : Patch g U R Λ) (hp : p ∈ outer R) (hw : Weights g p w u z)
include b hp hw

theorem cubic_remainder (i : J) :
    let s := mag g 3 p
    let m := highLen g p
    let l := mag g 5 p
    let k := trackK Λ
    |derivAlong g p i.succ (cubicW g w) * spatialFlow g 3 p i.succ| ≤
      (z*w p*m + w p * (k * (l + mag g 2 p * mag g 4 p))) * (s*m) := by
  rw [(cubic_rate b.geo (b.mem hp) hw.reg i.succ).rate]
  refine bound_mul (bound_add (bound_mul (hw.grad i) (held (high_pos _ _).le))
    (bound_mul (held hw.nn) (b.high_rate_bound hp i.succ))) ?_
  exact (spatial_bound _ _ _ _).trans <| mul_le_mul_of_nonneg_left
    ((side_le _).trans (high_le g p)) (mag_nn _ _ _)

theorem cubic_balance :
    let m := highLen g p
    let s := mag g 3 p
    let k := trackK Λ
    |cubicDiv g w p - w p*m*side (T g 4 p)^2| ≤
      w p*m*s*(4*k*mag g 5 p + (3+4*k)*z*m) := by
  have hf := sum_abs3 fun i => b.cubic_remainder hp hw i
  have hd := spatial_product b.geo (b.mem hp) (spatial_step b.geo (b.mem hp) 3)
    (spatial_zero g p 3) (cubic_rate b.geo (b.mem hp) hw.reg 0).regular
  have he := mul_le_mul hw.cost (high_le g p) (mag_nn g 4 p) hw.pos
  have ht : 0 ≤ cubicW g w p := mul_nonneg hw.nn (high_pos _ _).le
  have hk : 0 ≤ trackK Λ := le_trans zero_le_one (track_big b.pos).1
  have hh := mul_le_mul_of_nonneg_left he
    (mul_nonneg (mul_nonneg ht (mag_nn g 3 p)) hk)
  dsimp only [cubicDiv]
  rw [hd,cubicW,add_sub_right_comm,← mul_sub]
  refine (bound_add (bound_mul (held ht) (b.high_spatial hp)) hf).trans ?_
  unfold cubicW at hh ⊢
  linarith only [hh]

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
