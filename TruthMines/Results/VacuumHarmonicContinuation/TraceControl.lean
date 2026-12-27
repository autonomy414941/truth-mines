module

public import TruthMines.Results.VacuumHarmonicContinuation.TraceFlow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Divergence and length estimates of the projected trace gradient -/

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

namespace Patch

variable {R Λ : ℝ} (b : Patch g U R Λ) (hp : p ∈ outer R)
include b hp

theorem trace_square (d : Idx) :
    |traceSqD g p d| ≤ trackK Λ * traceLen g p * sourceJ g p := by
  have he := sum_abs4 fun i => bound_mul (trace_entry g p i) (trace_derivative_le g p d i)
  rw [traceSqD,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [he,mul_le_mul_of_nonneg_left (b.three hp d) (trace_len_nn g p)]

theorem trace_div :
    |divergence g (vector g (traceFlow g)) p| ≤ 2 * trackK Λ * sourceJ g p := by
  rw [div_step b.geo (b.mem hp) (trace_step b.geo (b.mem hp))]
  have ht : |traceDir (traceFlowD g p)| ≤ trackK Λ * sourceJ g p := by
    have he (d : Idx) : |traceFlowD g p d d| ≤ trackK Λ * sourceJ g p / 4 := by
      linarith only [trace_derivative_le g p d d,b.three hp d,size_nn (delta g 3 p d)]
    exact (sum_abs4 he).trans_eq (by ring)
  have hv (i : Idx) : |traceFlow g p i| ≤ mag g 3 p :=
    (trace_entry g p i).trans ((trace_len_le g p).trans (side_le _))
  refine (bound_add ht (div_error b.geo (b.mem hp) (b.lapse_pos hp) (b.upper hp) hv)).trans ?_
  have hl := b.pos
  have hy := mag_nn g 2 p
  have hs := mag_nn g 3 p
  have hj := mag_nn g 4 p
  apply sub_nonneg.mp
  unfold trackK sourceJ
  ring_nf
  positivity

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
