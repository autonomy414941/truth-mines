module

public import TruthMines.Results.VacuumHarmonicContinuation.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Spatial control of the derivative of the normal trace -/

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

def normalTrace (g : Sym2Field4) (p : V) := -T g 2 p ![0,0]

def traceD (g : Sym2Field4) (p : V) (d : Idx) := -delta g 2 p d ![0,0]

def tracePart (A : Arr 3) : Direction := fun i => -A ![i,0,0]

def access (g : Sym2Field4) (p : V) := side (T g 3 p) + mag g 2 p ^ 2

def sourceJ (g : Sym2Field4) (p : V) := mag g 4 p + mag g 2 p * mag g 3 p

def normalMag (g : Sym2Field4) (p : V) := size (row (T g 3 p) 0)

def testPair (g : Sym2Field4) (Λ : ℝ) (p : V) := Λ * ip (T g 2 p) (row (T g 3 p) 0)

def trackK (Λ : ℝ) := 5000 * (1+Λ)^3

theorem trace_le (g : Sym2Field4) (p : V) : |normalTrace g p| ≤ mag g 2 p := by
  rw [normalTrace,abs_neg]
  exact T_bound g 2 p _

theorem access_nn (g : Sym2Field4) (p : V) : 0 ≤ access g p :=
  add_nonneg (side_nn _) (sq_nonneg _)

theorem sourceJ_nn (g : Sym2Field4) (p : V) : 0 ≤ sourceJ g p :=
  add_nonneg (mag_nn _ _ _) (mul_nonneg (mag_nn _ _ _) (mag_nn _ _ _))

theorem split_mag (g : Sym2Field4) (p : V) :
    mag g 3 p ≤ normalMag g p + side (T g 3 p) := size_parts _

theorem trace_rate (h : Region g U) (hp : p ∈ U) (d : Idx) :
    Rate g p d (normalTrace g) (traceD g p d) := by
  have he := (spinT h hp 2 d).time.time Fin.elim0
  simp only [slots,Finset.univ_eq_empty,Finset.sum_empty,add_zero] at he
  exact he.neg

theorem trace_swap_time (h : Region g U) (hp : p ∈ U) (hw : waveTime g U) (d : Idx) :
    |tracePart (T g 3 p) d| ≤ 3 * side (T g 3 p) := by
  let A := T g 3 p
  rw [tracePart,abs_neg]
  refine Fin.cases ?_ (fun j => ?_) d
  · change |slice A 0 0 ![0]| ≤ _
    have he : tr A = 0 := third_trace h hp hw
    rw [trace_solve,he,Pi.zero_apply,sub_zero]
    exact sum_abs3 fun i => ((fits_size (row A i.succ)).le (cut_spatial A i)) _
  exact (((fits_size (row A j.succ)).le (cut_spatial A j)) ![0,0]).trans
    (by linarith only [side_nn A])

namespace Patch

variable {R Λ : ℝ} (b : Patch g U R Λ) (hp : p ∈ outer R)
include b hp

theorem trace_diff (d : Idx) :
    |traceD g p d - tracePart (T g 3 p) d| ≤ 32 * Λ * mag g 2 p ^ 2 := by
  have he : traceD g p d - tracePart (T g 3 p) d = -shiftTerm g 2 p d ![0,0] := by
    change -(T g 3 p ![d,0,0] + shiftTerm g 2 p d ![0,0]) - -T g 3 p ![d,0,0] = _
    ring
  rw [he,abs_neg]
  refine ((fits_size _ _).trans (shift_bound b.geo (b.mem hp) (b.lapse_pos hp)
    (b.upper hp) 2 d)).trans_eq ?_
  push_cast
  ring

theorem trace_speed {v : Direction} (hv : v 0 = 1) (hc : causal (g p) v) :
    |slope v (normalTrace g) p| ≤ trackK Λ * access g p := by
  have he (d : Idx) : |derivAlong g p d (normalTrace g)| ≤
      32 * Λ * mag g 2 p ^ 2 + 3 * side (T g 3 p) := by
    rw [(trace_rate b.geo (b.mem hp) d).rate]
    simpa only [sub_add_cancel] using
      bound_add (b.trace_diff hp d) (trace_swap_time b.geo (b.mem hp) b.wave d)
  refine (b.transfer hp hv hc he).trans ?_
  have hl := b.pos
  have hs := side_nn (T g 3 p)
  have hy := mag_nn g 2 p
  apply sub_nonneg.mp
  unfold trackK access
  ring_nf
  positivity

end Patch

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
