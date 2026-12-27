module

public import TruthMines.Results.VacuumHarmonicContinuation.LocalizedSlice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The two spatial interpolation inequalities on a full moving ball -/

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

variable {g : Sym2Field4} {U : Set V} {t R Λ : ℝ} {w u E : V → ℝ}
theorem density_nn (g : Sym2Field4) (p : V) : 0 ≤ density g p := Real.sqrt_nonneg _

theorem spatialK_nn {Λ : ℝ} (h : 0 < Λ) : 0 ≤ spatialK Λ := by
  have hk := zero_le_one.trans (track_big h).1
  unfold spatialK tensorK traceK traceCoeff
  positivity

def midK (Λ : ℝ) := cubicK (energyK Λ^2) (trackK Λ)

theorem midK_nn {Λ : ℝ} (h : 0 < Λ) : 0 ≤ midK Λ := by
  have hk := zero_le_one.trans (track_big h).1
  unfold midK cubicK cubicTerm
  positivity

namespace Localized

variable (b : Patch g U R Λ) (ht : t ∈ times R) (l : Localized g t w u E)
include b ht l

theorem control_Q :
    cut t (sizeQ g w u) ≤ spatialK Λ * (cut t (sizeP g w) + cut t E) := by
  have hp := l.cont_P b ht
  rw [← cut_add hp l.cost,← cut_mul]
  have hc := (((l.tensor_null b ht).cmul 2).sub
    ((l.scalar_null b ht).cmul traceCoeff)).cmul 32
  refine hc.drop (l.cont_Q b ht) ((hp.add l.cost).cmul _) ?_
  intro x hx
  obtain ⟨z,hw,he⟩ := l.inside x hx
  have hh := b.bound_ratio (point_outer ht (Metric.ball_subset_closedBall hx)) hw
  have h1 := mul_le_mul_of_nonneg_left hh (density_nn g (point t x))
  have h2 := mul_le_mul_of_nonneg_left he (spatialK_nn b.pos)
  unfold sizeQ sizeP
  linarith only [h1,h2]

theorem control_P : cut t (sizeP g w) ≤
    16 * energyK Λ^2 * trackK Λ * cut t (mixed g w) + midK Λ * cut t E := by
  have hm := l.cont_mixed b ht
  let k := 16 * energyK Λ^2 * trackK Λ
  rw [← cut_mul,← cut_mul (f := E),← cut_add (hm.cmul k) (l.cost.cmul (midK Λ))]
  have hc := (l.cubic_null b ht).cmul (4*energyK Λ^2)
  refine hc.drop (l.cont_P b ht) ((hm.cmul k).add (l.cost.cmul _)) ?_
  intro x hx
  obtain ⟨z,hw,he⟩ := l.inside x hx
  have hh := b.bound_cubic (point_outer ht (Metric.ball_subset_closedBall hx)) hw
  have h1 := mul_le_mul_of_nonneg_left hh (density_nn g (point t x))
  have h2 := mul_le_mul_of_nonneg_left he (midK_nn b.pos)
  unfold sizeP mixed
  unfold midK at h2 ⊢
  linarith only [h1,h2]

end Localized

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
