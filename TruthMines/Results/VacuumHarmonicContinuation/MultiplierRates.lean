module

public import TruthMines.Results.VacuumHarmonicContinuation.Multipliers
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Product rules for the spatial currents -/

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
variable (h : Region g U) (hp : p ∈ U) (hw : ContDiffAt ℝ 1 w p)
include h hp hw

theorem cubic_rate (d : Idx) :
    Rate g p d (cubicW g w) (derivAlong g p d w * highLen g p + w p * highRate g p d) :=
  (show Rate g p d w _ from ⟨hw,rfl⟩).mul (high_rate h hp d)

variable (hu : ContDiffAt ℝ 1 u p)
include hu

theorem scalar_rate (d : Idx) :
    Rate g p d (scalarW g w u)
      (derivAlong g p d w * ratioSq (traceLen g p) (u p)^2 +
        w p * (2 * ratioSq (traceLen g p) (u p) *
          (derivAlong g p d u * traceLen g p^2 + u p * traceSqD g p d))) := by
  have hd : Rate g p d w (derivAlong g p d w) := ⟨hw,rfl⟩
  have he : Rate g p d u (derivAlong g p d u) := ⟨hu,rfl⟩
  refine (hd.mul (along_pow (he.mul (trace_sq_rate h hp d)) 2)).congr ?_
  simp only [ratioSq,Nat.cast_ofNat,Nat.reduceSub,pow_one]

theorem tensor_rate (d : Idx) :
    Rate g p d (tensorW g w u)
      (derivAlong g p d w * ratioSq (side (T g 3 p)) (u p)^2 * u p +
        3*w p*ratioSq (side (T g 3 p)) (u p)^2 * derivAlong g p d u +
        2*w p*ratioSq (side (T g 3 p)) (u p)*u p^2 * F2D g p d) := by
  have hd : Rate g p d w (derivAlong g p d w) := ⟨hw,rfl⟩
  have he : Rate g p d u (derivAlong g p d u) := ⟨hu,rfl⟩
  refine ((hd.mul (along_pow (he.mul (F2_rate h hp d)) 2)).mul he).congr ?_
  unfold ratioSq F2
  push_cast
  ring

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
