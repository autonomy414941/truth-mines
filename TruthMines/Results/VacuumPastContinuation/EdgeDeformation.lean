module

public import TruthMines.Results.VacuumPastContinuation.TimeSymbols
public import TruthMines.Results.VacuumPastContinuation.EdgeWindow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # A slice maximum for the full normal deformation -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumPastContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCurvatureContinuation
open TruthMines.Results.VacuumCurvatureContinuation.Fermi
open TruthMines.Results.VacuumCurvatureContinuation.Frame
open Travel
namespace Geometry

open TruthMines.Results.VacuumCurvatureContinuation.Radial
open TruthMines.Results.VacuumCumulativeContinuation

namespace Edge

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (E : Edge P S₀ c) {q : V}

theorem homogeneous (L B : ℝ) {z : ℝ} (hz : 0 ≤ z) :
    shapeBound L (B*z) = z * shapeBound L B := by
  have h : Fermi.cost L (B*z) = z * Fermi.cost L B := by unfold Fermi.cost; ring
  unfold shapeBound
  simp only [h,mul_pow,← Finset.mul_sum]
  rw [Real.sqrt_mul (sq_nonneg z),Real.sqrt_sq hz]

def ceiling := shapeBound E.limit E.symbolCap

theorem ceiling_nn : 0 ≤ E.ceiling := Real.sqrt_nonneg _

theorem deformation_bound (hq : q ∈ cone E.R) :
    observerDeformationNorm4 E.metric q ≤ E.ceiling * (E.A (-q 0)+1) := by
  have h := Fermi.deformation (E.window.toCone E.slice.marked) E.large_limit hq
    (mul_pos E.symbol_pos (E.expense hq)) (fun a i => E.time_bound hq a i.succ)
  rw [homogeneous _ _ (E.expense hq).le,mul_comm] at h
  exact h

theorem slice_bound {t : ℝ} (ht : t ∈ times E.R) :
    high E.metric t ≤ E.ceiling * (E.A (-t)+1) := by
  have h₀ : (0 : Space) ∈ ballAt t := Metric.mem_closedBall_self (neg_nonneg.mpr ht.2.le)
  apply csSup_le ((Set.nonempty_of_mem h₀).image _)
  rintro _ ⟨x,hx,rfl⟩
  exact E.deformation_bound (cone_pt ht hx)

end Edge

end Geometry

end TruthMines.Results.VacuumPastContinuation
