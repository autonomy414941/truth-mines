module

public import TruthMines.Results.VacuumPastContinuation.Edge
public import TruthMines.Results.VacuumPastContinuation.GlobalTime
public import TruthMines.Results.VacuumCurvatureContinuation.Regularity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The marked chart and the pullback of the metric and time pairing -/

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

namespace Edge

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  (E : Edge P S₀ c) {q : V}

def chart := E.change.chart c

def lift := c.symm ∘ E.F

def metric := form P E.lift

theorem target : E.chart.target = E.U := E.change.chart_target E.maps

theorem ok : compatible P E.chart := (compatible_iff P).mpr
  (E.change.compatible ((compatible_iff P).mp E.slice.ok) E.oriented)

theorem agreement (q : V) (_ : q ∈ E.chart.target) : E.lift q = E.chart.symm q := rfl

theorem outer {q : V} (hq : q ∈ E.U) : c (E.lift q) = E.F q :=
  c.right_inv (E.maps hq)

theorem temporal (hq : q ∈ E.U) : c (E.lift q) 0 = q 0 := by
  rw [E.outer hq,E.preserve q hq]

theorem smooth (hq : q ∈ E.U) : DifferentiableAt ℝ E.F q :=
  (E.change.smooth q hq).differentiableAt (by simp)

theorem agree (hq : q ∈ E.U) :
    E.metric q = pullbackSym2Field4 (form P c.symm) E.F q :=
  pullbackMetric_comp_of_compatible (asDevelopment P E.slice.marked)
    ((compatible_iff P).mp E.slice.ok) c.open_target Subset.rfl
    (Φ := c.symm) (fun _ _ => rfl) (E.maps hq) (E.smooth hq)

theorem local_metric (hq : q ∈ E.U) :
    E.metric =ᶠ[𝓝 q] pullbackSym2Field4 (form P c.symm) E.F := by
  filter_upwards [E.change.opens.mem_nhds hq] with y hy using E.agree hy

theorem pair (hq : q ∈ E.U) (v w : V) :
    formAt (E.metric q) v w = formAt (form P c.symm (E.F q))
      (fderiv ℝ E.F q v) (fderiv ℝ E.F q w) := by
  rw [E.agree hq,pulled _ (E.smooth hq)]

theorem future (hq : q ∈ E.U) (v : V) (hv : quad (E.metric q) v ≤ 0) :
    pairing P E.lift q (flat v) < 0 ↔ 0 < v 0 := by
  have hp : pairing P E.lift q (flat v) =
      pairing P c.symm (E.F q) (flat (fderiv ℝ E.F q v)) := by
    rw [← derivative_column (E.smooth hq)]
    exact pullbackTimePairing_comp_of_compatible (asDevelopment P E.slice.marked)
      ((compatible_iff P).mp E.slice.ok) c.open_target Subset.rfl
      (Φ := c.symm) (fun _ _ => rfl) (E.maps hq) (E.smooth hq) _
  have he : formAt (form P c.symm (E.F q)) (fderiv ℝ E.F q v) (fderiv ℝ E.F q v) ≤ 0 :=
    (E.pair hq v v).symm.trans_le hv
  rw [hp,E.slice.oriented (E.maps hq) he]
  exact iff_of_eq (congrArg (0 < ·) (E.dt q hq v))

theorem block (hq : q ∈ E.U) : Block (form P c.symm (E.F q)) :=
  E.slice.block (E.slice.target.mp (E.maps hq))

theorem symm (hq : q ∈ E.U) : (E.metric q).IsSymm :=
  (satisfiesEinsteinVacuum4_pullbackMetric_of_compatible (asDevelopment P E.slice.marked)
    ((compatible_iff P).mp E.ok) E.chart.open_target Subset.rfl E.agreement).lorentzian.symm
      q (by rwa [E.target])

end Edge

end Geometry

end TruthMines.Results.VacuumPastContinuation
