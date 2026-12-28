module

public import TruthMines.Results.VacuumPastContinuation.FlightStage
public import TruthMines.Results.VacuumPastContinuation.ConeVelocity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The time-preserving change of chart supplied by optical travel -/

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

structure Edge {X : Type*} [TopologicalSpace X] (P : Presentation X) (S₀ : Set X)
    (c : Chart X) where
  slice : Slice P S₀ c
  R : ℝ
  pos : 0 < R
  short : R < 1
  U : Set V
  F : V → V
  change : Change U F
  oriented : direct U F
  domain : cone R ⊆ U
  margin : foot R R ⊆ U
  maps : MapsTo F U c.target
  preserve : ∀ q ∈ U, F q 0 = q 0
  dt : ∀ q ∈ U, ∀ v : V, fderiv ℝ F q v 0 = v 0
  M : ℝ
  large : 1 ≤ M
  length : ∀ q ∈ cone R, ∀ v : V, v 0 = 0 →
    ‖space v‖ ≤ M * ‖space (fderiv ℝ F q v)‖ ∧ ‖space (fderiv ℝ F q v)‖ ≤ M * ‖space v‖
  axial : ∀ q ∈ cone R, ∃ u : V, fderiv ℝ F q u = event 1 0 ∧ ‖space u‖ ≤ M
  wall : ∀ q ∈ cone R, ‖space q‖ = -q 0 → ∀ v : V, 0 < v 0 →
    optical (form P c.symm (F q)) ((-v 0)⁻¹ • space (fderiv ℝ F q v)) ≤ 1 →
    0 < v 0 + ∑ i : Fin 3, (space q i / ‖space q‖)*v i.succ
  K : ℝ
  one : 1 ≤ K
  A : ℝ → ℝ
  cont : ContinuousOn A (Ioc 0 1)
  int : IntervalIntegrable A volume 0 1
  nn : ∀ t ∈ Ioc (0 : ℝ) 1, 0 ≤ A t
  pinch : ∀ q ∈ cone R, Pinch (form P c.symm (F q)) K
  control : ∀ q ∈ cone R, variationLe (form P c.symm) (F q) (A (-q 0)+1)

variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X} {c : Chart X}
  {D : Set X} {A : ℝ → ℝ} {K : ℝ} (B : Buffer P S₀ c D A K)

theorem center_at {O : Optics} {S : Stage O} {G : Guard S} (W : Margin G)
    (z : Space) {q : V} (hq : q ∈ Tube.image W z) :
    atLabel z (-q 0) (space (Tube.back W z q) - z) = Tube.back W z q := by
  rw [atLabel,neg_neg,sub_add_cancel,← Tube.back_time W hq,reassemble]

include B

theorem Buffer.safe_at {z : Space} {T : ℝ} {hz : anchored c D z} {ht : Short K A T}
    (W : Margin (B.guard hz ht)) {q : V} (hq : q ∈ cone (Tube.reach (B.stage hz ht))) :
    Pinch (form P c.symm (Tube.back W z q)) K ∧
    variationLe (form P c.symm) (Tube.back W z q) (A (-q 0)+1) := by
  have h := Tube.placed W z hq
  have hh := center_at W z (Tube.cover W z hq)
  rw [← hh]
  exact ⟨h.metric,h.variation⟩

end Geometry

end TruthMines.Results.VacuumPastContinuation
