module

public import TruthMines.Results.VacuumCumulativeContinuation.Statement
public import TruthMines.Results.VacuumCumulativeContinuation.ClockTransfer

/-! # The atlas uses the same observer norm as the development energies -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
variable {X : Type*} [TopologicalSpace X] {P : Presentation X} {S₀ : Set X}
  {R Λ : ℝ} {Φ : V → X}

theorem peak_eq (hc : cauchy P S₀) (Φ : V → X) :
    peak (form P Φ) = windowDeformationMax4 (asDevelopment P hc) Φ := rfl

end TruthMines.Results.VacuumCumulativeContinuation
