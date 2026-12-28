module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonPhysicalTransfer
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SpectralGapSpecification

/-!
# Statements for Wilson Weak Coupling Gap

Defines `TruthMines.WilsonWeakCoupling.cube` and the headline claim `Claim.weak_coupling_gap`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.WilsonWeakCoupling

/-- Periodic spatial cube, with the time slice convention used for
the original Wilson transfer. -/
abbrev cube (L : ℕ) : Fin 3 → ℕ := fun _ => L

end TruthMines.WilsonWeakCoupling

namespace TruthMines.Results.WilsonWeakCoupling

open TruthMines.Core.MeasureTheory.GaugeTheory
open WilsonTransfer
open TruthMines.Core.OperatorTheory.OsterwalderSchrader
open TruthMines.WilsonWeakCoupling

/-- The relative spectral gap of the isotropic Wilson transfer on the
full Gauss-fixed space of a periodic cubic SU(2) slice is at least
`exp (-10^37 L^3 √β)` for every `β ≥ 1`. The constant is universal.
The bound deteriorates with spatial volume. -/
def Claim.weak_coupling_gap : Prop :=
  ∀ (L : ℕ) [NeZero L] {β : ℝ}, 1 ≤ β →
    ∃ (Ω : gaugeFixed (S := cube L) (N := 2)) (v : ℝ), ‖Ω‖ = 1 ∧ 0 < v ∧
      spatialPhysicalWilsonTransfer β Ω = (v : ℂ) • Ω ∧
      spectrum ℝ (vacuumRestriction (spatialPhysicalWilsonTransfer β) Ω) ⊆
        Set.Icc 0 ((1 - Real.exp (-(10^37 * L^3 * Real.sqrt β))) * v)

end TruthMines.Results.WilsonWeakCoupling
