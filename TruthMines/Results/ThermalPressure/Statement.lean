module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonThermal.FixedBox
public import TruthMines.Results.WilsonWeakCoupling.Statement
public import TruthMines.Results.YangMills4DPlaquetteCorrelationLength.Statement.Periodic

/-!
# Statements for Thermal Pressure Lower Bound with Vanishing Weak-Coupling Rate

Defines `TruthMines.ThermalPressure.doublingLog` and `TruthMines.ThermalPressure.Extensive`,
together with the headline claim `Claim.thermal_pressure`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.ThermalPressure

open TruthMines.Core.MeasureTheory.GaugeTheory
open WilsonTransfer WilsonThermal TruthMines.WilsonWeakCoupling

abbrev slabShape (p L : ℕ) : Fin 4 → ℕ := Fin.cons p (cube L)

/-- The logarithm of the partition function doubling test. Its spatial
size is fixed during the doubling. Both factors have the original coupling. -/
noncomputable def doublingLog (β : ℝ) (L t : ℕ) [NeZero L] [NeZero t] : ℝ :=
  Real.log (partitionFunction 2 (slabShape t L) β ^ 2 / partitionFunction 2 (slabShape (2*t) L) β)

/-- An extensive lower bound at arbitrarily low temperatures. The
period and spatial threshold can depend on the coupling. -/
def Extensive (β E : ℝ) : Prop :=
  0 < E ∧ ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∀ (L t : ℕ) [NeZero L] [NeZero t], n ≤ L → n ≤ t →
    c * (L:ℝ)^3 * Real.exp (-(t : ℝ) * E) ≤ doublingLog β L t

end TruthMines.ThermalPressure

namespace TruthMines.Results.ThermalPressure

open Filter Topology
open TruthMines.ThermalPressure
open TruthMines.YangMills4DPlaquetteCorrelationLength

/-- On all sufficiently large spatial cubes and at all sufficiently long
periods, independently, the logarithm of the Wilson partition function
ratio Z(t)²/Z(2t) is at least c L³ exp(-t E(β)). The exponent can be taken
to vanish at weak coupling. The prefactor and the two size thresholds
can depend on β. This bounds the bulk activation energy from above. -/
def Claim.thermal_pressure : Prop :=
  ∃ E : ℝ → ℝ, Tendsto E atTop (𝓝 0) ∧
    (∃ K : ℝ, 0 < K ∧ ∀ᶠ β : ℝ in atTop, E β = K * Mesoscopic.inverseScale β) ∧
    ∀ β : ℝ, 0 < β → Extensive β (E β)

end TruthMines.Results.ThermalPressure
