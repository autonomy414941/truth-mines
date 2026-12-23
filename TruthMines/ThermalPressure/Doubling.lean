module

public import TruthMines.ThermalPressure.Pressure
public import TruthMines.ThermalPressure.PairTime

/-!
# Lower bounds for partition function ratios at fixed coupling
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

/-- The logarithm of the partition function doubling test. Its spatial
size is fixed during the doubling. Both factors have the original coupling. -/
def doublingLog (β : ℝ) (L t : ℕ) [NeZero L] [NeZero t] : ℝ :=
  Real.log (partitionFunction 2 (slabShape t L) β ^ 2 / partitionFunction 2 (slabShape (2*t) L) β)

theorem doublingLog_eq {β : ℝ} (hβ : 0 ≤ β) (L t : ℕ) [NeZero L] [NeZero t] :
    doublingLog β L t = thermalCost (transfer 2 (cube L) hβ) t (2*t) := by
  let T := transfer 2 (cube L) hβ
  have ht : 0 < t := NeZero.pos _
  have h1 := T.pos _ ht
  have h2 := T.pos (2*t) (by omega)
  unfold doublingLog slabShape
  rw [← Z_eq 2 (cube L) hβ t, ← Z_eq 2 (cube L) hβ (2*t),
    Real.log_div (pow_pos h1 _).ne' h2.ne', Real.log_pow, thermalCost]
  push_cast
  rw [show 2*(t:ℝ) - t = t by ring]
  field_simp
  ring

/-- An extensive lower bound at arbitrarily low temperatures. The
period and spatial threshold can depend on the coupling. -/
def Extensive (β E : ℝ) : Prop :=
  0 < E ∧ ∃ c : ℝ, 0 < c ∧ ∃ n : ℕ, ∀ (L t : ℕ) [NeZero L] [NeZero t], n ≤ L → n ≤ t →
    c * (L:ℝ)^3 * Real.exp (-(t : ℝ) * E) ≤ doublingLog β L t

end TruthMines.ThermalPressure
