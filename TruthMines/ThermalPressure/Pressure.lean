module

public import TruthMines.ThermalPressure.Aggregate
public import TruthMines.ThermalPressure.Witness

/-!
# An extensive magnetic pressure estimate
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.ThermalPressure

open TruthMines.Core TruthMines.Core.MeasureTheory.GaugeTheory
open MeasureTheory WilsonTransfer SU2WilsonBessel WilsonWeakCoupling CompactHarmonic WilsonThermal
open scoped ENNReal InnerProductSpace ComplexConjugate

open TruthMines.Core.OperatorTheory.OsterwalderSchrader

/-- An extensive pressure bound, simultaneous in the lower ratio r,
the two cylinder periods and the spatial side. -/
theorem band_pressure {β q ε : ℝ} (hβ : 0 < β) (hq : 0 < q) (h : q < 1) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∃ p₀ : ℕ, ∀ (L : ℕ) [NeZero L] (t m : ℕ),
      0 < t → t < 2*m → p₀ ≤ 2*m → ∀ r : ℝ, 0 ≤ r →
        r^(2*m) * (magneticMass L hβ.le (2*m) r q - ε * L^3) ≤
          C * thermalCost (transfer 2 (cube L) hβ.le) t (2*m) := by
  obtain ⟨k,p₀,M,d,η,hm,hd,hη,hw⟩ := local_witness hβ hq h he
  let a := M⁻¹^2 * η * M⁻¹^2
  have ha : 0 < a := by unfold a; positivity
  have hk : 0 < neighbors k := by unfold neighbors; positivity
  refine ⟨d * (neighbors k : ℝ) * 2048 / a, by positivity, p₀, ?_⟩
  intro L inst t m ht hp hp₀ r hr
  choose W hS hM hB using hw L
  have hx := aggregate (L := L) _ _ (fun f => hB f (2*m) hp₀ r)
  have ht' := packed_cost hβ.le ht hp hr hη.le hm W hM hS
  exact combine_bounds (pow_nonneg hr (2*m)) hd ha hx ht'

end TruthMines.ThermalPressure
