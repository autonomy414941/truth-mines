module

public import TruthMines.Results.UnitDistanceDensity2D.IndepZetaSoundness

/-!
# Planar Unit-Distance Density Bound `m₁(ℝ²) ≤ 3044 / 12500 = 0.24352`

Combines the certified 31-point `(1/12) ℤ[√3, √11]²` Ambrus–congruence Boolean certificate
`x31Cert` (`IndepZetaSoundness.lean`) with the 4-band pure-kernel radial Bessel `J₀` spectral
positivity proof `one_le_x31Cert_profile` (`ProfileSoundness.lean`) and the planar periodization
and Bessel–Fourier duality theorem (`SpectralDual.lean`) to prove:

1. `upperSquareDensity A ≤ 3044 / 12500` (`= 761 / 3125 = 0.24352`) for every Lebesgue
   null-measurable unit-distance-avoiding planar set `A ⊆ ℝ²`.
2. `unitDistanceSupremeDensity ≤ 3044 / 12500`, strictly improving Sergi Galán's October 11,
   2026 published certificate `267758145789 / 1099511627776 ≈ 0.2435246150`.
3. `5 ≤ k` for every finite cover of `ℝ²` by `k` Lebesgue null-measurable unit-distance-avoiding
   sets (`χ_m(ℝ²) ≥ 5`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity2D

/-- Every Lebesgue null-measurable unit-distance-avoiding planar set `A ⊆ ℝ²` has upper square
density at most `3044 / 12500 = 761 / 3125 = 0.24352`. -/
theorem upperSquareDensity_le_3044_div_12500 {A : Set Space2}
    (hA_meas : MeasureTheory.NullMeasurableSet A MeasureTheory.volume)
    (hA_avoid : IsUnitDistanceAvoiding A) :
    upperSquareDensity A ≤ 3044 / 12500 :=
  upperSquareDensity_le_of_ambrusBooleanCert x31Cert one_le_x31Cert_profile hA_meas hA_avoid

/-- The supreme planar unit-distance-avoiding density `m₁(ℝ²)` is at most
`3044 / 12500 = 761 / 3125 = 0.24352`. -/
theorem unitDistanceSupremeDensity_le_3044_div_12500 :
    unitDistanceSupremeDensity ≤ 3044 / 12500 :=
  unitDistanceSupremeDensity_le_of_ambrusBooleanCert x31Cert one_le_x31Cert_profile

/-- `m₁(ℝ²) ≤ 3044 / 12500` strictly improves Sergi Galán's October 11, 2026 certificate
`267758145789 / 1099511627776 ≈ 0.2435246150`. -/
theorem unitDistanceSupremeDensity_lt_galan_bound :
    unitDistanceSupremeDensity < 267758145789 / 1099511627776 :=
  lt_of_le_of_lt unitDistanceSupremeDensity_le_3044_div_12500 (by norm_num)

/-- Consequence for the measurable chromatic number of the plane: any finite cover of `ℝ²`
by `k` Lebesgue null-measurable unit-distance-avoiding sets requires `5 ≤ k` (`χ_m(ℝ²) ≥ 5`). -/
theorem measurable_unitDistanceAvoiding_cover_five_le {k : ℕ} (C : Fin k → Set Space2)
    (hC_meas : ∀ c : Fin k, MeasureTheory.NullMeasurableSet (C c) MeasureTheory.volume)
    (hC_avoid : ∀ c : Fin k, IsUnitDistanceAvoiding (C c))
    (hC_cover : (⋃ c : Fin k, C c) = Set.univ) :
    5 ≤ k :=
  TruthMines.Core.Geometry.EuclideanPeriodization.measurable_unitDistanceAvoiding_cover_succ_le_of_lt_inv
    (by decide : 0 < 4)
    (lt_of_le_of_lt unitDistanceSupremeDensity_le_3044_div_12500 (by norm_num))
    C hC_meas hC_avoid hC_cover

end TruthMines.UnitDistanceDensity2D
