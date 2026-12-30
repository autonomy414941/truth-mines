module

public import TruthMines.Results.UnitDistanceDensity12D.BesselSeriesSoundness
public import TruthMines.Results.UnitDistanceDensity14D.Spherical14DProfile
public import TruthMines.Results.UnitDistanceDensity14D.IntervalChecker
public import TruthMines.Core.Verification.BesselIntervalSoundness

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity14D

open TruthMines.Core.Verification.BesselIntervalSoundness (small_series_sound)

open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

theorem small_om14_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u := (B_SER * (n * n)) / (4 * (dy * dy))
    let w := (u * u) / B_SER
    |(evalSeriesUW 7 om14EvenDens om14OddDens u w).toReal - (B_LO : ℝ) * omega14 y| ≤ 2 := by
  exact small_series_sound 6 omega14 720
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega14_sub_series_le 30) rfl rfl (by decide +kernel) hdy hlt

end

end TruthMines.UnitDistanceDensity14D
