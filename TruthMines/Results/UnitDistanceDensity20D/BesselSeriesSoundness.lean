module

public import TruthMines.Results.UnitDistanceDensity18D.BesselSeriesSoundness
public import TruthMines.Results.UnitDistanceDensity20D.Spherical20DProfile
public import TruthMines.Results.UnitDistanceDensity20D.IntervalChecker
public import TruthMines.Core.Verification.BesselIntervalSoundness

set_option autoImplicit false

@[expose] public section

namespace TruthMines.UnitDistanceDensity20D

open TruthMines.UnitDistanceDensity18D (small_series_sound)

open TruthMines.UnitDistanceDensity4D
open TruthMines.Core.Verification.KernelFixedPoint

noncomputable section

theorem small_om20_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u := (B_SER * (n * n)) / (4 * (dy * dy))
    let w := (u * u) / B_SER
    |(evalSeriesUW 10 om20EvenDens om20OddDens u w).toReal - (B_EVAL : ℝ) * omega20 y| ≤ 6 := by
  exact small_series_sound 9 omega20 362880
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega20_sub_series_le 30) rfl rfl (by decide +kernel) hdy hlt

end

end TruthMines.UnitDistanceDensity20D
