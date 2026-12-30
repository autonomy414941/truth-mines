module

public import TruthMines.Core.Verification.BesselIntervalSoundness
public import TruthMines.Results.UnitDistanceDensity8D.SphericalProfiles
public import TruthMines.Results.UnitDistanceDensity8D.IntervalChecker
public import TruthMines.Core.Verification.TrigHornerSoundness

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.UnitDistanceDensity8D

open TruthMines.Core.Analysis.BesselKernels
open TruthMines.Core.Analysis.BesselEnvelopes
open TruthMines.Core.Verification.KernelFixedPoint

open TruthMines.Core.Verification.BesselIntervalSoundness

noncomputable section

theorem small_om6_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 3 om6EvenDens om6OddDens u w).toReal - (B_LO : ℝ) * omega6 y| ≤ 2 := by
  exact small_series_sound 2 omega6 2
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega6_sub_series_le 30) rfl rfl (by decide +kernel) hdy hlt

theorem small_om8_sound {n dy : Nat} (hdy : 1 ≤ dy) (hlt : n < 16 * dy) :
    let y : ℝ := (n : ℝ) / (dy : ℝ)
    let u : Nat := (B_SER * (n * n)) / (4 * (dy * dy))
    let w : Nat := (u * u) / B_SER
    |(evalSeriesUW 4 om8EvenDens om8OddDens u w).toReal - (B_LO : ℝ) * omega8 y| ≤ 2 := by
  exact small_series_sound 3 omega8 6
    (by norm_num [Nat.factorial]) (by decide +kernel)
    (abs_omega8_sub_series_le 30) rfl rfl (by decide +kernel) hdy hlt

end

end TruthMines.Results.UnitDistanceDensity8D
