module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonJointBudget
import Mathlib.Tactic

/-!
# Rational thresholds on the upper endpoint 1.11

The first two rows use the direct high-sector estimate. Six
additional rows use the smaller fourth-moment estimate. The tests
below verify the arithmetic implications of the supplied thresholds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.JointSector

def costs111 : Costs :=
  ⟨⟨0.017142986, 0.005926878, 0.002244472, 0.058524559, 0.008877853, 0.004193991⟩,
   ⟨0.011102185, 0.002159953, 0.001452159, 0.022780007, 0.004426883, 0.002866863⟩,
   ⟨0, 0.000175601, 0.000990458, 0, 0.000464204, 0.002000610⟩,
   0.025315, 0.076555, 0.027859, 0.000009718, 0.002213⟩

theorem costs111_valid : costs111.Valid := by
  norm_num [costs111, Costs.Valid, Band.op, Band.third]

def direct111 : Budget :=
  ⟨costs111, ⟨0.2621057, 836333000, 53.5829, 182.193, 147.999, 4952.07, 1.288375⟩,
    1, 1.087087, 0.030040788, 0.166113, 0.19662, 0.217625, 0.004821, 0.00024⟩

theorem direct111_valid : direct111.Valid := by
  refine ⟨costs111_valid, ?_⟩
  norm_num [direct111, costs111, HexagonTrial.Price.Valid, SpectralMixture.price]

def direct999 : Budget :=
  ⟨costs111, ⟨0.2621057, 836333000, 53.077, 182.375, 142.949, 4906.19, 1.285033⟩,
    0.999, 1.087087, 0.030040788, 0.166113, 0.19662, 0.217843, 0.004873, 0.00014⟩

theorem direct999_valid : direct999.Valid := by
  refine ⟨costs111_valid, ?_⟩
  norm_num [direct999, costs111, HexagonTrial.Price.Valid, SpectralMixture.price]

def fourth111 : Budget :=
  ⟨costs111, ⟨0.2621057, 836333000, 53.5829, 182.193, 147.999, 4952.07, 1.288375⟩,
    1, 1.087087, 0.027929319, 0.160172, 0.191054, 0.212281, 0.004475, 0.0009⟩

theorem fourth111_valid : fourth111.Valid := by
  refine ⟨costs111_valid, ?_⟩
  norm_num [fourth111, costs111, HexagonTrial.Price.Valid, SpectralMixture.price]

def fourth990 : Budget :=
  ⟨costs111, ⟨0.2621057, 836333000, 51.9841, 184.033, 131.956, 4806.48, 1.277867⟩,
    0.99, 1.087087, 0.027929319, 0.160172, 0.191054, 0.214426, 0.004726, 0.00044⟩

theorem fourth990_valid : fourth990.Valid := by
  refine ⟨costs111_valid, ?_⟩
  norm_num [fourth990, costs111, HexagonTrial.Price.Valid, SpectralMixture.price]

def fourth985 : Budget :=
  ⟨costs111, ⟨0.2621057, 836333000, 51.6233, 184.967, 128.301, 4773.39, 1.275517⟩,
    0.985, 1.087087, 0.027929319, 0.160172, 0.191054, 0.215514, 0.004825, 0.00024⟩

theorem fourth985_valid : fourth985.Valid := by
  refine ⟨costs111_valid, ?_⟩
  norm_num [fourth985, costs111, HexagonTrial.Price.Valid, SpectralMixture.price]

def fourth980 : Budget :=
  ⟨costs111, ⟨0.2621057, 836333000, 51.3177, 185.911, 125.195, 4745.28, 1.273533⟩,
    0.98, 1.087087, 0.027929319, 0.160172, 0.191054, 0.216614, 0.004922, 0.00005⟩

theorem fourth980_valid : fourth980.Valid := by
  refine ⟨costs111_valid, ?_⟩
  norm_num [fourth980, costs111, HexagonTrial.Price.Valid, SpectralMixture.price]

def wide109 : Budget :=
  ⟨costs111, ⟨0.2599383, 893971000, 52.6716, 182.193, 145.118, 4866.48, 1.272597⟩,
    1, 1.082673, 0.027929319, 0.160824, 0.191663, 0.212866, 0.004681, 0.00053⟩

theorem wide109_valid : wide109.Valid := by
  refine ⟨costs111_valid, ?_⟩
  norm_num [wide109, costs111, HexagonTrial.Price.Valid, SpectralMixture.price]

def wide108 : Budget :=
  ⟨costs111, ⟨0.2577656, 956279000, 51.7673, 182.193, 142.284, 4781.53, 1.257598⟩,
    1, 1.078446, 0.027929319, 0.161454, 0.192252, 0.213432, 0.004890, 0.00011⟩

theorem wide108_valid : wide108.Valid := by
  refine ⟨costs111_valid, ?_⟩
  norm_num [wide108, costs111, HexagonTrial.Price.Valid, SpectralMixture.price]

end TruthMines.Core.MeasureTheory.GaugeTheory.JointSector
