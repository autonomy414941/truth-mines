module

public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismTiltPayment
public import TruthMines.Core.MeasureTheory.GaugeTheory.PrismCyclePrice
public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonJointExit
import Mathlib.Tactic

/-!
# Joint prices through 1.12

The first six rows allow four missing-vertex moments, the last
three only two. The high and low inputs are analytic hypotheses
of JointSector.Input. These checks verify all budget arithmetic
for the resulting seam, matching and drift implications.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.JointSector

def costs112 : Costs :=
  ⟨⟨0.018844183, 0.006817167, 0.00251863, 0.062910707, 0.010117819, 0.004676531⟩,
   ⟨0.01184241, 0.002477329, 0.001630178, 0.024241273, 0.005006156, 0.003194699⟩,
   ⟨0, 0.000204343, 0.001113022, 0, 0.000529587, 0.002230829⟩,
   0.02818, 0.0829952, 0.0311994, 0.000011889, 0.001387⟩

theorem costs112_valid : costs112.Valid := by
  norm_num [costs112, Costs.Valid, Band.op, Band.third]

def pr111e1000 : Budget :=
  ⟨costs112, ⟨0.2642677, 782970000, 54.49413, 183.1318, 149.8563, 5037.695, 1.3048349⟩,
    1, 1.0916959, 0.022516, 0.1432219, 0.1800612, 0.2041417, 0.00383, 0.00223⟩

theorem pr111e1000_valid : pr111e1000.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [pr111e1000, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def pr111e980 : Budget :=
  ⟨costs112, ⟨0.2642677, 782970000, 52.18786, 186.8691, 126.4641, 4827.274, 1.2890242⟩,
    0.98, 1.0916959, 0.022516, 0.1432219, 0.1800612, 0.2083079, 0.004221, 0.00145⟩

theorem pr111e980_valid : pr111e980.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [pr111e980, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def pr111e950 : Budget :=
  ⟨costs112, ⟨0.2642677, 782970000, 50.81473, 192.7703, 112.2906, 4700.276, 1.2797812⟩,
    0.95, 1.0916959, 0.022516, 0.1432219, 0.1800612, 0.214886, 0.004734, 0.00042⟩

theorem pr111e950_valid : pr111e950.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [pr111e950, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def pr111e940 : Budget :=
  ⟨costs112, ⟨0.2642677, 782970000, 50.44933, 194.821, 108.4868, 4666.257, 1.2773438⟩,
    0.94, 1.0916959, 0.022516, 0.1432219, 0.1800612, 0.2171721, 0.004915, 0.00006⟩

theorem pr111e940_valid : pr111e940.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [pr111e940, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def pr106e1000 : Budget :=
  ⟨costs112, ⟨0.2534041, 1096676000, 49.97383, 183.1318, 135.7804, 4613.044, 1.2297031⟩,
    1, 1.0705292, 0.022516, 0.146052, 0.1825824, 0.2065621, 0.00474, 0.00041⟩

theorem pr106e1000_valid : pr106e1000.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [pr106e1000, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def pr105e1000 : Budget :=
  ⟨costs112, ⟨0.2512154, 1175774000, 49.09038, 183.1318, 133.0987, 4530.016, 1.2168338⟩,
    1, 1.0668261, 0.022516, 0.1465586, 0.1830353, 0.2069969, 0.004923, 0.00005⟩

theorem pr105e1000_valid : pr105e1000.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [pr105e1000, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def sx111e1000 : Budget :=
  ⟨costs112, ⟨0.2642677, 782970000, 54.49413, 183.1318, 149.8563, 5037.695, 1.3048349⟩,
    1, 1.0916959, 0.02374, 0.1470609, 0.1834849, 0.2074285, 0.004018, 0.00186⟩

theorem sx111e1000_valid : sx111e1000.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [sx111e1000, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def sx111e980 : Budget :=
  ⟨costs112, ⟨0.2642677, 782970000, 52.18786, 186.8691, 126.4641, 4827.274, 1.2890242⟩,
    0.98, 1.0916959, 0.02374, 0.1470609, 0.1834849, 0.2116617, 0.004428, 0.00104⟩

theorem sx111e980_valid : sx111e980.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [sx111e980, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def sx111e965 : Budget :=
  ⟨costs112, ⟨0.2642677, 782970000, 51.43067, 189.7738, 118.6718, 4757.406, 1.2839112⟩,
    0.965, 1.0916959, 0.02374, 0.1470609, 0.1834849, 0.2149518, 0.004693, 0.00051⟩

theorem sx111e965_valid : sx111e965.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [sx111e965, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

end TruthMines.Core.MeasureTheory.GaugeTheory.JointSector
