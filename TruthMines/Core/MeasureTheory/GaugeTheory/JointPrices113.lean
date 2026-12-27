module

public import TruthMines.Core.MeasureTheory.GaugeTheory.JointPrices112
public import TruthMines.Core.MeasureTheory.GaugeTheory.ObservedOneSided
import Mathlib.Tactic

/-!
# Budgets for paired spectator defects

Ten sets of exponents and trial prices pass the tests of JointSector.
As for the preceding budgets, the actual sector bounds are inputs.
The first three rows use the new band prices. The last seven retain
the prices at 1.12 and only replace the prism and trial bounds.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.JointSector

def costs113 : Costs :=
  ⟨⟨0.020774259, 0.007849545, 0.00282764, 0.067780694, 0.011546072, 0.005218262⟩,
   ⟨0.012646119, 0.002844938, 0.001830967, 0.025826389, 0.005669067, 0.00356256⟩,
   ⟨0, 0.00023805, 0.001251419, 0, 0.000604901, 0.002489273⟩,
   0.0314515, 0.0901919, 0.0349606, 0.00001452, 0.001892⟩

theorem costs113_valid : costs113.Valid := by
  norm_num [costs113, Costs.Valid, Band.op, Band.third]

def mp112e1000 : Budget :=
  ⟨costs113, ⟨0.2664242, 733529000, 55.41135, 184.1523, 151.6719, 5123.871, 1.3221187⟩,
    1, 1.0965061, 0.0267, 0.15528, 0.1961601, 0.2236922, 0.004844, 0.0002⟩

theorem mp112e1000_valid : mp112e1000.Valid := by
  refine ⟨costs113_valid, ?_⟩
  norm_num [mp112e1000, costs113, HexagonTrial.Price.Valid, SpectralMixture.price]

def mp112e999 : Budget :=
  ⟨costs113, ⟨0.2664242, 733529000, 54.88663, 184.3367, 146.3499, 5076.329, 1.3183214⟩,
    0.999, 1.0965061, 0.0267, 0.15528, 0.1961601, 0.2239162, 0.0049, 0.00009⟩

theorem mp112e999_valid : mp112e999.Valid := by
  refine ⟨costs113_valid, ?_⟩
  norm_num [mp112e999, costs113, HexagonTrial.Price.Valid, SpectralMixture.price]

def mp112e998 : Budget :=
  ⟨costs113, ⟨0.2664242, 733529000, 54.66965, 184.5214, 144.1417, 5056.62, 1.3167568⟩,
    0.998, 1.0965061, 0.0267, 0.15528, 0.1961601, 0.2241405, 0.004933, 0.00003⟩

theorem mp112e998_valid : mp112e998.Valid := by
  refine ⟨costs113_valid, ?_⟩
  norm_num [mp112e998, costs113, HexagonTrial.Price.Valid, SpectralMixture.price]
def bu104e1000 : Budget :=
  ⟨costs112, ⟨0.2490215, 1261566000, 48.21384, 183.1318, 130.4583, 4447.626, 1.2046067⟩,
    1, 1.063285, 0.018559, 0.13351, 0.1715428, 0.1959641, 0.004306, 0.00128⟩

theorem bu104e1000_valid : bu104e1000.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [bu104e1000, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def bu104e990 : Budget :=
  ⟨costs112, ⟨0.2490215, 1261566000, 46.68352, 184.9816, 114.0013, 4308.784, 1.1969255⟩,
    0.99, 1.063285, 0.018559, 0.13351, 0.1715428, 0.1979435, 0.004523, 0.00085⟩

theorem bu104e990_valid : bu104e990.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [bu104e990, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def bu104e980 : Budget :=
  ⟨costs112, ⟨0.2490215, 1261566000, 46.04601, 186.8691, 107.0661, 4250.426, 1.1937607⟩,
    0.98, 1.063285, 0.018559, 0.13351, 0.1715428, 0.1999633, 0.004701, 0.00049⟩

theorem bu104e980_valid : bu104e980.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [bu104e980, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def bu104e970 : Budget :=
  ⟨costs112, ⟨0.2490215, 1261566000, 45.55225, 188.7956, 101.6615, 4205.011, 1.1913241⟩,
    0.97, 1.063285, 0.018559, 0.13351, 0.1715428, 0.2020248, 0.004877, 0.00014⟩

theorem bu104e970_valid : bu104e970.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [bu104e970, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def bu111e1000 : Budget :=
  ⟨costs112, ⟨0.2642677, 782970000, 54.49413, 183.1318, 149.8563, 5037.695, 1.3048349⟩,
    1, 1.0916959, 0.018559, 0.130038, 0.1685543, 0.1930951, 0.003241, 0.00341⟩

theorem bu111e1000_valid : bu111e1000.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [bu111e1000, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def bu111e920 : Budget :=
  ⟨costs112, ⟨0.2642677, 782970000, 49.78832, 199.0563, 101.5704, 4604.471, 1.2729587⟩,
    0.92, 1.0916959, 0.018559, 0.130038, 0.1685543, 0.209886, 0.004483, 0.00093⟩

theorem bu111e920_valid : bu111e920.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [bu111e920, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

def bu111e900 : Budget :=
  ⟨costs112, ⟨0.2642677, 782970000, 49.1904, 203.4797, 95.2745, 4548.306, 1.2690195⟩,
    0.9, 1.0916959, 0.018559, 0.130038, 0.1685543, 0.2145501, 0.004833, 0.00023⟩

theorem bu111e900_valid : bu111e900.Valid := by
  refine ⟨costs112_valid, ?_⟩
  norm_num [bu111e900, costs112, HexagonTrial.Price.Valid, SpectralMixture.price]

end TruthMines.Core.MeasureTheory.GaugeTheory.JointSector
