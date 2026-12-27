module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonMixedPlaneExit
public import TruthMines.Core.MeasureTheory.GaugeTheory.CyclicArcRank
public import TruthMines.Core.MeasureTheory.GaugeTheory.TwoCutResponse
import Mathlib.Tactic

/-!
# Joint four-layer estimates and two-cut thresholds

The net and vacuum comparisons are inputs for the 4³ spatial slice.
The budgets specialize MixedPlane.Input.test, .ratio and .gates.
The row at 1.11 is only a price for low degrees.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.CyclicArc

def low109 : MixedPlane.Prices :=
  ⟨23160.085, 5536.605, 12628.681, 23.528, 5.65, 258.51, 87.635,
    0.259939, 346, 8280, 0.018302, 0.039656⟩

def low110 : MixedPlane.Prices :=
  ⟨23669.311, 6048.367, 13284.064, 23.839, 5.676, 266.47, 88.991,
    0.262106, 353.9, 8592, 0.020702, 0.0445⟩

def low111 : MixedPlane.Prices :=
  ⟨24225.932, 6619, 14046.187, 24.179, 5.704, 275.24, 90.415,
    0.264268, 364, 8940, 0.023435, 0.05004⟩

theorem list109 : low109.Valid := by
  norm_num [MixedPlane.Prices.Valid, low109, MixedPlane.squarePrice, MixedPlane.mixedPrice]

theorem list110 : low110.Valid := by
  norm_num [MixedPlane.Prices.Valid, low110, MixedPlane.squarePrice, MixedPlane.mixedPrice]

theorem list111 : low111.Valid := by
  norm_num [MixedPlane.Prices.Valid, low111, MixedPlane.squarePrice, MixedPlane.mixedPrice]

theorem charged110 {a b : ℝ} (ha : a ≤ 57.312) (hb : b ≤ 31.509) :
    3 * (a + b) ≤ low110.a := by
  unfold low110
  dsimp
  linarith

theorem charged111 {a b : ℝ} (ha : a ≤ 59.724) (hb : b ≤ 32.022) :
    3 * (a + b) ≤ low111.a := by
  unfold low111
  dsimp
  linarith

def row109 : MixedPlane.Budget :=
  ⟨low109, 0.014762, 0.054249, 0.012733300, 0.000006455, 0.000659,
    0.110666, 0.129617, 0.163135, 0.002522, 0.00486⟩

def row110 : MixedPlane.Budget :=
  ⟨low110, 0.016148, 0.058033, 0.016073, 0.000008, 0.002031,
    0.124334, 0.144558, 0.183446, 0.003586, 0.00274⟩

theorem budget109 : row109.Valid := by
  refine ⟨list109, ?_⟩
  norm_num [row109, low109, SpectralMixture.price]

theorem budget110 : row110.Valid := by
  refine ⟨list110, ?_⟩
  norm_num [row110, low110, SpectralMixture.price]

def variation (a b c d w x y : ℝ) := 6*(a*w+b*x+c*y+d)

/-- A joint choice of four oscillations per start at the lower
spatial and temporal endpoint 1.04. -/
theorem simultaneous109 :
    TwoCut.Valid 0.002522 (variation 0.008 0.008 0.001 0.0002 0.002522 0.0114 0.2204)
      (0.008+0.008+0.001+0.0002) 0.0000024 0.00027 := by
  constructor <;> norm_num [variation]

/-- Subsequent matching only consumes the remaining log allowance. -/
theorem simultaneous110 :
    TwoCut.Valid 0.003586 (variation 0.004 0.004 0.0004 0.0001 0.003586 0.016 0.26)
      (0.004+0.004+0.0004+0.0001) 0.0000024 0.00027 := by
  constructor <;> norm_num [variation]

end TruthMines.Core.MeasureTheory.GaugeTheory.CyclicArc
