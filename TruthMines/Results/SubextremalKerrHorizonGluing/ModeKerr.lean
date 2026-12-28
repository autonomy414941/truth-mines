module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ModeStages
public import TruthMines.Results.SubextremalKerrHorizonGluing.AzimuthalStages

/-!
# Stationary coefficients in the cylindrical Kerr chart

The regularity argument only uses the open band. Behaviour at the poles
enters separately through the boundary conditions on the incident wave.
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness Filter Set Topology

lemma memCyl {x : Vec4} (hx : band x) : x ∈ cylBand4 := abs_lt.mpr hx.2

lemma kerrRegular (b : ℝ) : Regular (cylUnitKerrVacJet b) := by
  obtain ⟨h, _, d⟩ := cylUnitKerrVacJet_pos_on_band b
  exact ⟨fun x hx => (h x (memCyl hx)).ne', fun x hx => (d x (memCyl hx)).ne'⟩

def backgroundCoeff {κ α : ℝ} {r : Scalar} {a : ℝ → ℝ}
    (hs : ContDiffOn ℝ smoothOrder r cylBand4)
    (he : ∀ x, r x = Real.exp (α * (x 1 - 1)) * a (x 2)) : Background κ α r := by
  refine ⟨base (fun z => a z), ?_⟩
  apply Represents.independent
  · intro x hx
    filter_upwards [isOpen_cylBand4.mem_nhds (memCyl hx)] with y hy
    exact Complex.ofRealCLM.contDiff.contDiffAt.comp y
      (hs.contDiffAt (isOpen_cylBand4.mem_nhds hy))
  · intro x _
    change (r x : ℂ) = _
    simp [he, phase, Complex.ofReal_exp]
  · intro x _ t
    simp [join, he, line, basisVec4_apply]

def kerr (b : ℝ) (hb : |b| < 1) : Stationary (unitKerrKappa b) (cylUnitKerrVacJet b) := by
  have hs := jetSmoothOnCyl_cylUnitKerrVacJet b hb
  exact ⟨backgroundCoeff (a := fun _ => 1) (hs 0) (fun x => by
      simp [cylUnitKerrVacJet, kerrExpWeight, div_eq_mul_inv, mul_comm]),
    backgroundCoeff (a := cylKerrG22_1D b) (hs 1) (fun x => by simp [cylUnitKerrVacJet]),
    Symbol.zero _ _ _,
    backgroundCoeff (a := cylKerrG33_1D b) (hs 3) (fun x => by simp [cylUnitKerrVacJet]),
    backgroundCoeff (a := cylKerrB12_1D b) (hs 4) (fun x => by simp [cylUnitKerrVacJet, kerrExpWeight]),
    backgroundCoeff (a := cylKerrB13_1D b) (hs 5) (fun x => by simp [cylUnitKerrVacJet, kerrExpWeight]),
    backgroundCoeff (a := cylKerrK22_1D b) (hs 6) (fun x => by simp [cylUnitKerrVacJet, kerrExpWeight]),
    backgroundCoeff (a := cylKerrK23_1D b) (hs 7) (fun x => by simp [cylUnitKerrVacJet, kerrExpWeight]),
    backgroundCoeff (a := cylKerrK33_1D b) (hs 8) (fun x => by simp [cylUnitKerrVacJet, kerrExpWeight]),
    backgroundCoeff (a := cylKerrW1_1D b) (hs 9) (fun x => by simp [cylUnitKerrVacJet, kerrExpWeight]),
    backgroundCoeff (a := cylKerrB22_1D b) (hs 10) (fun x => by rfl),
    backgroundCoeff (a := cylKerrB23_1D b) (hs 11) (fun x => by rfl),
    backgroundCoeff (a := cylKerrH22_1D b) (hs 12) (fun x => by rfl),
    backgroundCoeff (a := cylKerrH23_1D b) (hs 13) (fun x => by rfl),
    backgroundCoeff (a := cylKerrH33_1D b) (hs 14) (fun x => by rfl),
    Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _, Symbol.zero _ _ _⟩

end TruthMines.SubextremalKerrHorizonGluing.ModeJet
