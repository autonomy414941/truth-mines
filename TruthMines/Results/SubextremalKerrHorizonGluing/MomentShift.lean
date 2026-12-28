module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionRecenter

/-!
# The first transverse shift is one covariant derivative
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


namespace Orientation
variable (s : Orientation)

def J1 := act s.j s.a
def J2 := act s.j s.J1

end Orientation

namespace Kerr
open Scalar

def shiftY := (2*gravity*inv22) * (positive.J1 + negative.J1)
def shiftPhi := (imaginary*width*half*gravity) * (positive.J1 - negative.J1)
def firstRaw := background.stageOne pInput heavy invDet longStep
def first := firstRaw.setFirst shiftY shiftPhi

lemma shiftY_eq : Same (firstRaw.b12.atOrder 0) shiftY := by
  apply same_of_columns 1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma shiftPhi_eq : Same (firstRaw.b13.atOrder 0) shiftPhi := by
  apply same_of_columns 1
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
