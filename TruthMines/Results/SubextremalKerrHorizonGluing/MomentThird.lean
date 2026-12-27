module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MomentHessian

/-!
# The second transverse shift in the basis of covariant derivatives
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open Scalar

namespace Orientation
variable (s : Orientation)

def J3 := act s.j s.J2
def du := -2*s.twistN^2
def logRatio := -(s.twistP + s.twistN)

def principalShift :=
  let b := -4*(s.j-eulerDrift) + 6*s.u + 20*s.logRatio
  let c := 8*s.u*s.j - 11*s.u^2 - 16*s.logRatio*s.u + 4*s.u*eulerDrift +
    8*s.du + 8*s.curv - 16*s.oppositeCurv
  let d := -6*s.u^2*(s.j+s.logRatio) - 24*s.curv*(s.u+s.twistP)
  (2:Scalar)*s.J3 + b*s.J2 + c*s.J1 + d*s.a

def reflectedShift :=
  (-2:Scalar)*s.J3 - 2*s.u*s.J2 + (-s.u^2+8*s.du)*s.J1

def meridianShift := s.principalShift + s.reflectedShift
def azimuthalShift := s.principalShift - s.reflectedShift

end Orientation

namespace Kerr

def fourthRaw := background.stageFour third heavy invDet
def secondY := (-half*inv22^2) * (positive.meridianShift + negative.meridianShift)
def secondPhi := (-imaginary*width*half^3*inv22) *
  (positive.azimuthalShift - negative.azimuthalShift)

def fourth := fourthRaw.setSecond secondY secondPhi

lemma secondY_eq : Same (fourthRaw.b22.atOrder 0) secondY := by
  apply same_of_columns 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma secondPhi_eq : Same (fourthRaw.b23.atOrder 0) secondPhi := by
  apply same_of_columns 3
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
