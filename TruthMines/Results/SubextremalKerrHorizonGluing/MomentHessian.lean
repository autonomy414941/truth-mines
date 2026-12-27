module

public import TruthMines.Results.SubextremalKerrHorizonGluing.MomentShift

/-!
# Trace, shear and redshift after two angular differentiations
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


open Scalar

namespace Orientation
variable (s : Orientation)

/-- The correction to the angular connection supplied by the background shift. -/
def u := 2*s.twistN - s.spinI*s.gap*invH
def oppositeCurv := (1 + s.b^2) * s.Tpos * radialInv * (s.σ*s.σ)

def traceK := -s.J2 + s.u*s.J1 - (s.u^2*half)*s.a
def shearK := -s.J2 + (2*s.j-eulerDrift)*s.J1 +
  (s.u^2*half - s.u*s.j - s.curv + s.oppositeCurv)*s.a
def redshift := s.J2 + s.u*s.J1

end Orientation

namespace Kerr

def ratio := width*r*invW
def meanK := (2:Scalar) * (positive.traceK + negative.traceK)
def firstK := -(meanK + positive.shearK + negative.shearK)
def mixedK := (-imaginary*ratio) * (positive.shearK - negative.shearK)
def lastK := (-ratio^2) * (meanK - positive.shearK - negative.shearK)
def wNormal := (-width*ratio*half^3) * (positive.redshift + negative.redshift)

def secondRaw := background.stageTwo first heavy invDet shortStep
def second := secondRaw.setCurvature firstK mixedK lastK
def thirdRaw := background.stageThree second heavy invDet shortStep
def third := thirdRaw.setRedshift wNormal

lemma firstK_eq : Same (secondRaw.k22.atOrder 0) firstK := by
  apply same_of_columns 2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma mixedK_eq : Same (secondRaw.k23.atOrder 0) mixedK := by
  apply same_of_columns 2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma lastK_eq : Same (secondRaw.k33.atOrder 0) lastK := by
  apply same_of_columns 2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma redshift_eq : Same (thirdRaw.w1.atOrder 0) wNormal := by
  apply same_of_columns 2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
