module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionCheck

/-!
# The two shear projections and the trace at the first resonance
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


namespace Kerr

lemma shearPositive : Same (qPlus qTotal) positive.shear := by
  apply same_of_columns 2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma shearNegative : Same (qMinus qTotal) negative.shear := by
  apply same_of_columns 2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

lemma traceIdentity : Same (qTrace qTotal) positive.trace := by
  apply same_of_columns 2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

theorem firstIdentities : FirstIdentities qTotal :=
  ⟨shearPositive, shearNegative, traceIdentity, trace_reflection⟩

theorem firstMomentUnique (b : ℝ) (hb : |b| < 1) : ModeJet.QUnique b hb :=
  firstKernel b hb firstIdentities

/-- The coupled shear and lapse operator is invertible for every subextremal spin. -/
def firstMomentEquiv (b : ℝ) (hb : |b| < 1) (s : ℕ) :=
  ModeJet.qEquiv b hb (firstMomentUnique b hb) s

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
