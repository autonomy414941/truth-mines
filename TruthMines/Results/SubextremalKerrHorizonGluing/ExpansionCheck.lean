module

public import TruthMines.Results.SubextremalKerrHorizonGluing.ExpansionComparison

/-!
# Checking a mode identity column by column
-/

@[expose] public section
noncomputable section
namespace TruthMines.SubextremalKerrHorizonGluing.Expansion
open Substitution Latitude


namespace Kerr

/-- The three columns correspond to the two incident shear components
and the scalar lapse. The order bound rules out all higher coefficients. -/
lemma same_of_columns {f g : Linear} (n : ℕ) (h : (f-g).order ≤ n)
    (hx : (f-g).checkUpTo 0 n = true)
    (hy : (f-g).checkUpTo 1 n = true)
    (hw : (f-g).checkUpTo 2 n = true) : Same f g := by
  intro e
  have cols : ∀ i, (f-g).checkUpTo i n = true := by
    intro i
    cases i using ModeJet.three
    · exact hx
    · exact hy
    · exact hw
  exact sub_eq_zero.mp ((Linear.val_sub e f g).symm.trans ((f-g).test h cols e))

lemma trace_reflection : Same (positive.trace) negative.trace := by
  apply same_of_columns 2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
