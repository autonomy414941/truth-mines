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

/-- Separate the zeroth-order coefficient from the differentiated inputs.
Each kernel reduction can release its intermediate numerator products before
the next one starts. Together the two tests cover all five coefficients. -/
lemma check_column_four {f : Linear} {i : Fin 3}
    (h : f.check i 0 = true)
    (h' : (f.check i 1 && f.check i 2 && f.check i 3 && f.check i 4) = true) :
    f.checkUpTo i 4 = true := by
  simpa only [Linear.checkUpTo, h, Bool.true_and] using h'

lemma trace_reflection : Same (positive.trace) negative.trace := by
  apply same_of_columns 2
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end Kerr

end TruthMines.SubextremalKerrHorizonGluing.Expansion
