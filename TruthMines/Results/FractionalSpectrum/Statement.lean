module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Definitions

public import TruthMines.Results.LexicographicSpectrum.Statement

/-!
# Statements for fractionally equivalent graphs with different spectral values

Declares `Claim.fritz`, answering Fritz's Problem 6.8 (arXiv:1901.01090).
-/

@[expose] public noncomputable section

open TruthMines.Core.Combinatorics.GraphSpectrum TruthMines.Results.LexicographicSpectrum

namespace TruthMines.Results.FractionalSpectrum

/-- A two-fold fractional homomorphism in the sense of Fritz need
not be monotone for every semiring-homomorphic graph invariant. -/
def Claim.fritz : Prop :=
  ∃ (G H : Graph) (f : Graph → ℝ), G.Small ∧ H.Small ∧ Spectral Graph.Small f ∧
    (lex G (.clique 2)).Maps (lex H (.clique 2)) ∧
    (lex H (.clique 2)).Maps (lex G (.clique 2)) ∧ f H < f G

end TruthMines.Results.FractionalSpectrum
