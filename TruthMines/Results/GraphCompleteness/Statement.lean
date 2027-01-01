module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Definitions

/-!
# Statements for incompleteness of the infinite graph space

Declares `gaps`, `distance`, and the headline theorem `Claim.spectrum_incomplete`,
answering Problem 7.2 of de Boer, Buys and Zuiddam (arXiv:2404.16763).
-/

@[expose] public noncomputable section

open TruthMines.Core.Combinatorics.GraphSpectrum
open scoped Classical

namespace TruthMines.Results.GraphCompleteness

def gaps (G H : Graph) : Set ℝ :=
  {z | ∃ F, Spectral Graph.Eligible F ∧ |F G - F H| = z}

def distance (G H : Graph) : ℝ := sSup (gaps G H)

/-- **Problem 7.2.** A sequence of countable graphs with clique cover
at most three is Cauchy, yet converges to no eligible graph, including
graphs with uncountably many vertices. -/
def Claim.spectrum_incomplete : Prop :=
  ∃ X : ℕ → Graph,
    (∀ n, Countable (X n).V ∧ (X n).Eligible ∧ (X n).Maps (.clique 3)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ m ≥ N, ∀ n ≥ N, distance (X m) (X n) < ε) ∧
    ¬∃ G : Graph, G.Eligible ∧
      ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, distance (X n) G < ε

end TruthMines.Results.GraphCompleteness
