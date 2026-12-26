module

public import TruthMines.Results.GraphCompleteness.Statement
import TruthMines.Results.GraphCompleteness.Incomplete

/-!
# Proofs for incompleteness of the infinite graph space
-/

noncomputable section

namespace TruthMines.Results.GraphCompleteness

/-- **Problem 7.2.** A sequence of countable graphs with clique cover
at most three is Cauchy, yet converges to no eligible graph, including
graphs with uncountably many vertices. -/
public theorem spectrum_incomplete : Claim.spectrum_incomplete := by
  refine ⟨tail, fun n => ⟨inferInstanceAs (Countable V), tail_eligible n, tags _⟩, ?_, ?_⟩
  · intro ε p
    obtain ⟨N, e⟩ := err_small p
    exact ⟨N, fun _ a _ b => (tail_distance a b).trans_lt e⟩
  · rintro ⟨G, g, conv⟩
    obtain ⟨ε, p, M, far⟩ := separated g
    obtain ⟨N, close⟩ := conv ε p
    exact (close (max M N) (le_max_right _ _)).not_ge (far _ (le_max_left _ _))

end TruthMines.Results.GraphCompleteness
