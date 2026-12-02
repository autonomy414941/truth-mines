import TruthMines.StochasticVotingAcyclicity.Acyclicity

/-!
# Headline Results for Stochastic Voting Acyclicity under Simple Majority

Exports the unconditional resolution of Conjecture `conj:strict-majority-acyclic` of Pavel
Chebotarev and Anastasia Ivanova, *Cooperation, Competition, and Social Dynamics in Voting on
Stochastic Reforms* (`arXiv:2612.00058`), together with the three structural barrier theorems
(`no_polar_reversal_transfer`, `upperZone_entry_barrier`, `lowerZone_largeExit_barrier`) and the
exact equivalence between real-valued ECG inequalities and squared rational inequalities.
-/

set_option autoImplicit false

namespace TruthMines.StochasticVotingAcyclicity

/-- Bundled statement of the three structural barriers and unconditional acyclicity for every
population size `popSize : ℕ`. -/
theorem stochastic_voting_acyclicity_summary (popSize : ℕ) :
    (∀ st : SocietyState popSize, ¬ Relation.TransGen (StrictTransition popSize) st st) ∧
    (¬ HasDirectedCycle popSize) ∧
    (∀ small large : ℕ, small < large → small + large ≤ popSize →
      (large : ℚ) * (groupNumerRat popSize (small + 1) (large - 1)) ^ 2 ≤
        ((small + 1 : ℕ) : ℚ) * (groupNumerRat popSize large small) ^ 2) ∧
    (∀ grp large : ℕ, 1 ≤ grp → grp ≤ large → grp + large ≤ popSize →
      groupNumerRat popSize grp large * centralBinom (popSize - 2 * grp + 1) ≤
        2 * indEcgRat popSize (grp - 1) large) ∧
    (∀ small large : ℕ, small < large → small + large ≤ popSize →
      inLowerZone popSize small →
      4 * (large : ℚ) * (indEcgRat popSize small (large - 1)) ^ 2 ≤
        (groupNumerRat popSize large small) ^ 2) :=
  ⟨strictTransition_acyclic popSize,
   not_hasDirectedCycle popSize,
   fun _ _ hLt hSum => no_polar_reversal_transfer hLt hSum,
   fun _ _ hPos hLe hSum => upperZone_entry_barrier_rat hPos hLe hSum,
   fun _ _ hLt hSum hLow => lowerZone_largeExit_barrier hLt hSum hLow⟩

end TruthMines.StochasticVotingAcyclicity
