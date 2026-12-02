import TruthMines.Frontier
import TruthMines.StochasticVotingAcyclicity.Main

/-!
# Named Questions and Frontier for Stochastic Voting Acyclicity

This module registers the unconditional formal proof of Conjecture `conj:strict-majority-acyclic`
of Pavel Chebotarev and Anastasia Ivanova, *Cooperation, Competition, and Social Dynamics in Voting
on Stochastic Reforms* (`arXiv:2612.00058`).

## Settled
* `ChebotarevIvanovaStrictMajorityAcyclicityConjecture` (**proved**): proved unconditionally for
  every population size `popSize : ℕ` by `chebotarevIvanovaStrictMajorityAcyclicityConjecture_proved`.
-/

set_option autoImplicit false

namespace TruthMines.StochasticVotingAcyclicity

/-- Conjecture `conj:strict-majority-acyclic` of Pavel Chebotarev and Anastasia Ivanova
(`arXiv:2612.00058`): under simple majority in a neutral Gaussian environment (`μ = 0`, `σ > 0`),
the directed graph of strictly beneficial one-agent structural transitions in an `I|G1|G2` society
with two open groups is acyclic for every population size `popSize`. -/
@[open_question, search_keys "2612.00058" "Chebotarev" "Ivanova" "ViSE" "acyclic" "simple majority"]
def ChebotarevIvanovaStrictMajorityAcyclicityConjecture : Prop :=
  ∀ (popSize : ℕ) (st : SocietyState popSize),
    ¬ Relation.TransGen (StrictTransition popSize) st st

/-- Unconditional formal proof of `ChebotarevIvanovaStrictMajorityAcyclicityConjecture`. -/
theorem chebotarevIvanovaStrictMajorityAcyclicityConjecture_proved :
    ChebotarevIvanovaStrictMajorityAcyclicityConjecture :=
  strictTransition_acyclic

end TruthMines.StochasticVotingAcyclicity
