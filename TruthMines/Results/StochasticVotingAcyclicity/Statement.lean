module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Logic.Relation

/-!
# Statements for Stochastic Voting Acyclicity under Simple Majority

Exact rational and real formalization of the `I|G1|G2` utilitarian voting model in a neutral
Gaussian environment (`μ = 0`, `σ > 0`) under simple majority (`thresh = popSize / 2`), and the
headline claims settling Conjecture `conj:strict-majority-acyclic` of Pavel Chebotarev and
Anastasia Ivanova, *Cooperation, Competition, and Social Dynamics in Voting on Stochastic Reforms*
(`arXiv:2612.00058`).
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Results.StochasticVotingAcyclicity

open Finset

/-- Exact probability `P(Bin(trials, 1/2) = idx)` over `ℚ`, vanishing outside `[0, trials]`. -/
def binomProb (trials : ℕ) (idx : ℤ) : ℚ :=
  if 0 ≤ idx ∧ idx ≤ (trials : ℤ) then
    (Nat.choose trials idx.toNat : ℚ) / (2 : ℚ) ^ trials
  else
    0

/-- Central binomial probability `P(Bin(trials, 1/2) = ⌊trials / 2⌋)`. -/
def centralBinom (trials : ℕ) : ℚ :=
  binomProb trials ((trials / 2 : ℕ) : ℤ)

/-- Strict upper tail probability `P(Bin(trials, 1/2) > cut)` over `ℚ`. -/
def upperTail (cut : ℤ) (trials : ℕ) : ℚ :=
  ∑ idx ∈ Finset.range (trials + 1), if cut < (idx : ℤ) then binomProb trials (idx : ℤ) else 0

/-- Macrostate of an `I|G1|G2` society of size `popSize`, recording the sizes of the two
utilitarian groups; the remaining `popSize - leftSize - rightSize` agents are individualists. -/
structure SocietyState (popSize : ℕ) where
  leftSize : ℕ
  rightSize : ℕ
  sum_le : leftSize + rightSize ≤ popSize
  deriving DecidableEq

/-- Probability that a group of size `grp` casts zero votes (certain when empty, `1/2` when
nonempty under a neutral symmetric distribution). -/
def halfWeight (grp : ℕ) : ℚ :=
  if grp = 0 then 1 else (1 : ℚ) / 2

/-- Scaled expected capital gain of an individualist in a society of size `popSize` with group
sizes `leftSize` and `rightSize` under simple majority `thresh = popSize / 2`. -/
def indEcgRat (popSize leftSize rightSize : ℕ) : ℚ :=
  let thresh : ℤ := (popSize / 2 : ℕ)
  let rem : ℕ := popSize - leftSize - rightSize - 1
  let hLeft : ℚ := halfWeight leftSize
  let hRight : ℚ := halfWeight rightSize
  hLeft * hRight * binomProb rem thresh +
  (1 - hLeft) * hRight * binomProb rem (thresh - (leftSize : ℤ)) +
  hLeft * (1 - hRight) * binomProb rem (thresh - (rightSize : ℤ)) +
  (1 - hLeft) * (1 - hRight) * binomProb rem (thresh - (leftSize : ℤ) - (rightSize : ℤ))

/-- Numerator of the scaled expected capital gain of a member of a group of size `grp` facing a
competing group of size `other` under simple majority `thresh = popSize / 2`. -/
def groupNumerRat (popSize grp other : ℕ) : ℚ :=
  let thresh : ℤ := (popSize / 2 : ℕ)
  let ind : ℕ := popSize - grp - other
  let hOther : ℚ := halfWeight other
  2 * (hOther * (upperTail (thresh - (grp : ℤ)) ind - upperTail thresh ind) +
       (1 - hOther) *
         (upperTail (thresh - (grp : ℤ) - (other : ℤ)) ind -
          upperTail (thresh - (other : ℤ)) ind))

/-- Scaled real-valued ECG of an individualist (`(√(2π) / σ) * E_I`). -/
noncomputable def indEcg (popSize : ℕ) (st : SocietyState popSize) : ℝ :=
  (indEcgRat popSize st.leftSize st.rightSize : ℝ)

/-- Scaled real-valued ECG of a left-group member (`(√(2π) / σ) * E_{G1}`). -/
noncomputable def leftGroupEcg (popSize : ℕ) (st : SocietyState popSize) : ℝ :=
  (groupNumerRat popSize st.leftSize st.rightSize : ℝ) / (2 * Real.sqrt (st.leftSize : ℝ))

/-- Scaled real-valued ECG of a right-group member (`(√(2π) / σ) * E_{G2}`). -/
noncomputable def rightGroupEcg (popSize : ℕ) (st : SocietyState popSize) : ℝ :=
  (groupNumerRat popSize st.rightSize st.leftSize : ℝ) / (2 * Real.sqrt (st.rightSize : ℝ))

/-- A strictly beneficial one-agent structural transition in an `I|G1|G2` society with two open
groups under simple majority in a neutral Gaussian environment (`μ = 0`, `σ > 0`). -/
inductive StrictTransition (popSize : ℕ) : SocietyState popSize → SocietyState popSize → Prop
  | joinLeft {src dst : SocietyState popSize}
      (hInd : src.leftSize + src.rightSize < popSize)
      (hLeft : dst.leftSize = src.leftSize + 1)
      (hRight : dst.rightSize = src.rightSize)
      (hGain : indEcg popSize src < leftGroupEcg popSize dst) :
      StrictTransition popSize src dst
  | joinRight {src dst : SocietyState popSize}
      (hInd : src.leftSize + src.rightSize < popSize)
      (hLeft : dst.leftSize = src.leftSize)
      (hRight : dst.rightSize = src.rightSize + 1)
      (hGain : indEcg popSize src < rightGroupEcg popSize dst) :
      StrictTransition popSize src dst
  | leaveLeft {src dst : SocietyState popSize}
      (hPos : 0 < src.leftSize)
      (hLeft : dst.leftSize = src.leftSize - 1)
      (hRight : dst.rightSize = src.rightSize)
      (hGain : leftGroupEcg popSize src < indEcg popSize dst) :
      StrictTransition popSize src dst
  | leaveRight {src dst : SocietyState popSize}
      (hPos : 0 < src.rightSize)
      (hLeft : dst.leftSize = src.leftSize)
      (hRight : dst.rightSize = src.rightSize - 1)
      (hGain : rightGroupEcg popSize src < indEcg popSize dst) :
      StrictTransition popSize src dst
  | transferLeftToRight {src dst : SocietyState popSize}
      (hPos : 0 < src.leftSize)
      (hLeft : dst.leftSize = src.leftSize - 1)
      (hRight : dst.rightSize = src.rightSize + 1)
      (hGain : leftGroupEcg popSize src < rightGroupEcg popSize dst) :
      StrictTransition popSize src dst
  | transferRightToLeft {src dst : SocietyState popSize}
      (hPos : 0 < src.rightSize)
      (hLeft : dst.leftSize = src.leftSize + 1)
      (hRight : dst.rightSize = src.rightSize - 1)
      (hGain : rightGroupEcg popSize src < leftGroupEcg popSize dst) :
      StrictTransition popSize src dst

/-- The strictly beneficial transition digraph for population `popSize` has a nonempty directed
cycle (closed walk of length at least one). -/
def HasDirectedCycle (popSize : ℕ) : Prop :=
  ∃ st : SocietyState popSize, Relation.TransGen (StrictTransition popSize) st st

/-- Conjecture `conj:strict-majority-acyclic` of Pavel Chebotarev and Anastasia Ivanova
(`arXiv:2612.00058`): under simple majority in a neutral Gaussian environment (`μ = 0`, `σ > 0`),
the directed graph of strictly beneficial one-agent structural transitions in an `I|G1|G2` society
with two open groups is acyclic for every population size `popSize`. -/
def Claim.chebotarevIvanovaStrictMajorityAcyclicityConjecture_proved : Prop :=
  ∀ (popSize : ℕ) (st : SocietyState popSize),
    ¬ Relation.TransGen (StrictTransition popSize) st st

/-- Equivalent cycle-free formulation: for every population size `popSize`, the transition
digraph has no directed cycle. -/
def Claim.not_hasDirectedCycle : Prop :=
  ∀ popSize : ℕ, ¬ HasDirectedCycle popSize

end TruthMines.Results.StochasticVotingAcyclicity
