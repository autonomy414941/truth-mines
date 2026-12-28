module

public import TruthMines.Results.MetricVoting.Statement.Model
public import TruthMines.Results.MetricVoting.Statement.TwoLevel
public import TruthMines.Results.MetricVoting.Statement.Four
public import TruthMines.Results.MetricVoting.Statement.ThreeTypes
public import TruthMines.Results.MetricVoting.Statement.ThreeTypesCert
public import TruthMines.Results.MetricVoting.Statement.Five
public import TruthMines.Results.MetricVoting.Statement.FiveCert
public import TruthMines.Results.MetricVoting.Statement.GroupScores

/-!
# Statements for Randomized Metric Distortion Bounds

Declares all settled `Claim.*` propositions across the `MetricVoting` package:
- `Claim.prefix_pairwise_lower_bound` (pairwise counts plus ordered ballot prefixes)
- `Claim.twoLevel_*` (two-level biases of Charikar and Ramakrishnan, SODA 2022)
- `Claim.four_*` (four-candidate distortion bounds and numerical enclosure)
- `Claim.threeTypes_*` (at most three distinct rankings, conditional on `ThreeTypes.Certificate`)
- `Claim.five_*` (five candidates, conditional on `Five.Certificate`)
- `Claim.groupScores_distortion` (unrestricted distortion upper bound, conditional on `Tables.GridChecks`)
-/

@[expose] public section

namespace TruthMines.Results.MetricVoting

open TruthMines.MetricVoting

/-- Prefix and pairwise lower bound on ten voters and `5k + n` candidates. -/
def Claim.prefix_pairwise_lower_bound : Prop :=
  ∀ (k n : ℕ), 0 < k → 0 < n →
    ∃ P : Profile (Candidate k n), Valid P ∧
      ∀ p : Lottery (Candidate k n), ∃ Q : Profile (Candidate k n),
        Valid Q ∧ Agree k P Q ∧ ∀ D < 2 + (n : ℝ) / (8 * n + 15), Beats Q p D

/-- Equation (3) gives the optimal factor for each candidate count at least four. -/
def Claim.twoLevel_sharp : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ (D : ℝ),
    TwoLevel.Strict k D ↔ TwoLevel.Family (1 / (k : ℝ)) D

/-- The factor remains sharp with arbitrary voter locations, weak
comparisons and candidate distances from the benchmark in {0,r}. -/
def Claim.twoLevel_sharp_weak : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ (D : ℝ),
    TwoLevel.Weak k D ↔ TwoLevel.Family (1 / (k : ℝ)) D

/-- The same threshold for the simultaneous generalized (0,1,2,3) inequalities. -/
def Claim.twoLevel_sharp_generalized : Prop :=
  ∀ {k : ℕ}, 0 < k → ∀ (D : ℝ),
    TwoLevel.Generalized k D ↔ TwoLevel.Family (1 / (k : ℝ)) D

/-- The limiting family characterizes simultaneous attainability at all counts. -/
def Claim.twoLevel_uniform : Prop :=
  ∀ (D : ℝ),
    (∀ k : ℕ, 0 < k → TwoLevel.Strict k D) ↔ TwoLevel.Family 0 D

def Claim.twoLevel_uniform_weak : Prop :=
  ∀ (D : ℝ),
    (∀ k : ℕ, 0 < k → TwoLevel.Weak k D) ↔ TwoLevel.Family 0 D

def Claim.twoLevel_enclosure : Prop :=
  (¬ ∀ k : ℕ, 0 < k → TwoLevel.Strict k 2.11263537) ∧
    (∀ k : ℕ, 0 < k → TwoLevel.Weak k 2.11263538)

/-- The four-candidate extremal family suffices for arbitrary finite electorates. -/
def Claim.four_sharp : Prop :=
  ∀ (D : ℝ), Four.Attainable D ↔ Four.FamilyBound D

/-- The same threshold holds for weakly consistent pseudometrics. -/
def Claim.four_sharp_weak : Prop :=
  ∀ (D : ℝ), Four.WeaklyAttainable D ↔ Four.FamilyBound D

/-- A numerical enclosure of the optimal guarantee. -/
def Claim.four_enclosure : Prop :=
  ¬ Four.Attainable 2.0495737 ∧ Four.WeaklyAttainable 2.049574

/-- All strict metric realizations of profiles with at most three orders. -/
def Claim.threeTypes_sharp : Prop :=
  ThreeTypes.Certificate → ∀ (D : ℝ),
    ThreeTypes.Attainable D ↔ TwoLevel.Family 0 D

/-- Arbitrary pseudometrics with weak consistency give the same answer. -/
def Claim.threeTypes_sharp_weak : Prop :=
  ThreeTypes.Certificate → ∀ (D : ℝ),
    ThreeTypes.WeaklyAttainable D ↔ TwoLevel.Family 0 D

/-- Exactly three rankings suffice for sharpness, even restricting to
strict metrics in which the candidates are equidistant. -/
def Claim.threeTypes_sharp_three : Prop :=
  ThreeTypes.Certificate → ∀ (D : ℝ),
    ThreeTypes.Equidistant D ↔ TwoLevel.Family 0 D

/-- The three domains have the same least achievable distortion. Together
with two_rankings this gives the minimum ranking count for the lower bound. -/
def Claim.threeTypes_enclosure : Prop :=
  ThreeTypes.Certificate →
    ∃ D : ℝ, 2.11263537 < D ∧ D ≤ 2.11263538 ∧
      IsLeast {d | ThreeTypes.Attainable d} D ∧
      IsLeast {d | ThreeTypes.WeaklyAttainable d} D ∧
      IsLeast {d | ThreeTypes.Equidistant d} D ∧
      IsLeast {d | TwoLevel.Family 0 d} D

/-- Equation (3) is sharp with five candidates, even against all strict metrics. -/
def Claim.five_sharp : Prop :=
  Five.Certificate → ∀ (D : ℝ),
    Five.Attainable D ↔ TwoLevel.Family (1/2) D

/-- The threshold is unchanged for the weak comparison and pseudometric model. -/
def Claim.five_sharp_weak : Prop :=
  Five.Certificate → ∀ (D : ℝ),
    Five.WeaklyAttainable D ↔ TwoLevel.Family (1/2) D

/-- Both models have the same least achievable factor, in an interval of
width 10⁻¹⁰ strictly above the rounded 2.06323 in Conjecture 1. -/
def Claim.five_enclosure : Prop :=
  Five.Certificate →
    ∃ D : ℝ, 2.0632328304 < D ∧ D ≤ 2.0632328305 ∧
      IsLeast {d | Five.Attainable d} D ∧ IsLeast {d | Five.WeaklyAttainable d} D

/-- The witness obligations are precisely the grid tests and the upper
bound on L. All quantification over elections and metrics is in `Universal`. -/
def Claim.groupScores_distortion : Prop :=
  ∀ (f : GroupScores.Tables) {m M : GroupScores.Mesh} {X H : ℝ → ℝ},
    f.GridChecks m M X H → f.L ≤ 0.562187113365 →
    GroupScores.Universal 2.12437422673

end TruthMines.Results.MetricVoting
