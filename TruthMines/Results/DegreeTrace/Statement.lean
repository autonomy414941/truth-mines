module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace

/-!
# Statements for a stretched-exponential lower bound for degree-sequence reconstruction

Declares `Counts`, `Graph`, `degree`, `counts`, `target`, `observation`,
`Estimator`, `risk`, and the headline claim `Claim.degree_sequence_lower_bound`.
-/

@[expose] public section

namespace TruthMines.Results.DegreeTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Real Filter
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

variable {n : ℕ}

abbrev Counts := ℕ → ℕ

/-- A simple graph on the initial segment of the natural numbers.
Only vertices in that segment are used. -/
structure Graph (n : ℕ) where
  adj : ℕ → ℕ → Bool
  symm : ∀ i j, adj i j = adj j i
  loopless : ∀ i, adj i i = false

def degree (G : Graph n) (x : List ℕ) (i : ℕ) := (x.filter (G.adj i)).length

/-- The degree-count vector on the surviving set, extended by zeros. -/
def counts (G : Graph n) (x : List ℕ) : Counts :=
  fun d => (x.map (degree G x)).count d

def target (G : Graph n) := counts G (List.range n)

/-- Retain each vertex independently with probability 1-p.d. The only
reported information is the histogram of degrees in the induced graph. -/
def observation (p : Parameter) (G : Graph n) : Experiment Counts :=
  push (trace p (List.range n)) (counts G)

/-- An estimator can use arbitrary auxiliary randomization after observing all traces. -/
abbrev Estimator := List Counts → Experiment Counts

def risk (p : Parameter) (G : Graph n) (t : ℕ) (D : Estimator) :=
  (sample (observation p G) t).E fun u => prob (D u) (fun q => q ≠ target G)

/-- For every fixed deletion probability in (0,1), and every sufficiently
large number of vertices, a single pair of graphs with different degree
sequences forces error strictly above one third on one input for every
randomized estimator using at most exp(c (n / log⁵ n)^(1/9)) traces. -/
def Claim.degree_sequence_lower_bound : Prop :=
  ∀ (p : Parameter),
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∃ G F : Graph n, target G ≠ target F ∧
      ∀ t : ℕ, (t:ℝ) ≤ exp (c * ((n:ℝ) / (log n)^5)^((9:ℝ)⁻¹)) →
        ∀ D : Estimator, 1/3 < risk p G t D ∨ 1/3 < risk p F t D

end

end TruthMines.Results.DegreeTrace
