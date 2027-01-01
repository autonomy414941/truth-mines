module

public import TruthMines.Core.InformationTheory.DeletionChannel.Trace

/-!
# Statements for sharp mean-based complexity of ordered graph reconstruction

Declares `Graph`, `Vertices`, `Table`, `Refined`, `bit`, `adjacency`, `entry`,
`survivors`, `mean`, `byLength`, `distance`, `jointDistance`, `Recovers`,
`Observation`, `observation`, `read`, `empirical`, and the headline claim
`Claim.mean_cost`.
-/

@[expose] public section

namespace TruthMines.Results.GraphMean

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace Finset Real Filter
open TruthMines.Core.InformationTheory.FiniteExperiment.Tests

variable {n : ℕ}

@[ext] structure Graph (n : ℕ) where
  edge : ℕ → ℕ → Bool
  outside : ∀ i j, n ≤ i+j+1 → edge i j = false

abbrev Vertices := List ℕ
abbrev Table := ℕ → ℕ → ℝ
abbrev Refined := ℕ → ℕ → ℕ → ℝ

def bit (a : Bool) : ℝ := if a then 1 else 0

def adjacency (G : Graph n) (i j : ℕ) : ℝ := bit (G.edge i (j-i-1))

/-- Entry of the induced submatrix on the increasing list of survivors,
padded with zeros. Only the strict upper triangle is stored. -/
def entry (G : Graph n) (x : Vertices) (i j : ℕ) : ℝ :=
  match x[i]?, x[i+j+1]? with
  | some a, some b => adjacency G a b
  | _, _ => 0

/-- A single random list of surviving vertices indexes both axes.
Each vertex independently survives with probability 1-p.d. -/
def survivors (p : Parameter) (n : ℕ) := trace p (List.range n)

def mean (p : Parameter) (G : Graph n) : Table :=
  fun i j => (survivors p n).E fun x => entry G x i j

/-- Keep each contribution separately by output size. At a present entry,
t counts survivors strictly after the second endpoint. -/
def byLength (p : Parameter) (G : Graph n) : Refined :=
  fun i j t => (survivors p n).E fun x =>
    if x.length-(i+j+2) = t then entry G x i j else 0

def distance (n : ℕ) (A B : Table) :=
  ∑ i ∈ range n, ∑ j ∈ range n, |A i j - B i j|

def jointDistance (n : ℕ) (A B : Refined) :=
  ∑ i ∈ range n, ∑ j ∈ range n, ∑ t ∈ range n, |A i j t - B i j t|

def Recovers (p : Parameter) (n T : ℕ) (D : Table → Graph n) :=
  ∀ (G : Graph n) (A : Table), distance n A (mean p G) ≤ 1/(T:ℝ) → D A = G

abbrev Observation := ℕ → ℕ → Bool

/-- Only padded edge indicators are supplied to the estimator. -/
def observation (p : Parameter) (G : Graph n) : Experiment Observation :=
  push (survivors p n) fun x i j => decide (entry G x i j = 1)

def read (a : ℕ × ℕ) (u : Observation) := bit (u a.1 a.2)

def empirical (m : ℕ) (u : List Observation) : Table :=
  fun i j => total (read (i,j)) u / (m:ℝ)

/-- At each fixed deletion probability in (0,1), the cost of ordered
graph reconstruction from approximate means is exp(Θ(√n)). The upper
bound also counts samples, with error at most exp(-n) for each graph.
The hard pair is close even for the vector expanded by output size. -/
def Claim.mean_cost : Prop :=
  ∀ (p : Parameter),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (∃ (t m : ℕ) (D : Table → Graph n), 0 < t ∧ t ≤ m ∧
        (m:ℝ) ≤ exp (C*√(n:ℝ)) ∧ Recovers p n t D ∧
        ∀ G, prob (sample (observation p G) m)
          (fun u => D (empirical m u) ≠ G) ≤ exp (-(n:ℝ))) ∧
      (∀ t : ℕ, 0 < t → (t:ℝ) ≤ exp (c*√(n:ℝ)) →
        ∀ D : Table → Graph n, ¬ Recovers p n t D) ∧
      ∃ G F : Graph n, G ≠ F ∧
        jointDistance n (byLength p G) (byLength p F) ≤ exp (-(c*√(n:ℝ)))

end

end TruthMines.Results.GraphMean
