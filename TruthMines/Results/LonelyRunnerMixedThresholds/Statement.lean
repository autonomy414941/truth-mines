module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Topology.Basic
public import TruthMines.Results.LonelyRunnerSpectralGap.Statement

set_option autoImplicit false

/-!
# Statements: Mixed Loneliness Parameter Spaces in the Lonely Runner Conjecture

Public definitions and claim statements for `TruthMines.Results.LonelyRunnerMixedThresholds`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerMixedThresholds

open TruthMines.LonelyRunnerSpectralGap

/-- A threshold vector `d : Fin k → ℝ` lies in `(0, 1 / 2]^k` (strictly off all coordinate
hyperplanes `d i = 0`, matching Jensen, `arXiv:2605.27941v1`, Definitions 1–2). -/
def IsValidThresholdVec {k : ℕ} (d : Fin k → ℝ) : Prop :=
  ∀ i : Fin k, 0 < d i ∧ d i ≤ 1 / 2

/-- A `k`-tuple of distinct positive integer speeds `(s_0, …, s_{k - 1})`. -/
def IsDistinctPosSpeeds {k : ℕ} (s : Fin k → ℕ) : Prop :=
  (∀ i : Fin k, 0 < s i) ∧ Function.Injective s

/-- **Mixed Lonely Runner Conjecture predicate (`MLRC(d)`)**: for every `k`-tuple of distinct
positive integer speeds `s`, there exists a real time `t` such that `‖s_i t‖ ≥ d_i` for every `i`
(Jensen, `arXiv:2605.27941v1`, Section 2.1, Definition 1). -/
def HoldsMixedLRC {k : ℕ} (d : Fin k → ℝ) : Prop :=
  ∀ s : Fin k → ℕ, IsDistinctPosSpeeds s →
    ∃ t : ℝ, ∀ i : Fin k, d i ≤ distInt ((s i : ℝ) * t)

/-- **`k`-dimensional mixed loneliness parameter space (`MLPS_k`)**:
`{d ∈ (0, 1 / 2]^k : MLRC(d) holds}` (Jensen, `arXiv:2605.27941v1`, Section 2.1, Definition 2). -/
def mixedLonelinessParamSpace (k : ℕ) : Set (Fin k → ℝ) :=
  {d | IsValidThresholdVec d ∧ HoldsMixedLRC d}

/-- **Coordinatewise upper boundary of `MLPS_k`**: `d ∈ MLPS_k` and increasing any single
coordinate `d i` by any `ε > 0` leaves `MLPS_k` (Jensen, `arXiv:2605.27941v1`, Section 5, p. 20:
*"it is impossible to increase any of its coordinates without leaving the space"*). -/
def IsCoordUpperBoundary {k : ℕ} (d : Fin k → ℝ) : Prop :=
  d ∈ mixedLonelinessParamSpace k ∧
    ∀ (i : Fin k) (ε : ℝ), 0 < ε →
      Function.update d i (d i + ε) ∉ mixedLonelinessParamSpace k

end TruthMines.LonelyRunnerMixedThresholds

namespace TruthMines.Results.LonelyRunnerMixedThresholds.Claim

open TruthMines.LonelyRunnerMixedThresholds

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 2, p. 20)** —
For every `k ≥ 3`, `mixedLonelinessParamSpace k` is non-convex and is not equal to any finite union
of convex subsets of `ℝ^k`. -/
def mixedLonelinessNonConvexAndNoFiniteConvexUnion : Prop :=
  (∀ k : ℕ, 3 ≤ k → ¬ Convex ℝ (mixedLonelinessParamSpace k)) ∧
  (∀ k : ℕ, 3 ≤ k → ∀ F : Finset (Set (Fin k → ℝ)),
    (∀ C ∈ F, Convex ℝ C) → mixedLonelinessParamSpace k ≠ ⋃ C ∈ F, C)

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 3 at `k = 3`, p. 20)** —
In dimension `k = 3`, the classical Lonely Runner threshold vector `c₃ = (1/4, 1/4, 1/4)` lies in
the convex hull of three pairwise distinct boundary points `b₁, b₂, b₃ ∈ MLPS_3 \ {c₃}` (lying on
both `IsCoordUpperBoundary` and `frontier (mixedLonelinessParamSpace 3)`). -/
def classicalLrcThreeInConvexHullOfOtherBoundary : Prop :=
  let c3 : Fin 3 → ℝ := fun _ => 1 / 4
  ∃ b1 b2 b3 : Fin 3 → ℝ,
    b1 ≠ b2 ∧ b1 ≠ b3 ∧ b2 ≠ b3 ∧
    b1 ≠ c3 ∧ b2 ≠ c3 ∧ b3 ≠ c3 ∧
    IsCoordUpperBoundary b1 ∧ IsCoordUpperBoundary b2 ∧ IsCoordUpperBoundary b3 ∧
    b1 ∈ frontier (mixedLonelinessParamSpace 3) ∧
    b2 ∈ frontier (mixedLonelinessParamSpace 3) ∧
    b3 ∈ frontier (mixedLonelinessParamSpace 3) ∧
    (1 / 3 : ℝ) • b1 + (1 / 3 : ℝ) • b2 + (1 / 3 : ℝ) • b3 = c3 ∧
    c3 ∈ convexHull ℝ ({b1, b2, b3} : Set (Fin 3 → ℝ))

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 4, p. 21)** —
For every `k ≥ 3` and every finite collection `F` of ordered `k`-tuples of speeds, `MLPS_k` is not
cut out by `F`: there exists `d ∈ (0, 1/2]^k \ MLPS_k` satisfying mixed loneliness on every
distinct-speed tuple `s ∈ F` (note that closing under coordinate permutations subsumes any finite
collection of unordered `k`-element speed sets). -/
def mixedLonelinessNotFinitelyDetermined : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ F : Finset (Fin k → ℕ),
    ∃ d : Fin k → ℝ, IsValidThresholdVec d ∧
      (∀ s ∈ F, IsDistinctPosSpeeds s →
        ∃ t : ℝ, ∀ i : Fin k, d i ≤ TruthMines.LonelyRunnerSpectralGap.distInt ((s i : ℝ) * t)) ∧
      d ∉ mixedLonelinessParamSpace k

end TruthMines.Results.LonelyRunnerMixedThresholds.Claim
