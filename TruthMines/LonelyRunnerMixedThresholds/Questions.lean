import TruthMines.Frontier
import TruthMines.LonelyRunnerMixedThresholds.NonFiniteDetermination
import TruthMines.LonelyRunnerMixedThresholds.BoundaryConvexHull
import TruthMines.LonelyRunnerMixedThresholds.NonConvexStaircase

set_option autoImplicit false

/-!
# Mixed Loneliness Parameter Spaces: Settled Questions and Open Frontier

Kernel-checked resolutions of Questions 2, 3 (`k = 3`), and 4 from Alathea Jensen, *Mixed
thresholds in the Lonely Runner Conjecture*, `arXiv:2605.27941v1` (May 27, 2026), Section 5,
pp. 20–21, together with the higher-dimensional Question 3 open frontier on mixed loneliness
parameter spaces.
-/

namespace TruthMines.LonelyRunnerMixedThresholds

open MeasureTheory Set

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 2, p. 20)** —
For every `k ≥ 3`, `mixedLonelinessParamSpace k` is non-convex and is not equal to any finite union
of convex subsets of `ℝ^k`. -/
@[open_question, search_keys "Lonely Runner Conjecture" "mixed thresholds"
  "mixed loneliness parameter space" "non-convexity" "finite union of convex sets"]
def MixedLonelinessNonConvexAndNoFiniteConvexUnion : Prop :=
  (∀ k : ℕ, 3 ≤ k → ¬ Convex ℝ (mixedLonelinessParamSpace k)) ∧
  (∀ k : ℕ, 3 ≤ k → ∀ F : Finset (Set (Fin k → ℝ)),
    (∀ C ∈ F, Convex ℝ C) → mixedLonelinessParamSpace k ≠ ⋃ C ∈ F, C)

theorem mixedLonelinessNonConvexAndNoFiniteConvexUnion_proved :
    MixedLonelinessNonConvexAndNoFiniteConvexUnion :=
  ⟨fun _ hk ↦ mlps_not_convex hk,
   fun _ hk F hconv ↦ mlps_not_finite_union_of_convex hk F hconv⟩

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 3 at `k = 3`, p. 20)** —
In dimension `k = 3`, the classical Lonely Runner threshold vector `c₃ = (1/4, 1/4, 1/4)` lies in
the convex hull of three pairwise distinct boundary points `b₁, b₂, b₃ ∈ MLPS_3 \ {c₃}` (lying on
both `IsCoordUpperBoundary` and `frontier (mixedLonelinessParamSpace 3)`). -/
@[open_question, search_keys "Lonely Runner Conjecture" "mixed thresholds"
  "classical LRC boundary convex hull" "MLPS_3" "coordinate upper boundary"]
def ClassicalLrcThreeInConvexHullOfOtherBoundary : Prop :=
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

theorem classicalLrcThreeInConvexHullOfOtherBoundary_proved :
    ClassicalLrcThreeInConvexHullOfOtherBoundary :=
  classical_lrc_three_in_convexHull_other_boundary

/-- **Settled (Jensen `arXiv:2605.27941v1`, Section 5, Question 4, p. 21)** —
For every `k ≥ 3` and every finite collection `F` of ordered `k`-tuples of speeds, `MLPS_k` is not
cut out by `F`: there exists `d ∈ (0, 1/2]^k \ MLPS_k` satisfying mixed loneliness on every
distinct-speed tuple `s ∈ F` (note that closing under coordinate permutations subsumes any finite
collection of unordered `k`-element speed sets). -/
@[open_question, search_keys "Lonely Runner Conjecture" "mixed thresholds"
  "finitely determined" "finite speed test set" "MLPS_k"]
def MixedLonelinessNotFinitelyDetermined : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ F : Finset (Fin k → ℕ),
    ∃ d : Fin k → ℝ, IsValidThresholdVec d ∧
      (∀ s ∈ F, IsDistinctPosSpeeds s →
        ∃ t : ℝ, ∀ i : Fin k, d i ≤ TruthMines.LonelyRunnerSpectralGap.distInt ((s i : ℝ) * t)) ∧
      d ∉ mixedLonelinessParamSpace k

theorem mixedLonelinessNotFinitelyDetermined_proved :
    MixedLonelinessNotFinitelyDetermined :=
  fun _ hk F ↦ mlps_not_finitely_determined hk F

/-! ### Open Frontier Questions -/

/-- **Open Frontier (Jensen `arXiv:2605.27941v1`, Section 5, Question 3 for `k ≥ 4`, p. 20)** —
Does the classical Lonely Runner threshold point `c_k = (1 / (k + 1), …, 1 / (k + 1))` lie in the
convex hull of coordinatewise upper boundary points (`IsCoordUpperBoundary`, following Jensen's
Section 5 upper-boundary notion) of `MLPS_k` distinct from `c_k` for every `k ≥ 4`? -/
@[open_question, search_keys "Lonely Runner Conjecture" "mixed thresholds"
  "classical LRC boundary convex hull" "higher dimensions k >= 4"]
def ClassicalLrcHigherDimInConvexHullOfOtherBoundary : Prop :=
  ∀ k : ℕ, 4 ≤ k →
    let ck : Fin k → ℝ := fun _ => 1 / ((k + 1 : ℕ) : ℝ)
    ck ∈ convexHull ℝ ({b : Fin k → ℝ | IsCoordUpperBoundary b ∧ b ≠ ck})

end TruthMines.LonelyRunnerMixedThresholds
