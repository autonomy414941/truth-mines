module

public import TruthMines.Results.LonelyRunnerCodimensionThree.Statement

set_option autoImplicit false

/-!
# Statements: Codimension-Five Lonely Runner Subtorus Spectra

Public claim statements for `TruthMines.Results.LonelyRunnerCodimensionFive`.
-/

@[expose] public section

namespace TruthMines.Results.LonelyRunnerCodimensionFive.Claim

open TruthMines.LonelyRunnerCodimensionThree

/-- **Theorem 1 (Codimension-Five No-Free-Coordinate `1 / 6` Loneliness Bound for `n ≥ 8`)**:
for every `n ≥ 8` and every proper `(n - 5)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` without
a free coordinate (`¬ HasFreeCoordinate U`), `1 / 6 ≤ subtorusMaxLoneliness U` and
`subtorusCenterDist U ≤ 1 / 3`. -/
def codimensionFiveNoFreeCoordSixthThreshold : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ U : Set (Fin n → ℝ),
    IsSubtorusOfDim (n - 5) n U → IsProperSubtorus U → ¬ HasFreeCoordinate U →
      1 / 6 ≤ subtorusMaxLoneliness U ∧ subtorusCenterDist U ≤ 1 / 3

/-- **Theorem 2 (Two-Sided Sharpness Certificates for `1 / 6` and the `n ≥ 8` Dimension Cutoff)**:
1. For every `n ≥ 8`, there exists a proper `(n - 5)`-dimensional connected subtorus
   `U ⊆ (ℝ/ℤ)^n` without a free coordinate achieving `subtorusMaxLoneliness U = 1 / 6` and
   `subtorusCenterDist U = 1 / 3`.
2. At `n = 7`, the `1 / 6` bound fails: there exists a proper `2`-dimensional connected subtorus
   `U ⊆ (ℝ/ℤ)^7` without a free coordinate (`g2SixExtSubtorus`, re-verifying the exceptional plane
   of Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`, Supplement A Theorem A3.1) satisfying
   `subtorusMaxLoneliness U = 3 / 19 < 1 / 6` and `subtorusCenterDist U = 13 / 38 > 1 / 3`. -/
def codimensionFiveSixthThresholdTwoSidedSharpness : Prop :=
  (∀ n : ℕ, 8 ≤ n →
    ∃ U : Set (Fin n → ℝ),
      IsSubtorusOfDim (n - 5) n U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 1 / 6 ∧
      subtorusCenterDist U = 1 / 3) ∧
  (∃ U : Set (Fin 7 → ℝ),
      IsSubtorusOfDim 2 7 U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 3 / 19 ∧
      subtorusMaxLoneliness U < 1 / 6 ∧
      subtorusCenterDist U = 13 / 38 ∧
      1 / 3 < subtorusCenterDist U)

/-- **Theorem 3 (Unconditional `n ≥ 7` Dimension-Stabilization of Codimension-Five Lonely Runner
Spectra Above `1 / 3`, Giri & Kravitz Problem 1.6 on `(1 / 3, 1 / 2]`)**:
every proper `(n - 5)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 8`) with
`1 / 3 < subtorusCenterDist U` necessarily has a free coordinate (`HasFreeCoordinate U`), and
across all dimensions `n ≥ 7`,
`S_{n - 5}(𝕋^n) ∩ (1 / 3, 1 / 2] = S_2(𝕋^7) ∩ (1 / 3, 1 / 2]`. -/
def codimensionFiveSpectrumStabilizationAboveOneThird : Prop :=
  (∀ n : ℕ, 8 ≤ n → ∀ U : Set (Fin n → ℝ),
    IsSubtorusOfDim (n - 5) n U → IsProperSubtorus U → 1 / 3 < subtorusCenterDist U →
      HasFreeCoordinate U) ∧
  (∀ n : ℕ, 7 ≤ n →
    lonelyRunnerSpectrum (n - 5) n ∩ Set.Ioc (1 / 3) (1 / 2) =
      lonelyRunnerSpectrum 2 7 ∩ Set.Ioc (1 / 3) (1 / 2))

end TruthMines.Results.LonelyRunnerCodimensionFive.Claim
