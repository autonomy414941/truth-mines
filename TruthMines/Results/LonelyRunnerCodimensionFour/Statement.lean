module

public import TruthMines.Results.LonelyRunnerCodimensionThree.Statement

set_option autoImplicit false

/-!
# Statements: Codimension-Four Lonely Runner Subtorus Spectra

Public definitions and claim statements for `TruthMines.Results.LonelyRunnerCodimensionFour`.
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open TruthMines.LonelyRunnerCodimensionThree

/-- Generator matrix of the `2`-dimensional `G_2` root subtorus
`U_C = {(x, y, x + y, 2x + y, 3x + y, 3x + 2y)} ⊆ (ℝ/ℤ)^6`. -/
def g2Generators : Fin 2 → Fin 6 → ℤ :=
  ![![1, 0, 1, 2, 3, 3], ![0, 1, 1, 1, 1, 2]]

/-- The `2`-dimensional `G_2` root subtorus
`U_C = {(x, y, x + y, 2x + y, 3x + y, 3x + 2y)} ⊆ (ℝ/ℤ)^6`. -/
def g2Subtorus : Set (Fin 6 → ℝ) :=
  subtorusFromGenerators g2Generators

end TruthMines.LonelyRunnerCodimensionFour

namespace TruthMines.Results.LonelyRunnerCodimensionFour.Claim

open TruthMines.LonelyRunnerCodimensionThree
open TruthMines.LonelyRunnerCodimensionFour

/-- **Theorem 1 (Sharp Codimension-Four No-Free-Coordinate Loneliness Threshold)**:
for every `n ≥ 7` and every proper `(n - 4)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` without
a free coordinate (`¬ HasFreeCoordinate U`), `1 / 5 ≤ subtorusMaxLoneliness U` and
`subtorusCenterDist U ≤ 3 / 10`. -/
def codimensionFourNoFreeCoordFifthThreshold : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ U : Set (Fin n → ℝ),
    IsSubtorusOfDim (n - 4) n U → IsProperSubtorus U → ¬ HasFreeCoordinate U →
      1 / 5 ≤ subtorusMaxLoneliness U ∧ subtorusCenterDist U ≤ 3 / 10

/-- **Theorem 2 (Two-Sided Sharpness Certificates for `1 / 5` and `n ≥ 7`, Including the `G_2`
Root Subtorus on `𝕋^6`)**:
1. For every `n ≥ 7`, there exists a proper `(n - 4)`-dimensional connected subtorus
   `U ⊆ (ℝ/ℤ)^n` without a free coordinate achieving `subtorusMaxLoneliness U = 1 / 5` and
   `subtorusCenterDist U = 3 / 10`.
2. At `n = 6`, there exists a proper `2`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^6` without a
   free coordinate (`g2Subtorus`) satisfying `subtorusMaxLoneliness U = 1 / 6` (`< 1 / 5`) and
   `subtorusCenterDist U = 1 / 3` (`> 3 / 10`). -/
def codimensionFourFifthThresholdTwoSidedSharpness : Prop :=
  (∀ n : ℕ, 7 ≤ n →
    ∃ U : Set (Fin n → ℝ),
      IsSubtorusOfDim (n - 4) n U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 1 / 5 ∧
      subtorusCenterDist U = 3 / 10) ∧
  (∃ U : Set (Fin 6 → ℝ),
      IsSubtorusOfDim 2 6 U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 1 / 6 ∧
      subtorusCenterDist U = 1 / 3)

/-- **Theorem 3 (Unconditional `n ≥ 6` Dimension-Stabilization of Codimension-Four Lonely Runner
Spectra Above `3 / 10`)**:
every proper `(n - 4)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 7`) with
`3 / 10 < subtorusCenterDist U` necessarily has a free coordinate (`HasFreeCoordinate U`), and
across all dimensions `n ≥ 6`,
`S_{n - 4}(𝕋^n) ∩ (3 / 10, 1 / 2] = S_2(𝕋^6) ∩ (3 / 10, 1 / 2]`. -/
def codimensionFourSpectrumStabilizationAboveThreeTenths : Prop :=
  (∀ n : ℕ, 7 ≤ n → ∀ U : Set (Fin n → ℝ),
    IsSubtorusOfDim (n - 4) n U → IsProperSubtorus U → 3 / 10 < subtorusCenterDist U →
      HasFreeCoordinate U) ∧
  (∀ n : ℕ, 6 ≤ n →
    lonelyRunnerSpectrum (n - 4) n ∩ Set.Ioc (3 / 10) (1 / 2) =
      lonelyRunnerSpectrum 2 6 ∩ Set.Ioc (3 / 10) (1 / 2))

/-- **Theorem 4 (Complete Classification of `2`-Dimensional Subtori of `𝕋^6` Below `1 / 5`,
Settling the Corrected Subtorus Formulation of V. Bonfioli's Section 8 Conjecture at `n = 6` and
Closing the `[2 / 11, 1 / 5)` Gap of Yi, Gill, Kim & Bu on `𝕋^6`)**:
every proper `2`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^6` without a free coordinate satisfying
`subtorusMaxLoneliness U < 1 / 5` is a signed coordinate permutation of `g2Subtorus`, and hence
satisfies `subtorusMaxLoneliness U = 1 / 6` and `subtorusCenterDist U = 1 / 3 ∈ S_1(𝕋^5)`. -/
def sixTorusNoFreeCoordBelowFifthClassification : Prop :=
  ∀ U : Set (Fin 6 → ℝ),
    IsSubtorusOfDim 2 6 U → IsProperSubtorus U → ¬ HasFreeCoordinate U →
      subtorusMaxLoneliness U < 1 / 5 →
        IsSignedCoordPerm U g2Subtorus ∧
        subtorusMaxLoneliness U = 1 / 6 ∧
        subtorusCenterDist U = 1 / 3 ∧
        subtorusCenterDist U ∈ lonelyRunnerSpectrum 1 5

/-- **Theorem 5 (`n = 6` to `n = 5` Top-Band Spectrum Stabilization Above `3 / 10`)**:
on `(3 / 10, 1 / 2]`, the `2`-dimensional subtorus spectrum of `𝕋^6` coincides identically with the
classical five-runner spectrum `S_1(𝕋^5)`:
`S_2(𝕋^6) ∩ (3 / 10, 1 / 2] = S_1(𝕋^5) ∩ (3 / 10, 1 / 2]`. -/
def sixTorusSpectrumStabilizationAboveThreeTenths : Prop :=
  lonelyRunnerSpectrum 2 6 ∩ Set.Ioc (3 / 10) (1 / 2) =
    lonelyRunnerSpectrum 1 5 ∩ Set.Ioc (3 / 10) (1 / 2)

/-- **Theorem 6 (Full `n ≥ 5` Top-Band Dimension-Stabilization of Codimension-Four Lonely Runner
Spectra Above `3 / 10`)**:
combining Theorem 5 (`n = 6`) with Theorem 3 (`n ≥ 6`, and the tautological `n = 5` base identity),
across all dimensions `n ≥ 5` the codimension-`4` Lonely Runner spectrum stabilizes to the
classical five-runner spectrum `S_1(𝕋^5)` on `(3 / 10, 1 / 2]`:
`∀ n ≥ 5, S_{n - 4}(𝕋^n) ∩ (3 / 10, 1 / 2] = S_1(𝕋^5) ∩ (3 / 10, 1 / 2]`. -/
def fullCodimensionFourTopBandStabilization : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    lonelyRunnerSpectrum (n - 4) n ∩ Set.Ioc (3 / 10) (1 / 2) =
      lonelyRunnerSpectrum 1 5 ∩ Set.Ioc (3 / 10) (1 / 2)

end TruthMines.Results.LonelyRunnerCodimensionFour.Claim
