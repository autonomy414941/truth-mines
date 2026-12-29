module

public import TruthMines.Results.LonelyRunnerCodimensionFour.SixTorusClassification

set_option autoImplicit false

/-!
# Codimension-Four Lonely Runner Subtorus Spectra and Open Questions

Kernel-checked summary theorems and open frontier conjectures on codimension-four Lonely Runner
subtorus spectra `S_{n - 4}(𝕋^n)` (`lonelyRunnerSpectrum (n - 4) n`, Giri & Kravitz,
*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Theorems 1.3–1.4, Conjecture 1.5 &
Problem 1.6; Trakulthongchai, `arXiv:2611.38398v1`, Conjecture 1.1; Yi, Gill, Kim & Bu,
`arXiv:2610.40694v3`, Supplement A Theorem A4.1; Bonfioli, `doi:10.5281/zenodo.24357912`,
Theorem 1 & Section 8 Conjecture 19):

* `CodimensionFourNoFreeCoordFifthThreshold` (settled): for every `n ≥ 7` and every proper
  `(n - 4)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` without a free coordinate
  (`¬ HasFreeCoordinate U`), `1 / 5 ≤ subtorusMaxLoneliness U` and
  `subtorusCenterDist U ≤ 3 / 10`. This closes the gap `2 / 11 ≤ ML(U) < 1 / 5`
  (`3 / 10 < D(U) ≤ 7 / 22`) at `n = 7` left open by Supplement A Theorem A4.1 of Yi, Gill,
  Kim & Bu (`arXiv:2610.40694v3`) and establishes the sharp `1 / 5` bound unconditionally across
  all dimensions `n ≥ 7`.
* `CodimensionFourFifthThresholdTwoSidedSharpness` (settled): two-sided sharpness certificates
  for both the threshold `1 / 5` (attained for every `n ≥ 7` by
  `T_{(1, 2, 3, 4)} × H_{(1, …, 1)}`) and the dimension cutoff `n ≥ 7` (violated at `n = 6` by the
  `2`-dimensional `G_2` root subtorus `g2Subtorus ⊆ (ℝ/ℤ)^6` with `ML = 1 / 6 < 1 / 5` and
  `D = 1 / 3 > 3 / 10`).
* `CodimensionFourSpectrumStabilizationAboveThreeTenths` (settled): unconditional `n ≥ 6`
  dimension-stabilization of the codimension-`4` Lonely Runner spectrum across the discrete top
  band `(3 / 10, 1 / 2]` above the codimension-`3` accumulation ceiling `3 / 10`
  (`codim_le_three_loneliness_ge_fifth`):
  `∀ n ≥ 6, S_{n - 4}(𝕋^n) ∩ (3 / 10, 1 / 2] = S_2(𝕋^6) ∩ (3 / 10, 1 / 2]`.
* `SixTorusNoFreeCoordBelowFifthClassification` (settled): complete classification of proper
  no-free-coordinate `2`-dimensional connected subtori `U ⊆ (ℝ/ℤ)^6` with
  `subtorusMaxLoneliness U < 1 / 5` as signed coordinate permutations of `g2Subtorus`
  (`ML = 1 / 6`, `D = 1 / 3 ∈ S_1(𝕋^5)`), settling the corrected subtorus (`GL_2(ℚ)`) formulation
  of Bonfioli's Section 8 conjecture (`doi:10.5281/zenodo.24357912`, Section 8 Conjecture 19 /
  `conj:gap`, where literal unsaturated `GL_2(ℤ)` list-equivalence fails on scaled lists such as
  `2 · F_{G_2}`) at `n = 6` and closing the `[2 / 11, 1 / 5)` gap (`3 / 10 < D ≤ 7 / 22`) on `𝕋^6`
  left open by Yi, Gill, Kim & Bu (`arXiv:2610.40694v3`, Supplement A Theorem A4.1).
* `SixTorusSpectrumStabilizationAboveThreeTenths` & `FullCodimensionFourTopBandStabilization`
  (settled): `S_2(𝕋^6) ∩ (3 / 10, 1 / 2] = S_1(𝕋^5) ∩ (3 / 10, 1 / 2]`, which combined with the
  `n ≥ 6` theorem `CodimensionFourSpectrumStabilizationAboveThreeTenths` (and the tautological
  `n = 5` base identity) yields `∀ n ≥ 5, S_{n - 4}(𝕋^n) ∩ (3 / 10, 1 / 2] = S_1(𝕋^5) ∩ (3 / 10, 1 / 2]`,
  settling Giri & Kravitz Problem 1.6 and Trakulthongchai Conjecture 1.1 in codimension `4` across
  the top band `(3 / 10, 1 / 2]`.
* `CodimensionFourSubtorusSpectrumConjecture` (open on `[0, 3 / 10]`): Giri & Kravitz Problem 1.6 /
  Trakulthongchai Conjecture 1.1 at codimension `4` (`∀ n ≥ 5, S_{n - 4}(𝕋^n) = S_1(𝕋^5)`).
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionFour

open TruthMines.LonelyRunnerCodimensionThree

/-- **Theorem 1 (Sharp Codimension-Four No-Free-Coordinate Loneliness Threshold)**:
for every `n ≥ 7` and every proper `(n - 4)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` without
a free coordinate (`¬ HasFreeCoordinate U`), `1 / 5 ≤ subtorusMaxLoneliness U` and
`subtorusCenterDist U ≤ 3 / 10`. -/
def CodimensionFourNoFreeCoordFifthThreshold : Prop :=
  ∀ n : ℕ, 7 ≤ n → ∀ U : Set (Fin n → ℝ),
    IsSubtorusOfDim (n - 4) n U → IsProperSubtorus U → ¬ HasFreeCoordinate U →
      1 / 5 ≤ subtorusMaxLoneliness U ∧ subtorusCenterDist U ≤ 3 / 10

theorem codimensionFourNoFreeCoordFifthThreshold_proved :
    CodimensionFourNoFreeCoordFifthThreshold :=
  fun _ hn7 _ hU hprop hnofree ↦
    no_free_coord_codim_four_loneliness_ge_fifth hn7 hU hprop hnofree

/-- **Theorem 2 (Two-Sided Sharpness Certificates for `1 / 5` and `n ≥ 7`, Including the `G_2`
Root Subtorus on `𝕋^6`)**:
1. For every `n ≥ 7`, there exists a proper `(n - 4)`-dimensional connected subtorus
   `U ⊆ (ℝ/ℤ)^n` without a free coordinate achieving `subtorusMaxLoneliness U = 1 / 5` and
   `subtorusCenterDist U = 3 / 10`.
2. At `n = 6`, there exists a proper `2`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^6` without a
   free coordinate (`g2Subtorus`) satisfying `subtorusMaxLoneliness U = 1 / 6` (`< 1 / 5`) and
   `subtorusCenterDist U = 1 / 3` (`> 3 / 10`). -/
def CodimensionFourFifthThresholdTwoSidedSharpness : Prop :=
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

theorem codimensionFourFifthThresholdTwoSidedSharpness_proved :
    CodimensionFourFifthThresholdTwoSidedSharpness :=
  ⟨exists_no_free_coord_codim_four_eq_fifth,
   no_free_coord_six_subtorus_eq_one_sixth⟩

/-- **Theorem 3 (Unconditional `n ≥ 6` Dimension-Stabilization of Codimension-Four Lonely Runner
Spectra Above `3 / 10`)**:
every proper `(n - 4)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 7`) with
`3 / 10 < subtorusCenterDist U` necessarily has a free coordinate (`HasFreeCoordinate U`), and
across all dimensions `n ≥ 6`,
`S_{n - 4}(𝕋^n) ∩ (3 / 10, 1 / 2] = S_2(𝕋^6) ∩ (3 / 10, 1 / 2]`. -/
def CodimensionFourSpectrumStabilizationAboveThreeTenths : Prop :=
  (∀ n : ℕ, 7 ≤ n → ∀ U : Set (Fin n → ℝ),
    IsSubtorusOfDim (n - 4) n U → IsProperSubtorus U → 3 / 10 < subtorusCenterDist U →
      HasFreeCoordinate U) ∧
  (∀ n : ℕ, 6 ≤ n →
    lonelyRunnerSpectrum (n - 4) n ∩ Set.Ioc (3 / 10) (1 / 2) =
      lonelyRunnerSpectrum 2 6 ∩ Set.Ioc (3 / 10) (1 / 2))

theorem codimensionFourSpectrumStabilizationAboveThreeTenths_proved :
    CodimensionFourSpectrumStabilizationAboveThreeTenths :=
  ⟨fun _ hn7 _ hU hprop hgt ↦
    codim_four_hasFreeCoordinate_of_centerDist_gt_three_tenths hn7 hU hprop hgt,
   codim_four_spectrum_stabilizes_above_three_tenths⟩

/-- **Theorem 4 (Complete Classification of `2`-Dimensional Subtori of `𝕋^6` Below `1 / 5`,
Settling the Corrected Subtorus Formulation of V. Bonfioli's Section 8 Conjecture at `n = 6` and
Closing the `[2 / 11, 1 / 5)` Gap of Yi, Gill, Kim & Bu on `𝕋^6`)**:
every proper `2`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^6` without a free coordinate satisfying
`subtorusMaxLoneliness U < 1 / 5` is a signed coordinate permutation of `g2Subtorus`, and hence
satisfies `subtorusMaxLoneliness U = 1 / 6` and `subtorusCenterDist U = 1 / 3 ∈ S_1(𝕋^5)`. -/
def SixTorusNoFreeCoordBelowFifthClassification : Prop :=
  ∀ U : Set (Fin 6 → ℝ),
    IsSubtorusOfDim 2 6 U → IsProperSubtorus U → ¬ HasFreeCoordinate U →
      subtorusMaxLoneliness U < 1 / 5 →
        IsSignedCoordPerm U g2Subtorus ∧
        subtorusMaxLoneliness U = 1 / 6 ∧
        subtorusCenterDist U = 1 / 3 ∧
        subtorusCenterDist U ∈ lonelyRunnerSpectrum 1 5

theorem sixTorusNoFreeCoordBelowFifthClassification_proved :
    SixTorusNoFreeCoordBelowFifthClassification :=
  fun _ hdim hprop hnofree hlt ↦
    six_torus_no_free_coord_below_fifth_eq_g2 hdim hprop hnofree hlt

/-- **Theorem 5 (`n = 6` to `n = 5` Top-Band Spectrum Stabilization Above `3 / 10`)**:
on `(3 / 10, 1 / 2]`, the `2`-dimensional subtorus spectrum of `𝕋^6` coincides identically with the
classical five-runner spectrum `S_1(𝕋^5)`:
`S_2(𝕋^6) ∩ (3 / 10, 1 / 2] = S_1(𝕋^5) ∩ (3 / 10, 1 / 2]`. -/
def SixTorusSpectrumStabilizationAboveThreeTenths : Prop :=
  lonelyRunnerSpectrum 2 6 ∩ Set.Ioc (3 / 10) (1 / 2) =
    lonelyRunnerSpectrum 1 5 ∩ Set.Ioc (3 / 10) (1 / 2)

theorem sixTorusSpectrumStabilizationAboveThreeTenths_proved :
    SixTorusSpectrumStabilizationAboveThreeTenths :=
  six_torus_spectrum_stabilizes_above_three_tenths

/-- **Theorem 6 (Full `n ≥ 5` Top-Band Dimension-Stabilization of Codimension-Four Lonely Runner
Spectra Above `3 / 10`)**:
combining Theorem 5 (`n = 6`) with Theorem 3 (`n ≥ 6`, and the tautological `n = 5` base identity),
across all dimensions `n ≥ 5` the codimension-`4` Lonely Runner spectrum stabilizes to the
classical five-runner spectrum `S_1(𝕋^5)` on `(3 / 10, 1 / 2]`:
`∀ n ≥ 5, S_{n - 4}(𝕋^n) ∩ (3 / 10, 1 / 2] = S_1(𝕋^5) ∩ (3 / 10, 1 / 2]`. -/
def FullCodimensionFourTopBandStabilization : Prop :=
  ∀ n : ℕ, 5 ≤ n →
    lonelyRunnerSpectrum (n - 4) n ∩ Set.Ioc (3 / 10) (1 / 2) =
      lonelyRunnerSpectrum 1 5 ∩ Set.Ioc (3 / 10) (1 / 2)

theorem fullCodimensionFourTopBandStabilization_proved :
    FullCodimensionFourTopBandStabilization :=
  codim_four_spectrum_stabilizes_above_three_tenths_from_five

/-! ### Open Frontier Conjectures -/

/-- **Open Frontier — Codimension-Four Subtorus Spectrum Stabilization Conjecture**
(Giri & Kravitz, *Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, Problem 1.6 at `k = n - 4`;
Trakulthongchai, `arXiv:2611.38398v1`, Conjecture 1.1 at codimension `4`):
does the full codimension-`4` Lonely Runner spectrum `S_{n - 4}(𝕋^n)` equal `S_1(𝕋^5)` for every
`n ≥ 5`? (Theorem 6 completely settles the discrete top band `(3 / 10, 1 / 2]` above the first
accumulation ceiling `3 / 10` across all `n ≥ 5`, leaving `[0, 3 / 10]` open.) -/
def CodimensionFourSubtorusSpectrumConjecture : Prop :=
  ∀ n : ℕ, 5 ≤ n → lonelyRunnerSpectrum (n - 4) n = lonelyRunnerSpectrum 1 5

end TruthMines.LonelyRunnerCodimensionFour
