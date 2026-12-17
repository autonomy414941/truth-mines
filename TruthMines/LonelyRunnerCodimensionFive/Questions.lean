import TruthMines.LonelyRunnerCodimensionFive.CodimensionFiveCollapse

set_option autoImplicit false

/-!
# Codimension-Five Lonely Runner Subtorus Spectra and Open Questions

Kernel-checked summary theorems and open frontier conjectures on codimension-five Lonely Runner
subtorus spectra `S_{n - 5}(𝕋^n)` (`lonelyRunnerSpectrum (n - 5) n`, Giri & Kravitz,
*Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Theorems 1.3–1.4 & Problem 1.6;
Trakulthongchai, `arXiv:2611.38398v1`, Conjecture 1.1; Yi, Gill, Kim & Bu,
`arXiv:2610.40694v3`, Supplement A Theorem A3.1):

* `CodimensionFiveNoFreeCoordSixthThreshold` (settled): for every `n ≥ 8` and every proper
  `(n - 5)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` without a free coordinate
  (`¬ HasFreeCoordinate U`), `1 / 6 ≤ subtorusMaxLoneliness U` and
  `subtorusCenterDist U ≤ 1 / 3`.
* `CodimensionFiveSixthThresholdTwoSidedSharpness` (settled): two-sided sharpness certificates
  for both the loneliness threshold `1 / 6` (attained for every `n ≥ 8` by
  `T_{(1, 2, 3, 4, 5)} × H_{(1, …, 1)}`) and the dimension cutoff `n ≥ 8` (meaning the `1 / 6`
  bound fails at `n = 7`: the `2`-dimensional `6x`-extended `G_2` subtorus
  `g2SixExtSubtorus ⊆ (ℝ/ℤ)^7`—re-verifying in Lean the exceptional `n = 7` plane of Yi, Gill,
  Kim & Bu, `arXiv:2610.40694v3`, Supplement A Theorem A3.1—satisfies `ML = 3 / 19 < 1 / 6`,
  `D = 13 / 38 > 1 / 3`, and `D ∈ S_1(𝕋^6)` via `T_{(1, 2, 3, 4, 5, 18)}`).
* `CodimensionFiveSpectrumStabilizationAboveOneThird` (settled): unconditional `n ≥ 7`
  dimension-stabilization of the codimension-`5` Lonely Runner spectrum across the discrete top
  band `(1 / 3, 1 / 2]` above the codimension-`4` ceiling `1 / 3`
  (`codim_le_four_loneliness_ge_sixth`), settling Giri & Kravitz Problem 1.6 on `(1 / 3, 1 / 2]`
  for all `n ≥ 7`:
  `∀ n ≥ 7, S_{n - 5}(𝕋^n) ∩ (1 / 3, 1 / 2] = S_2(𝕋^7) ∩ (1 / 3, 1 / 2]`.
* `SevenTorusSpectrumStabilizationAboveOneThirdConjecture` (open on `(1 / 3, 17 / 50]`):
  does `S_2(𝕋^7) ∩ (1 / 3, 1 / 2] = S_1(𝕋^6) ∩ (1 / 3, 1 / 2]` hold? (Yi, Gill, Kim & Bu,
  `arXiv:2610.40694v3`, Supplement A Theorem A3.1 establishes the sub-band equality on
  `(17 / 50, 1 / 2]`, i.e., `ML < 4 / 25`, leaving `(1 / 3, 17 / 50]` open.) Together with
  Theorem 3, full equality on `(1 / 3, 1 / 2]` is equivalent to
  `∀ n ≥ 6, S_{n - 5}(𝕋^n) ∩ (1 / 3, 1 / 2] = S_1(𝕋^6) ∩ (1 / 3, 1 / 2]`.
* `CodimensionFiveSubtorusSpectrumConjecture` (open): Giri & Kravitz Problem 1.6 /
  Trakulthongchai Conjecture 1.1 at codimension `5` (`∀ n ≥ 6, S_{n - 5}(𝕋^n) = S_1(𝕋^6)`).
-/

namespace TruthMines.LonelyRunnerCodimensionFive

open TruthMines.LonelyRunnerCodimensionThree

/-- **Theorem 1 (Codimension-Five No-Free-Coordinate `1 / 6` Loneliness Bound for `n ≥ 8`)**:
for every `n ≥ 8` and every proper `(n - 5)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` without
a free coordinate (`¬ HasFreeCoordinate U`), `1 / 6 ≤ subtorusMaxLoneliness U` and
`subtorusCenterDist U ≤ 1 / 3`. -/
def CodimensionFiveNoFreeCoordSixthThreshold : Prop :=
  ∀ n : ℕ, 8 ≤ n → ∀ U : Set (Fin n → ℝ),
    IsSubtorusOfDim (n - 5) n U → IsProperSubtorus U → ¬ HasFreeCoordinate U →
      1 / 6 ≤ subtorusMaxLoneliness U ∧ subtorusCenterDist U ≤ 1 / 3

theorem codimensionFiveNoFreeCoordSixthThreshold_proved :
    CodimensionFiveNoFreeCoordSixthThreshold :=
  fun _ hn8 _ hU hprop hnofree ↦
    no_free_coord_codim_five_loneliness_ge_sixth hn8 hU hprop hnofree

/-- **Theorem 2 (Two-Sided Sharpness Certificates for `1 / 6` and the `n ≥ 8` Dimension Cutoff)**:
1. For every `n ≥ 8`, there exists a proper `(n - 5)`-dimensional connected subtorus
   `U ⊆ (ℝ/ℤ)^n` without a free coordinate achieving `subtorusMaxLoneliness U = 1 / 6` and
   `subtorusCenterDist U = 1 / 3`.
2. At `n = 7`, the `1 / 6` bound fails: there exists a proper `2`-dimensional connected subtorus
   `U ⊆ (ℝ/ℤ)^7` without a free coordinate (`g2SixExtSubtorus`, re-verifying the exceptional plane
   of Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`, Supplement A Theorem A3.1) satisfying
   `subtorusMaxLoneliness U = 3 / 19 < 1 / 6`, `subtorusCenterDist U = 13 / 38 > 1 / 3`, and
   `subtorusCenterDist U ∈ S_1(𝕋^6)`. -/
def CodimensionFiveSixthThresholdTwoSidedSharpness : Prop :=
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
      1 / 3 < subtorusCenterDist U ∧
      subtorusCenterDist U ∈ lonelyRunnerSpectrum 1 6)

theorem codimensionFiveSixthThresholdTwoSidedSharpness_proved :
    CodimensionFiveSixthThresholdTwoSidedSharpness :=
  ⟨exists_no_free_coord_codim_five_eq_sixth,
   no_free_coord_seven_subtorus_lt_sixth⟩

/-- **Theorem 3 (Unconditional `n ≥ 7` Dimension-Stabilization of Codimension-Five Lonely Runner
Spectra Above `1 / 3`, Giri & Kravitz Problem 1.6 on `(1 / 3, 1 / 2]`)**:
every proper `(n - 5)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 8`) with
`1 / 3 < subtorusCenterDist U` necessarily has a free coordinate (`HasFreeCoordinate U`), and
across all dimensions `n ≥ 7`,
`S_{n - 5}(𝕋^n) ∩ (1 / 3, 1 / 2] = S_2(𝕋^7) ∩ (1 / 3, 1 / 2]`. -/
def CodimensionFiveSpectrumStabilizationAboveOneThird : Prop :=
  (∀ n : ℕ, 8 ≤ n → ∀ U : Set (Fin n → ℝ),
    IsSubtorusOfDim (n - 5) n U → IsProperSubtorus U → 1 / 3 < subtorusCenterDist U →
      HasFreeCoordinate U) ∧
  (∀ n : ℕ, 7 ≤ n →
    lonelyRunnerSpectrum (n - 5) n ∩ Set.Ioc (1 / 3) (1 / 2) =
      lonelyRunnerSpectrum 2 7 ∩ Set.Ioc (1 / 3) (1 / 2))

theorem codimensionFiveSpectrumStabilizationAboveOneThird_proved :
    CodimensionFiveSpectrumStabilizationAboveOneThird :=
  ⟨fun _ hn8 _ hU hprop hgt ↦
    codim_five_hasFreeCoordinate_of_centerDist_gt_third hn8 hU hprop hgt,
   codim_five_spectrum_stabilizes_above_third⟩

/-! ### Open Frontier Conjectures -/

/-- **Open Frontier — `n = 7` to `n = 6` Top-Band Spectrum Stabilization Conjecture**
(Giri & Kravitz, *Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, Problem 1.6 at `k = 1, n = 6`
restricted to `(1 / 3, 1 / 2]`; cf. Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`, Supplement A
Theorem A3.1 settling `(17 / 50, 1 / 2]`, i.e., `ML < 4 / 25`, leaving `(1 / 3, 17 / 50]` open):
does `S_2(𝕋^7) ∩ (1 / 3, 1 / 2] = S_1(𝕋^6) ∩ (1 / 3, 1 / 2]` hold? Combined with Theorem 3,
this is equivalent to full `n ≥ 6` top-band stabilization
`∀ n ≥ 6, S_{n - 5}(𝕋^n) ∩ (1 / 3, 1 / 2] = S_1(𝕋^6) ∩ (1 / 3, 1 / 2]`. -/
def SevenTorusSpectrumStabilizationAboveOneThirdConjecture : Prop :=
  lonelyRunnerSpectrum 2 7 ∩ Set.Ioc (1 / 3) (1 / 2) =
    lonelyRunnerSpectrum 1 6 ∩ Set.Ioc (1 / 3) (1 / 2)

/-- **Open Frontier — Codimension-Five Subtorus Spectrum Stabilization Conjecture**
(Giri & Kravitz, *Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, Problem 1.6 at codimension
`5`; Trakulthongchai, `arXiv:2611.38398v1`, Conjecture 1.1):
does `S_{n - 5}(𝕋^n) = S_1(𝕋^6)` hold for all `n ≥ 6`? -/
def CodimensionFiveSubtorusSpectrumConjecture : Prop :=
  ∀ n : ℕ, 6 ≤ n → lonelyRunnerSpectrum (n - 5) n = lonelyRunnerSpectrum 1 6

end TruthMines.LonelyRunnerCodimensionFive
