module

public import TruthMines.Results.LonelyRunnerCodimensionThree.TopBandStabilization

set_option autoImplicit false

/-!
# Codimension-Three Lonely Runner Subtorus Spectra and Open Questions

Kernel-checked summary theorems and open frontier conjectures on higher-dimensional Lonely Runner
subtorus spectra `S_k(𝕋^n)` (`lonelyRunnerSpectrum k n`, Giri & Kravitz, *Math. Proc. Cambridge
Philos. Soc.* 180(2), 2026, 343–361, Theorems 1.3–1.4, Conjecture 1.5 & Problem 1.6;
Trakulthongchai, `arXiv:2611.38398v1`, Conjecture 1.1; Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`,
Theorem 1.7 / 11.7, Theorem 1.8 / Corollary 12.3, Remark 13.7 & Supplement B Theorem B1.1;
Bonfioli, `doi:10.5281/zenodo.24357912`, Section 7, Conjecture 6):

* `CodimensionThreeNoFreeCoordQuarterThreshold` (settled): for every `n ≥ 6` and every proper
  `(n - 3)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` without a free coordinate
  (`¬ HasFreeCoordinate U`), `1 / 4 ≤ subtorusMaxLoneliness U` and `subtorusCenterDist U ≤ 1 / 4`.
* `CodimensionThreeQuarterThresholdTwoSidedSharpness` (settled): two-sided sharpness certificates
  for both the threshold `1 / 4` (attained for every `n ≥ 6` by `T_{(1, 2, 3)} × H_{(1, …, 1)}`)
  and the dimension cutoff `n ≥ 6` (violated at `n = 5` by
  `U₅ = {(X, Y, X + Y, X + 2Y, 4Y)} ⊆ (ℝ/ℤ)^5` with `ML(U₅) = 2 / 9 < 1 / 4` and
  `D(U₅) = 5 / 18 > 1 / 4`).
* `CodimensionThreeSpectrumStabilizationAboveQuarter` (settled): unconditional `n ≥ 5` dimension
  stabilization `∀ n ≥ 5, S_{n - 3}(𝕋^n) ∩ (1 / 4, 1 / 2] = S_2(𝕋^5) ∩ (1 / 4, 1 / 2]`.
* `FiveTorusSpectrumStabilizationAboveQuarter` & `FullCodimensionThreeTopBandStabilization`
  (settled via `OneShiftedThreeRunners.lean`, `FiveTorusStabilization.lean`, and
  `TopBandStabilization.lean`): complete classification of proper no-free-coordinate
  `2`-dimensional subtori `U ⊆ (ℝ/ℤ)^5` with `ML(U) < 1 / 4` as signed coordinate permutations of
  `b2ExtSubtorus a b` (`(a, b) ∈ ℤ^2 \ {(0, 0)}`, `ML = s(a, b) / (4 s(a, b) + 1) ∈
  {k / (4k + 1) : k ≥ 2}`, settling the subtorus formulation of Bonfioli's Conjecture 6 at
  `n = 5`), yielding
  `S_2(𝕋^5) ∩ (1 / 4, 1 / 2] = S_1(𝕋^4) ∩ (1 / 4, 1 / 2]` and full `n ≥ 4` top-band stabilization
  `∀ n ≥ 4, S_{n - 3}(𝕋^n) ∩ (1 / 4, 1 / 2] = S_1(𝕋^4) ∩ (1 / 4, 1 / 2]`.
* `CodimensionThreeSubtorusSpectrumConjecture` (open on `[0, 1 / 4]`): Giri & Kravitz Problem 1.6 /
  Trakulthongchai Conjecture 1.1 in codimension `3` (`∀ n ≥ 4, S_{n - 3}(𝕋^n) = S_1(𝕋^4)`).
* `GiriKravitzSubtorusCodimensionConjecture` (open): Giri & Kravitz Problem 1.6 /
  Trakulthongchai Conjecture 1.1 for all `1 ≤ k ≤ n` (`S_k(𝕋^n) = S_{k + 1}(𝕋^{n + 1})`).
-/

@[expose] public section

namespace TruthMines.LonelyRunnerCodimensionThree

/-- **Theorem 1 (Sharp Codimension-Three No-Free-Coordinate Loneliness Threshold)**:
for every `n ≥ 6` and every proper `(n - 3)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` without
a free coordinate (`¬ HasFreeCoordinate U`), `1 / 4 ≤ subtorusMaxLoneliness U` and
`subtorusCenterDist U ≤ 1 / 4`. -/
def CodimensionThreeNoFreeCoordQuarterThreshold : Prop :=
  ∀ n : ℕ, 6 ≤ n → ∀ U : Set (Fin n → ℝ),
    IsSubtorusOfDim (n - 3) n U → IsProperSubtorus U → ¬ HasFreeCoordinate U →
      1 / 4 ≤ subtorusMaxLoneliness U ∧ subtorusCenterDist U ≤ 1 / 4

theorem codimensionThreeNoFreeCoordQuarterThreshold_proved :
    CodimensionThreeNoFreeCoordQuarterThreshold :=
  fun _ hn6 _ hU hprop hnofree ↦
    no_free_coord_codim_three_loneliness_ge_quarter hn6 hU hprop hnofree

/-- **Theorem 2 (Two-Sided Sharpness Certificates for `1 / 4` and `n ≥ 6`)**:
1. For every `n ≥ 6`, there exists a proper `(n - 3)`-dimensional connected subtorus
   `U ⊆ (ℝ/ℤ)^n` without a free coordinate achieving `subtorusMaxLoneliness U = 1 / 4` and
   `subtorusCenterDist U = 1 / 4`.
2. At `n = 5`, there exists a proper `2`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^5` without a
   free coordinate satisfying `subtorusMaxLoneliness U = 2 / 9` (`< 1 / 4`) and
   `subtorusCenterDist U = 5 / 18` (`> 1 / 4`). -/
def CodimensionThreeQuarterThresholdTwoSidedSharpness : Prop :=
  (∀ n : ℕ, 6 ≤ n →
    ∃ U : Set (Fin n → ℝ),
      IsSubtorusOfDim (n - 3) n U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 1 / 4 ∧
      subtorusCenterDist U = 1 / 4) ∧
  (∃ U : Set (Fin 5 → ℝ),
      IsSubtorusOfDim 2 5 U ∧
      IsProperSubtorus U ∧
      ¬ HasFreeCoordinate U ∧
      subtorusMaxLoneliness U = 2 / 9 ∧
      subtorusCenterDist U = 5 / 18)

theorem codimensionThreeQuarterThresholdTwoSidedSharpness_proved :
    CodimensionThreeQuarterThresholdTwoSidedSharpness :=
  ⟨exists_no_free_coord_codim_three_eq_quarter,
   no_free_coord_five_subtorus_eq_two_ninths⟩

/-- **Theorem 3 (Unconditional `n ≥ 5` Dimension-Stabilization of Codimension-Three Lonely Runner
Spectra Above `1 / 4`)**:
every proper `(n - 3)`-dimensional connected subtorus `U ⊆ (ℝ/ℤ)^n` (`n ≥ 6`) with
`1 / 4 < subtorusCenterDist U` necessarily has a free coordinate (`HasFreeCoordinate U`), and across
all dimensions `n ≥ 5`, `S_{n - 3}(𝕋^n) ∩ (1 / 4, 1 / 2] = S_2(𝕋^5) ∩ (1 / 4, 1 / 2]`. -/
def CodimensionThreeSpectrumStabilizationAboveQuarter : Prop :=
  (∀ n : ℕ, 6 ≤ n → ∀ U : Set (Fin n → ℝ),
    IsSubtorusOfDim (n - 3) n U → IsProperSubtorus U → 1 / 4 < subtorusCenterDist U →
      HasFreeCoordinate U) ∧
  (∀ n : ℕ, 5 ≤ n →
    lonelyRunnerSpectrum (n - 3) n ∩ Set.Ioc (1 / 4) (1 / 2) =
      lonelyRunnerSpectrum 2 5 ∩ Set.Ioc (1 / 4) (1 / 2))

theorem codimensionThreeSpectrumStabilizationAboveQuarter_proved :
    CodimensionThreeSpectrumStabilizationAboveQuarter :=
  ⟨fun _ hn6 _ hU hprop hgt ↦
    codim_three_hasFreeCoordinate_of_centerDist_gt_quarter hn6 hU hprop hgt,
   codim_three_spectrum_stabilizes_above_quarter⟩

/-- **Theorem 4 (`n = 5` to `n = 4` Top-Band Spectrum Stabilization via Complete `B_2`-Extension
Classification)**:
on `(1 / 4, 1 / 2]`, the `2`-dimensional subtorus spectrum of `𝕋^5` coincides identically with the
classical four-runner spectrum `S_1(𝕋^4)`:
`S_2(𝕋^5) ∩ (1 / 4, 1 / 2] = S_1(𝕋^4) ∩ (1 / 4, 1 / 2]`. -/
def FiveTorusSpectrumStabilizationAboveQuarter : Prop :=
  lonelyRunnerSpectrum 2 5 ∩ Set.Ioc (1 / 4) (1 / 2) =
    lonelyRunnerSpectrum 1 4 ∩ Set.Ioc (1 / 4) (1 / 2)

theorem fiveTorusSpectrumStabilizationAboveQuarter_proved :
    FiveTorusSpectrumStabilizationAboveQuarter :=
  five_subtorus_spectrum_above_quarter_eq_four

/-- **Theorem 5 (Full `n ≥ 4` Top-Band Dimension-Stabilization of Codimension-Three Lonely Runner
Spectra Above `1 / 4`)**:
across **all** dimensions `n ≥ 4`, the codimension-`3` Lonely Runner spectrum stabilizes identically
to the classical four-runner spectrum `S_1(𝕋^4)` on `(1 / 4, 1 / 2]`:
`∀ n ≥ 4, S_{n - 3}(𝕋^n) ∩ (1 / 4, 1 / 2] = S_1(𝕋^4) ∩ (1 / 4, 1 / 2]`. -/
def FullCodimensionThreeTopBandStabilization : Prop :=
  ∀ n : ℕ, 4 ≤ n →
    lonelyRunnerSpectrum (n - 3) n ∩ Set.Ioc (1 / 4) (1 / 2) =
      lonelyRunnerSpectrum 1 4 ∩ Set.Ioc (1 / 4) (1 / 2)

theorem fullCodimensionThreeTopBandStabilization_proved :
    FullCodimensionThreeTopBandStabilization := by
  intro n hn
  exact codim_three_spectrum_stabilizes_above_quarter_from_four (n := n) hn

/-! ### Open Frontier Conjectures -/

/-- **Open Frontier — Codimension-Three Subtorus Spectrum Stabilization Conjecture**
(Giri & Kravitz, *Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, Problem 1.6 at `k = n - 3`;
Trakulthongchai, `arXiv:2611.38398v1`, Conjecture 1.1 at codimension `3`):
does the full codimension-`3` Lonely Runner spectrum `S_{n - 3}(𝕋^n)` equal `S_1(𝕋^4)` for every
`n ≥ 4`? (Theorem 5 completely settles the discrete top band `(1 / 4, 1 / 2]` above the first
accumulation ceiling `1 / 4` across all `n ≥ 4`, leaving `[0, 1 / 4]` open.) -/
def CodimensionThreeSubtorusSpectrumConjecture : Prop :=
  ∀ n : ℕ, 4 ≤ n → lonelyRunnerSpectrum (n - 3) n = lonelyRunnerSpectrum 1 4

/-- **Open Frontier — Giri–Kravitz Subtorus Codimension Conjecture**
(Giri & Kravitz, *Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, Problem 1.6, implying
Conjecture 1.5 `acc(S_1(𝕋^n)) = S_1(𝕋^{n - 1})`; restated as Conjecture 1.1 in Trakulthongchai,
`arXiv:2611.38398v1`, Nov 2026):
for all `1 ≤ k ≤ n`, does `S_k(𝕋^n) = S_{k + 1}(𝕋^{n + 1})` hold, i.e., does the `k`-th order
Lonely Runner spectrum depend only on the codimension `n - k`? -/
def GiriKravitzSubtorusCodimensionConjecture : Prop :=
  ∀ k n : ℕ, 1 ≤ k → k ≤ n →
    lonelyRunnerSpectrum k n = lonelyRunnerSpectrum (k + 1) (n + 1)

end TruthMines.LonelyRunnerCodimensionThree
