# Planar Unit-Distance-Avoiding Set Density (`m₁(ℝ²) ≤ 3044 / 12500`)

Pure-kernel Lean 4 formalization (`0` `sorry`, `0` `native_decide`, standard axioms
`{propext, Classical.choice, Quot.sound}` only) proving that every Lebesgue null-measurable
unit-distance-avoiding set `A ⊆ ℝ²` has upper square density at most

`m₁(ℝ²) ≤ 3044 / 12500 = 761 / 3125 = 0.24352`,

strictly improving Sergi Galán's October 11, 2026 published bound
`267758145789 / 1099511627776 ≈ 0.2435246150` (advancing Erdős Problem #232 and the measurable
Hadwiger–Nelson chromatic number problem on `ℝ²`, implying `χ_m(ℝ²) ≥ 5`).

## Module Architecture

- **Analytic & Spectral Dual Core**: `Statement.lean` specializes the planar square density
  and states the result claims. `TruthMines.Core.Geometry.EuclideanPeriodization` supplies the density-to-coloring
  inequality and torus periodization. `Defs.lean` provides the planar coordinate
  identities; `BesselKernels.lean`, `PlanarIsometry.lean` and `SpectralDual.lean`
  furnish the radialized inner-product identity and the `AmbrusBooleanCert` dual bound.
- **Radial Bessel `J₀` Certificate & Soundness** (`ProfileChecker.lean`, `CertificateData.lean`,
  `CertificateOriginResonanceBand.lean`, `CertificateMidOscillationBand.lean`,
  `CertificatePreAsymptoticBand.lean`, `CertificateFarAsymptoticBand.lean`,
  `ProfileSoundness.lean`): Pure-kernel fixed-point Taylor / Hankel asymptotic interval verifier
  establishing `0 ≤ radialExcess2D t` for all `t ≥ 0` (`[0, 4096]` across `3,537` dyadic intervals
  at finest step `1 / 1024` plus `(3 / 2) / √x` envelope domination on `[4096, ∞)`).
- **31-Point `(1/12) ℤ[√3, √11]²` Congruence & 80-Bit SWAR Subset-Zeta Graph Certificate**
  (`GraphChecker.lean`, `IndepPolynomialData.lean`, `CongruenceSmallTuplesData.lean`,
  `CongruenceQuintuplesData.lean`, `CongruenceSextuplesData.lean`,
  `CongruenceLargeTuplesData.lean`, `GraphCertificateCheck.lean`, `GraphSoundness.lean`,
  `IndepZetaSoundness.lean`): Exact biquadratic field geometry of `X₃₁`, `23,863` isometric
  tuple congruences (arities `3..10`), `37,119`-slot band equivalence, and 11-stage 80-bit SWAR
  Boolean Subset-Zeta nonnegativity across all `2,269` top-20 rows (`118,421` independent sets).
- **Top-Level Theorems & Frontier Registry** (`MainBound.lean`, `Questions.lean`):
  `upperSquareDensity_le_3044_div_12500`, `unitDistanceSupremeDensity_le_3044_div_12500`,
  `unitDistanceSupremeDensity_lt_galan_bound`, `measurable_unitDistanceAvoiding_cover_five_le`,
  and settled `unitDistanceDensity2DBound3044Div12500_proved`.
