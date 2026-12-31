# Six-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number (`TruthMines.Results.UnitDistanceDensity6D`)

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proof of a strict upper-bound improvement on the maximum centered-cube upper density $m_1(\mathbb{R}^6)$ of Lebesgue-measurable unit-distance-avoiding subsets of $\mathbb{R}^6$, together with the corresponding measurable chromatic number lower bound $\chi_m(\mathbb{R}^6) \ge 55$:

$$m_1(\mathbb{R}^6) \le \frac{911}{50000} = 0.01822 < \frac{1}{54} \approx 0.0185185, \qquad \chi_m(\mathbb{R}^6) \ge 55.$$

## Comparison with Published Benchmarks in Dimension $6$

| Reference | Upper bound on $m_1(\mathbb{R}^6)$ | Lower bound on $\chi_m(\mathbb{R}^6)$ | Method / Verification |
| :--- | :--- | :--- | :--- |
| Larman–Rogers (1972) / configuration bounds | Classical simplex / cap bounds | $\ge 16$ | Finite configuration counting |
| DeCorte–de Oliveira Filho–Vallentin (2022) | $0.04503250$ | $\ge 23$ | Spherical-average LP + subgraph cuts |
| James Davies (Oct 8, 2026, `arXiv:2610.12301`) | $0.019296807$ | $\chi(\mathbb{R}^6) = \chi_m(\mathbb{R}^6) \ge 52$ | Rational Cayley obstruction + LP |
| Carson Crocker (Oct 18, 2026, Zenodo `10.5281/zenodo.23452776`) | $\frac{185945219961}{10^{13}} \approx 0.018594522$ | $\ge 54$ | Unformalized C/Arb ball-arithmetic LP |
| **This formalization (`TruthMines.Results.UnitDistanceDensity6D`)** | **$\frac{911}{50000} = 0.01822$** | **$\ge 55$** | **2D planar hypermetric cuts + two-rung radial ladder, pure-kernel Lean 4 (`decide +kernel`)** |

*(Lower bound reference: placing open balls of radius $1/2$ at the centers of the $E_6$ root-lattice sphere packing gives $m_1(\mathbb{R}^6) \ge 2^{-6}\Delta_6(E_6) = \frac{\pi^3}{5376\sqrt{3}} \approx 0.0033326$.)*

## Mathematical Architecture

1. **Thickened Unit-Gap Torus Periodization (`Statement.lean`, `TruthMines.Core.Geometry.EuclideanPeriodization`)**:
   Instantiates `TruthMines.Core.Geometry.EuclideanPeriodization` at $d = 6$, embedding any compact unit-distance-avoiding subset $K \subseteq [-L/2, L/2]^6$ into the periodic torus $(\mathbb{R}/\mathbb{Z})^6$ at scale $L + 2$ with uniform shell exclusion $\|h\| \in (1 - \eta, 1 + \eta)$.
2. **Six-Dimensional Spherical Bessel Hierarchy & Rotational Frame (`SphericalProfiles.lean`, `RotationalAverage.lean`)**:
   Defines the smooth entire radial kernel
   $$\Omega_6(x) = J_0(x) + \frac{4}{3} J_2(x) + \frac{1}{3} J_4(x) = \frac{8}{3\pi} \int_0^\pi \cos(x \cos\theta) \sin^4\theta\,d\theta = \frac{8 J_2(x)}{x^2},$$
   establishes its alternating power series remainder, $[4, \infty)$ Pohlke decay $|\Omega_6(x)| \le 8 / (x^2 \sqrt{x})$, $[16, \infty)$ Hankel $M = 3$ WKB enclosure, global and decaying second-derivative Taylor bounds, and proves $O(6)$ two-plane rotational averaging on `rotDomain` via Householder reflections.
3. **Two-Rung Even-Dimensional Radial-Derivative Ladder & Planar Hypermetric Dual (`SpectralDual.lean`)**:
   Combines torus Parseval autocorrelation with two successive scale-derivative transfers
   $$x\,\Omega_6'(x) = 4\big(\Omega_4(x) - \Omega_6(x)\big), \qquad x\,\Omega_4'(x) = -2 J_2(x) = 2\big(J_0(x) - \Omega_4(x)\big)$$
   and the algebraic relation $J_2 = \Omega_4 - J_0$ to annihilate $(\Omega_6, \Omega_4, J_2)$ against any $9$-cut rational planar integer hypermetric combination (`pythT(1, 18, 101/100)` plus eight short dyadic alternating collinear chains across $21$ rational radii).
4. **Zero-Mathlib Fixed-Point Interval Verifier & Analytic Soundness (`IntervalChecker.lean`, `BesselSeriesSoundness.lean`, `BesselHankelSoundness.lean`, `BesselHankelEvalSoundness.lean`, `BesselHornerSoundness.lean`, `IntervalSoundness.lean`)**:
   Verifies $1 \le H(0)$, near-origin quadratic positivity on $(0, 1]$, contiguous second-order midpoint Taylor positivity across $[1, 1024]$ via $2^{60}$-scale positive nested-ratio Horner series on $[0, 16)$ and $2^{31}$-scale Hankel $M = 3$ evaluation on $[16, \infty)$, and asymptotic Pohlke tail positivity on $[1024, \infty)$.
5. **Kernel-Checked Certificate & Main Theorems (`CertificateData.lean`, `Certificate*Band.lean`, `MainBound.lean`, `Questions.lean`)**:
   * `unitDistanceSupremeDensity_le_911_div_50000` : `unitDistanceSupremeDensity ≤ 911 / 50000`
   * `unitDistanceSupremeDensity_lt_one_div_54` : `unitDistanceSupremeDensity < 1 / 54`
   * `unitDistanceSupremeDensity_lt_crocker` : `unitDistanceSupremeDensity < 185945219961 / 10000000000000`
   * `unitDistanceSupremeDensity_lt_davies` : `unitDistanceSupremeDensity < 19296807 / 1000000000`
   * `upperCubeDensity_le_911_div_50000` : `upperCubeDensity A ≤ 911 / 50000`
   * `not_exists_measurableUnitDistanceColoring_of_lt_55` : no measurable $k$-coloring for $k < 55$
   * `measurableChromaticNumber_ge_55` : `55 ≤ measurableChromaticNumber`
