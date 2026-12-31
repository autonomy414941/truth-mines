# Fifteen-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number (`TruthMines.Results.UnitDistanceDensity15D`)

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proof of a strict upper-bound improvement on the maximum centered-cube upper density $m_1(\mathbb{R}^{15})$ of Lebesgue-measurable unit-distance-avoiding subsets of $\mathbb{R}^{15}$, together with the corresponding measurable chromatic number lower bound $\chi_m(\mathbb{R}^{15}) \ge 24716$:

$$m_1(\mathbb{R}^{15}) \le \frac{2023}{50000000} = 0.00004046 < \frac{1}{24715} \approx 0.000040461258, \qquad \chi_m(\mathbb{R}^{15}) \ge 24716.$$

## Comparison with Published Benchmarks in Dimension $15$

| Reference | Upper bound on $m_1(\mathbb{R}^{15})$ | Lower bound on $\chi_m(\mathbb{R}^{15})$ | Method / Verification |
| :--- | :--- | :--- | :--- |
| Bachoc–Passuello–Thiery (2015, `arXiv:1401.6140`, Table 1) | $0.00242258$ | $\ge 413$ | Spherical-average SDP + $K_3$ constraints |
| James Davies (Oct 8, 2026, `arXiv:2610.12301`, Table 1) | $\frac{42750273}{10^{12}} = 0.000042750273$ | $\chi(\mathbb{R}^{15}) = \chi_m(\mathbb{R}^{15}) \ge 23392$ | Rational Cayley obstruction + LP |
| Carson Crocker (Oct 18, 2026, Zenodo `10.5281/zenodo.23452776`, Table 2) | $\frac{407397247}{10^{13}} = 0.0000407397247$ | $\ge 24547$ | Unformalized C/Arb ball-arithmetic LP (radial rungs + symmetric midpoint cuts) |
| **This formalization (`TruthMines.Results.UnitDistanceDensity15D`)** | **$\frac{2023}{50000000} = 0.00004046$** | **$\ge 24716$** | **Six-rung odd spherical scale-derivative ladder $(\Omega_{15}, \Omega_{13}, \Omega_{11}, \Omega_9, \Omega_7, \Omega_5, \Omega_3)$ + 9 asymmetric dyadic collinear hypermetric cuts across 22 rational radii, pure-kernel Lean 4 (`decide +kernel`)** |

*(Lower bound reference: placing open balls of radius $1/2$ at the centers of the 15D laminated lattice sphere packing $\Lambda_{15}$ of packing density $\Delta_{15}(\Lambda_{15}) = 8\sqrt{2}\,\pi^7 / 2027025 \approx 0.0168576$ gives $m_1(\mathbb{R}^{15}) \ge 2^{-15}\Delta_{15}(\Lambda_{15}) = \frac{\sqrt{2}\,\pi^7}{8302694400} \approx 5.14452 \times 10^{-7}$.)*

## Mathematical Architecture

1. **Thickened Unit-Gap Torus Periodization (`Statement.lean`, `TruthMines.Core.Geometry.EuclideanPeriodization`)**:
   Specializes the canonical dimension-generic periodization and measurable chromatic framework of `TruthMines.Core.Geometry.EuclideanPeriodization` to $d = 15$, embedding compact unit-distance-avoiding subsets of $[-L/2, L/2]^{15}$ into $(\mathbb{R}/\mathbb{Z})^{15}$ at scale $L + 2$ with uniform shell exclusion $\|h\| \in (1 - \eta, 1 + \eta)$.
2. **Six-Rung Odd-Dimensional Radial-Derivative Ladder & Collinear Hypermetric Dual (`SpectralDual.lean`, `SphericalProfiles.lean`)**:
   Uses `TruthMines.Core.Geometry.SphericalRotationalAverage` and `TruthMines.Core.Geometry.TorusSpectralDual` for the odd-dimensional ultraspherical Fourier profiles
   $$\Omega_d(x) = \frac{1}{\int_0^\pi \sin^{d-2}\theta\,d\theta} \int_0^\pi \cos(x \cos\theta) \sin^{d-2}\theta\,d\theta \qquad (d \in \{3, 5, 7, 9, 11, 13, 15\}),$$
   combining six successive scale-derivative transfers $x\,\Omega_d'(x) = (d - 2)(\Omega_{d-2}(x) - \Omega_d(x))$ across $(\Omega_{15}, \Omega_{13}, \Omega_{11}, \Omega_9, \Omega_7, \Omega_5, \Omega_3)$ with nine asymmetric dyadic collinear $b = (1, -1, 1)$ hypermetric cuts $(i, j)/256 \in \{(1,21), (2,20), (3,20), (4,19), (5,19), (6,18), (8,17), (9,16), (11,15)\}/256$ across $22$ reduced rational radii. Also proves exact trigonometric-polynomial closed forms, alternating power-series Taylor remainders on $[0, 16]$, sensitivity bounds on $[11, \infty)$, and $O(x^{-(d-1)/2})$ asymptotic decay envelopes through $\Omega_{17}$.
3. **Zero-Mathlib Fixed-Point Interval Verifier & Analytic Soundness (`IntervalChecker.lean`, `IntervalSoundness.lean`)**:
   Verifies $1 \le H(0)$, near-origin quadratic positivity on $(0, 1]$, contiguous second-order midpoint Taylor positivity across $[1, 2800]$ (`3,773` adaptive intervals at grid resolution $1 / 65536$) via $2^{60}$-scale positive nested-ratio Horner series on $[0, 11)$ and $2^{37}$-scale closed-form trigonometric evaluation on $[11, \infty)$, and asymptotic tail positivity on $[2800, \infty)$.
4. **Pure-Kernel Certificate & Main Theorems (`CertificateData.lean`, `CertificateBand1.lean`–`CertificateBand8.lean`, `MainBound.lean`, `Questions.lean`)**:
   * `compact_volume_le_2023_div_50000000` : `(volume K).toReal ≤ (2023 / 50000000) * (L + 2) ^ 15`
   * `upperCubeDensity_le_2023_div_50000000` : `upperCubeDensity A ≤ 2023 / 50000000`
   * `unitDistanceSupremeDensity_le_2023_div_50000000` : `unitDistanceSupremeDensity ≤ 2023 / 50000000`
   * `unitDistanceSupremeDensity_lt_one_div_24715` : `unitDistanceSupremeDensity < 1 / 24715`
   * `unitDistanceSupremeDensity_lt_crocker` : `unitDistanceSupremeDensity < 407397247 / 10000000000000`
   * `unitDistanceSupremeDensity_lt_davies` : `unitDistanceSupremeDensity < 42750273 / 1000000000000`
   * `not_exists_measurableUnitDistanceColoring_of_lt_24716` : no measurable $k$-coloring for $k < 24716$
   * `measurableChromaticNumber_ge_24716` : `24716 ≤ measurableChromaticNumber`

## Prior Work & Attribution

- **J. H. Conway and N. J. A. Sloane**, *Laminated lattices*, *Annals of Mathematics* **116** (1982), 593–620: constructs the 15D laminated lattice sphere packing $\Lambda_{15}$ of packing density $\Delta_{15}(\Lambda_{15}) = 8\sqrt{2}\,\pi^7 / 2027025 \approx 0.0168576$, yielding the lower bound $m_1(\mathbb{R}^{15}) \ge 2^{-15}\Delta_{15}(\Lambda_{15}) = \sqrt{2}\,\pi^7 / 8302694400 \approx 5.14452 \times 10^{-7}$.
- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428, [arXiv:0808.1822](https://arxiv.org/abs/0808.1822).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808, [arXiv:1401.6140](https://arxiv.org/abs/1401.6140): $m_1(\mathbb{R}^{15}) \le 0.00242258$, $\chi_m(\mathbb{R}^{15}) \ge 413$.
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558, [arXiv:1804.09099v4](https://arxiv.org/abs/1804.09099v4).
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^{15}) \le \frac{42750273}{1000000000000} = 0.000042750273$, $\chi(\mathbb{R}^{15}) = \chi_m(\mathbb{R}^{15}) \ge 23392$.
- **Carson Crocker**, *Triangle inequalities at small scale improve the density bounds for sets avoiding distance one in $\mathbb{R}^d$*, Zenodo (Oct 18, 2026), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776): unformalized C/Arb numerical certificate giving $m_1(\mathbb{R}^{15}) \le \frac{407397247}{10000000000000} = 0.0000407397247$ and $\chi_m(\mathbb{R}^{15}) \ge 24547$.
