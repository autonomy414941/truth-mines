# Nineteen-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number (`TruthMines.Results.UnitDistanceDensity19D`)

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proof of a strict upper-bound improvement on the maximum centered-cube upper density $m_1(\mathbb{R}^{19})$ of Lebesgue-measurable unit-distance-avoiding subsets of $\mathbb{R}^{19}$, together with the corresponding measurable chromatic number lower bound $\chi_m(\mathbb{R}^{19}) \ge 358167$:

$$m_1(\mathbb{R}^{19}) \le \frac{349}{125000000} = 0.000002792 < \frac{1}{358166} \approx 0.00000279200147, \qquad \chi_m(\mathbb{R}^{19}) \ge 358167.$$

## Comparison with Published Benchmarks in Dimension $19$

| Reference | Upper bound on $m_1(\mathbb{R}^{19})$ | Lower bound on $\chi_m(\mathbb{R}^{19})$ | Method / Verification |
| :--- | :--- | :--- | :--- |
| Bachoc–Passuello–Thiery (2015, `arXiv:1401.6140`, Table 1) | $0.00074601$ | $\ge 1341$ | Spherical-average SDP + $K_3$ constraints |
| Cherkashin–Kulikov–Raigorodskii (2018, *Discrete Appl. Math.* **243**) | $0.01109392$ (finite subgraph $\alpha$) | $\chi(\mathbb{R}^{19}) \ge 91$ | Explicit finite unit-distance configuration |
| James Davies (Oct 8, 2026, `arXiv:2610.12301`, Table 1) | $\frac{29406514}{10^{13}} = 0.0000029406514$ | $\chi(\mathbb{R}^{19}) = \chi_m(\mathbb{R}^{19}) \ge 340061$ | Rational Cayley obstruction + radial LP |
| Carson Crocker (Oct 18, 2026, Zenodo `10.5281/zenodo.23452776`, §5) | *(no checked certificate)* | — | Unchecked floating-point LP remark (`"no certificate has been checked"`) |
| **This formalization (`TruthMines.Results.UnitDistanceDensity19D`)** | **$\frac{349}{125000000} = 0.000002792$** | **$\ge 358167$** | **Nine-rung odd spherical scale-derivative ladder $(\Omega_{19}, \Omega_{17}, \Omega_{15}, \Omega_{13}, \Omega_{11}, \Omega_9, \Omega_7, \Omega_5, \Omega_3)$ + 8 dyadic collinear hypermetric cuts across 18 rational radii, pure-kernel Lean 4 (`decide +kernel`)** |

*(Lower bound reference: placing open balls of radius $1/2$ at the centers of the 19D laminated lattice sphere packing $\Lambda_{19}$ of packing density $\Delta_{19}(\Lambda_{19}) = 64\sqrt{2}\,\pi^9 / 654729075 \approx 0.00412081$ gives $m_1(\mathbb{R}^{19}) \ge 2^{-19}\Delta_{19}(\Lambda_{19}) = \frac{\sqrt{2}\,\pi^9}{5363540582400} \approx 7.85981 \times 10^{-9}$, and Bierbrauer–Edel's 6-coset non-lattice sphere packing of center density $3^{-9}\cdot 5^{-21/2}\cdot 13^{19/2}$ gives $2^{-19}\Delta_{19} \approx 7.91048 \times 10^{-9}$.)*

## Mathematical Architecture

1. **Thickened Unit-Gap Torus Periodization (`Statement.lean`, `TruthMines.Core.Geometry.EuclideanPeriodization`)**:
   Specializes the canonical dimension-generic periodization and measurable chromatic framework of `TruthMines.Core.Geometry.EuclideanPeriodization` to $d = 19$, embedding compact unit-distance-avoiding subsets of $[-L/2, L/2]^{19}$ into $(\mathbb{R}/\mathbb{Z})^{19}$ at scale $L + 2$ with uniform shell exclusion $\|h\| \in (1 - \eta, 1 + \eta)$.
2. **Nine-Rung Odd-Dimensional Radial-Derivative Ladder & Collinear Hypermetric Dual (`SpectralDual.lean`, `SphericalProfiles.lean`)**:
   Uses `TruthMines.Core.Geometry.SphericalRotationalAverage` and `TruthMines.Core.Geometry.TorusSpectralDual` for the odd-dimensional ultraspherical Fourier profiles
   $$\Omega_d(x) = \frac{1}{\int_0^\pi \sin^{d-2}\theta\,d\theta} \int_0^\pi \cos(x \cos\theta) \sin^{d-2}\theta\,d\theta \qquad (d \in \{3, 5, 7, 9, 11, 13, 15, 17, 19\}),$$
   combining eight successive scale-derivative transfers $x\,\Omega_d'(x) = (d - 2)(\Omega_{d-2}(x) - \Omega_d(x))$ across $(\Omega_{19}, \Omega_{17}, \Omega_{15}, \Omega_{13}, \Omega_{11}, \Omega_9, \Omega_7, \Omega_5, \Omega_3)$ with eight small-scale dyadic collinear $b = (1, -1, 1)$ hypermetric cuts $(i, j)/256 \in \{(1,15), (2,14), (3,14), (4,13), (5,13), (6,12), (9,10), (10,10)\}/256$ across $18$ reduced rational radii. Also proves exact trigonometric-polynomial closed forms, 30-term even/odd Horner power-series decompositions and Taylor remainders on $[0, 11]$, exact four-sign polynomial sensitivity bounds $\le 1/10$ on $[11, \infty)$, and $O(x^{-(d-1)/2})$ asymptotic decay envelopes through $\Omega_{21}$.
3. **Zero-Mathlib Fixed-Point Interval Verifier & Analytic Soundness (`IntervalChecker.lean`, `IntervalSoundness.lean`)**:
   Verifies $1 \le H(0)$, near-origin quadratic positivity on $(0, 1]$, contiguous second-order midpoint Taylor positivity across $[1, 3400]$ (`4,710` adaptive intervals at grid resolution $1 / 65536$) via $2^{60}$-scale positive nested-ratio Horner series on $[0, 11)$ and $2^{37}$-scale closed-form trigonometric evaluation on $[11, \infty)$, and asymptotic tail positivity on $[3400, \infty)$.
4. **Pure-Kernel Certificate & Main Theorems (`CertificateData.lean`, `CertificateBand1.lean`–`CertificateBand8.lean`, `MainBound.lean`, `Questions.lean`)**:
   * `compact_volume_le_349_div_125000000` : `(volume K).toReal ≤ (349 / 125000000) * (L + 2) ^ 19`
   * `upperCubeDensity_le_349_div_125000000` : `upperCubeDensity A ≤ 349 / 125000000`
   * `unitDistanceSupremeDensity_le_349_div_125000000` : `unitDistanceSupremeDensity ≤ 349 / 125000000`
   * `unitDistanceSupremeDensity_lt_one_div_358166` : `unitDistanceSupremeDensity < 1 / 358166`
   * `unitDistanceSupremeDensity_lt_davies` : `unitDistanceSupremeDensity < 29406514 / 10000000000000`
   * `not_exists_measurableUnitDistanceColoring_of_lt_358167` : no measurable $k$-coloring for $k < 358167$
   * `measurableChromaticNumber_ge_358167` : `358167 ≤ measurableChromaticNumber`

## Prior Work & Attribution

- **J. H. Conway and N. J. A. Sloane**, *Laminated lattices*, *Annals of Mathematics* **116** (1982), 593–620: constructs the 19D laminated lattice sphere packing $\Lambda_{19}$ of center density $2^{-7/2}$ and packing density $\Delta_{19}(\Lambda_{19}) = 64\sqrt{2}\,\pi^9 / 654729075 \approx 0.00412081$, yielding $m_1(\mathbb{R}^{19}) \ge 2^{-19}\Delta_{19}(\Lambda_{19}) = \sqrt{2}\,\pi^9 / 5363540582400 \approx 7.85981 \times 10^{-9}$ (slightly refined to $7.91048 \times 10^{-9}$ by J. Bierbrauer and Y. Edel, *Dense sphere packings from new codes*, *J. Algebraic Combin.* **11** (2000), 95–100).
- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428, [arXiv:0808.1822](https://arxiv.org/abs/0808.1822).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808, [arXiv:1401.6140](https://arxiv.org/abs/1401.6140): $m_1(\mathbb{R}^{19}) \le 0.00074601$, $\chi_m(\mathbb{R}^{19}) \ge 1341$.
- **Danila Cherkashin, Anatolii Kulikov, and Andrei Raigorodskii**, *On the chromatic numbers of small-dimensional Euclidean spaces*, *Discrete Applied Mathematics* **243** (2018), 125–131: explicit finite unit-distance subgraph giving $\chi(\mathbb{R}^{19}) \ge 91$.
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558, [arXiv:1804.09099v4](https://arxiv.org/abs/1804.09099v4).
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^{19}) \le \frac{29406514}{10000000000000} = 0.0000029406514$, $\chi(\mathbb{R}^{19}) = \chi_m(\mathbb{R}^{19}) \ge 340061$.
- **Carson Crocker**, *Triangle inequalities at small scale improve the density bounds for sets avoiding distance one in $\mathbb{R}^d$*, Zenodo (Oct 18, 2026), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776): notes in §5 that a floating-point LP solution improves Davies's bound for $d = 19$ without checking or publishing a certificate.
