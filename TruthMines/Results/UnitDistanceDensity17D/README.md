# Seventeen-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number (`TruthMines.Results.UnitDistanceDensity17D`)

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proof of a strict upper-bound improvement on the maximum centered-cube upper density $m_1(\mathbb{R}^{17})$ of Lebesgue-measurable unit-distance-avoiding subsets of $\mathbb{R}^{17}$, together with the corresponding measurable chromatic number lower bound $\chi_m(\mathbb{R}^{17}) \ge 86559$:

$$m_1(\mathbb{R}^{17}) \le \frac{2310589}{200000000000} = 0.000011552945 < \frac{1}{86558} \approx 0.0000115529471568, \qquad \chi_m(\mathbb{R}^{17}) \ge 86559.$$

## Comparison with Published Benchmarks in Dimension $17$

| Reference | Upper bound on $m_1(\mathbb{R}^{17})$ | Lower bound on $\chi_m(\mathbb{R}^{17})$ | Method / Verification |
| :--- | :--- | :--- | :--- |
| Bachoc–Passuello–Thiery (2015, `arXiv:1401.6140`, Table 1) | $0.00110487$ | $\ge 906$ | Spherical-average SDP + $K_3$ constraints |
| James Davies (Oct 8, 2026, `arXiv:2610.12301`, Table 1) | $\frac{11553067}{10^{12}} = 0.000011553067$ | $\chi(\mathbb{R}^{17}) = \chi_m(\mathbb{R}^{17}) \ge 86558$ | Rational Cayley obstruction + LP |
| Carson Crocker (Oct 18, 2026, Zenodo `10.5281/zenodo.23452776`, §5) | $\frac{11553067}{10^{12}} = 0.000011553067$ | $\ge 86558$ | Unformalized C/Arb LP (no improvement over Davies for $d \equiv 1 \pmod 4$) |
| **This formalization (`TruthMines.Results.UnitDistanceDensity17D`)** | **$\frac{2310589}{200000000000} = 0.000011552945$** | **$\ge 86559$** | **Exact non-consecutive $(z_1, z_2, z_3, z_8)$ nine-rung odd spherical scale-derivative ladder $(\Omega_{17}, \Omega_{15}, \Omega_{13}, \Omega_{11}, \Omega_9, \Omega_7, \Omega_5, \Omega_3, \cos)$, pure-kernel Lean 4 (`decide +kernel`)** |

*(Lower bound reference: placing open balls of radius $1/2$ at the centers of the 17D laminated lattice sphere packing $\Lambda_{17}$ of center density $\delta(\Lambda_{17}) = 1/16$ and packing density $\Delta_{17}(\Lambda_{17}) = 32\pi^8 / 34459425 \approx 0.008814925$ gives $m_1(\mathbb{R}^{17}) \ge 2^{-17}\Delta_{17}(\Lambda_{17}) = \frac{\pi^8}{141145804800} \approx 6.725222 \times 10^{-8}$.)*

## Mathematical Architecture

1. **Thickened Unit-Gap Torus Periodization (`Statement.lean`, `TruthMines.Core.Geometry.EuclideanPeriodization`)**:
   Specializes the canonical dimension-generic periodization and measurable chromatic framework of `TruthMines.Core.Geometry.EuclideanPeriodization` to $d = 17$, embedding compact unit-distance-avoiding subsets of $[-L/2, L/2]^{17}$ into $(\mathbb{R}/\mathbb{Z})^{17}$ at scale $L + 2$ with uniform shell exclusion $\|h\| \in (1 - \eta, 1 + \eta)$.
2. **Nine-Rung Odd-Dimensional Radial-Derivative Ladder (`SpectralDual.lean`, `SphericalProfiles.lean`)**:
   Instantiates `TruthMines.Core.Geometry.SphericalRotationalAverage` and `TruthMines.Core.Geometry.TorusSpectralDual` at $d = 17$, propagating thickened-shell vanishing across eight successive radial scale-derivative transfers
   $$x\,\Omega_d'(x) = (d - 2)(\Omega_{d-2}(x) - \Omega_d(x)) \quad (d \in \{17, 15, 13, 11, 9, 7, 5\}), \qquad x\,\Omega_3'(x) = \cos x - \Omega_3(x),$$
   yielding the nine-rung radial dual profile $H_{17}(t) = B + \sum_{m \in \{17,15,13,11,9,7,5,3\}} c_m \Omega_m(t) + c_{\cos}\cos t$. Solving the active contact system at the **non-consecutive** positive root quadruple $(z_1, z_2, z_3, z_8) \approx (12.7908, 16.6410, 20.1825, 36.7145)$ of $\Omega_{19}(z) = 0$ (skipping $z_4, z_5, z_6, z_7$, where $H_{17}(z_j) \ge 3.225 \times 10^{-6} > 0$) achieves $B_{17}^* \approx 1.15529442002 \times 10^{-5} < \frac{1}{86558} \approx 1.15529471568 \times 10^{-5}$, crossing the integer reciprocal threshold $86558$.
3. **Zero-Mathlib `2^{136}`-Scale Second-Order Taylor Verifier & Polynomial Cauchy–Schwarz Tail (`IntervalChecker.lean`, `IntervalSoundness.lean`, `CertificateData.lean`, `MainBound.lean`)**:
   * **Origin & Near-Origin $[0, 1]$**: Certifies $H_{17}(0) \ge 1$ and quadratic positivity $H_{17}(t) \ge 1 - \sum |c_d|/(2d) > 0.534 > 0$ across $[0, 1]$.
   * **Compact Window $[1, 40)$**: Clears $t^{15}$ to form the smooth polynomial-trigonometric numerator $F(t) = W_{\mathrm{DEN}}\, t^{15} H_{17}(t) = B_{\mathrm{num}} t^{15} + A_0(t)\sin t + B_0(t)\cos t$, evaluates $(\sin t_0, \cos t_0)$ via 76-term nested-ratio Horner series at scale $2^{136}$ (with exact dyadic input $w = 2^{38} m^4$ at grid $2^{24}$), and certifies second-order Taylor quadratic positivity across `261` dyadic subintervals covering $[1, 40]$ via `decide +kernel`.
   * **Infinite Tail $[40, \infty)$**: Expands $(B_{\mathrm{num}} t^{15})^2 - A_0(t)^2 - B_0(t)^2$ in $v = t^2 - 1600 \ge 0$ into a degree-15 polynomial with **all $16$ integer coefficients strictly positive**, proving $|A_0(t)\sin t + B_0(t)\cos t| \le B_{\mathrm{num}} t^{15}$ and $H_{17}(t) \ge 0$ for all $t \ge 40$ by pure algebraic Cauchy–Schwarz.
4. **Main Theorems (`Statement.lean`, `MainBound.lean`, `Solution.lean`)**:
   * `compact_volume_le_2310589_div_200000000000` : `(volume K).toReal ≤ (2310589 / 200000000000) * (L + 2) ^ 17`
   * `upperCubeDensity_le_2310589_div_200000000000` : `upperCubeDensity A ≤ 2310589 / 200000000000`
   * `unitDistanceSupremeDensity_le_2310589_div_200000000000` : `unitDistanceSupremeDensity ≤ 2310589 / 200000000000`
   * `unitDistanceSupremeDensity_lt_one_div_86558` : `unitDistanceSupremeDensity < 1 / 86558`
   * `unitDistanceSupremeDensity_lt_davies_crocker` : `unitDistanceSupremeDensity < 11553067 / 1000000000000`
   * `not_exists_measurableUnitDistanceColoring_of_lt_86559` : no measurable $k$-coloring for $k < 86559$
   * `measurableChromaticNumber_ge_86559` : `86559 ≤ measurableChromaticNumber`

## Prior Work & Attribution

- **J. H. Conway and N. J. A. Sloane**, *Laminated lattices*, *Annals of Mathematics* **116** (1982), 593–620: constructs the 17D laminated lattice sphere packing $\Lambda_{17}$ of center density $\delta(\Lambda_{17}) = 1/16$ and packing density $\Delta_{17}(\Lambda_{17}) = 32\pi^8 / 34459425 \approx 0.008814925$, yielding the lower bound $m_1(\mathbb{R}^{17}) \ge 2^{-17}\Delta_{17}(\Lambda_{17}) = \pi^8 / 141145804800 \approx 6.725222 \times 10^{-8}$.
- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428, [arXiv:0808.1822](https://arxiv.org/abs/0808.1822).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808, [arXiv:1401.6140](https://arxiv.org/abs/1401.6140): $m_1(\mathbb{R}^{17}) \le 0.00110487$, $\chi_m(\mathbb{R}^{17}) \ge 906$.
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558, [arXiv:1804.09099v4](https://arxiv.org/abs/1804.09099v4).
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^{17}) \le \frac{11553067}{1000000000000} = 0.000011553067$, $\chi(\mathbb{R}^{17}) = \chi_m(\mathbb{R}^{17}) \ge 86558$.
- **Carson Crocker**, *Triangle inequalities at small scale improve the density bounds for sets avoiding distance one in $\mathbb{R}^d$*, Zenodo (Oct 18, 2026), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776): notes in §5 that for $d \in \{5, 9, 13, 17\}$ no violated hypermetric inequality was found, leaving $m_1(\mathbb{R}^{17}) \le 0.000011553067$ and $\chi_m(\mathbb{R}^{17}) \ge 86558$.
