# Ten-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number (`TruthMines.Results.UnitDistanceDensity10D`)

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proof of a strict upper-bound improvement on the maximum centered-cube upper density $m_1(\mathbb{R}^{10})$ of Lebesgue-measurable unit-distance-avoiding subsets of $\mathbb{R}^{10}$, together with the corresponding measurable chromatic number lower bound $\chi_m(\mathbb{R}^{10}) \ge 760$:

$$m_1(\mathbb{R}^{10}) \le \frac{527}{400000} = 0.0013175 < \frac{1}{759} \approx 0.001317523, \qquad \chi_m(\mathbb{R}^{10}) \ge 760.$$

## Comparison with Published Benchmarks in Dimension $10$

| Reference | Upper bound on $m_1(\mathbb{R}^{10})$ | Lower bound on $\chi_m(\mathbb{R}^{10})$ | Method / Verification |
| :--- | :--- | :--- | :--- |
| Larman–Rogers (1972) | Classical configuration bound | $\ge 30$ | Finite configuration counting |
| Bachoc–Passuello–Thiery (2015, `arXiv:1401.6140`) | $0.0121426$ | $\ge 83$ | Spherical-average SDP + $K_3$ constraints |
| James Davies (Oct 8, 2026, `arXiv:2610.12301`) | $0.0013718654$ | $\chi(\mathbb{R}^{10}) = \chi_m(\mathbb{R}^{10}) \ge 729$ | Rational Cayley obstruction + LP |
| Carson Crocker (Oct 18, 2026, Zenodo `10.5281/zenodo.23452776`) | $\frac{6619951203}{5 \times 10^{12}} \approx 0.0013239902$ | $\ge 756$ | Unformalized C/Arb ball-arithmetic LP (4 radial rungs) |
| **This formalization (`TruthMines.Results.UnitDistanceDensity10D`)** | **$\frac{527}{400000} = 0.0013175$** | **$\ge 760$** | **Four-rung Bessel scale-derivative ladder $(\Omega_{10}, \Omega_8, \Omega_6, \Omega_4, J_2)$ + 8 dyadic hypermetric cuts, pure-kernel Lean 4 (`decide +kernel`)** |

*(Lower bound reference: placing open balls of radius $1/2$ at the centers of M. R. Best's 1980 non-lattice binary-code packing $P_{10c}$ of center density $5/128$ gives $m_1(\mathbb{R}^{10}) \ge 2^{-10}\Delta_{10}(P_{10c}) = \frac{\pi^5}{3145728} \approx 0.00009728$.)*

## Mathematical Architecture

1. **Thickened Unit-Gap Torus Periodization (`Statement.lean`, `TruthMines.Core.Geometry.EuclideanPeriodization`)**:
   Instantiates `TruthMines.Core.Geometry.EuclideanPeriodization` at $d = 10$, including the finite proper Borel grid-coloring existence and periodic torus embedding $(\mathbb{R}/\mathbb{Z})^{10}$ at scale $L + 2$ with uniform shell exclusion $\|h\| \in (1 - \eta, 1 + \eta)$.
2. **Ten-Dimensional Spherical Bessel Hierarchy & Rotational Frame (`SphericalProfiles.lean`, `RotationalAverage.lean`)**:
   Defines the smooth entire radial kernel
   $$\Omega_{10}(x) = J_0(x) + \frac{8}{5} J_2(x) + \frac{4}{5} J_4(x) + \frac{8}{35} J_6(x) + \frac{1}{35} J_8(x) = \frac{128}{35\pi} \int_0^\pi \cos(x \cos\theta) \sin^8\theta\,d\theta = \frac{384 J_4(x)}{x^4},$$
   establishes its alternating power series remainder, pure rational quartic decay $|\Omega_{10}(x)| \le 384 / x^4$, exact Bessel recurrence $x^2 \Omega_{10}(x) = 48(\Omega_8(x) - \Omega_6(x))$, global and decaying second-derivative Taylor bounds (including $O(x^{-1/2})$ decay for $J_2''$), and proves $O(10)$ two-plane rotational averaging on `rotDomain` via Householder reflections on $S^9$.
3. **Four-Rung Even-Dimensional Radial-Derivative Ladder & Hypermetric Dual (`SpectralDual.lean`)**:
   Combines torus Parseval autocorrelation with four successive scale-derivative transfers
   $$x\,\Omega_{10}'(x) = 8(\Omega_8 - \Omega_{10}), \quad x\,\Omega_8'(x) = 6(\Omega_6 - \Omega_8), \quad x\,\Omega_6'(x) = 4(\Omega_4 - \Omega_6), \quad x\,\Omega_4'(x) = 2(J_0 - \Omega_4)$$
   and $J_2 = \Omega_4 - J_0$ to annihilate $(\Omega_{10}, \Omega_8, \Omega_6, \Omega_4, J_2)$ simultaneously against eight dyadic three-point rational hypermetric cuts across $14$ rational radii.
4. **Zero-Mathlib Fixed-Point Interval Verifier & Analytic Soundness (`IntervalChecker.lean`, `BesselSeriesSoundness.lean`, `BesselHankelSoundness.lean`, `BesselHankelEvalSoundness.lean`, `BesselHornerSoundness.lean`, `IntervalSoundness.lean`)**:
   Verifies $1 \le H(0)$, near-origin quadratic positivity on $(0, 1]$, contiguous second-order midpoint Taylor positivity across $[1, 4096]$ (`3,427` intervals at grid resolution $1 / 16384$) via $2^{60}$-scale positive nested-ratio Horner series on $[0, 16)$ and $2^{31}$-scale Hankel $M = 3$ + algebraic recurrence evaluation on $[16, \infty)$, and asymptotic tail positivity on $[4096, \infty)$.
5. **Kernel-Checked Certificate & Main Theorems (`CertificateData.lean`, `Certificate*Band.lean`, `MainBound.lean`, `Questions.lean`)**:
   * `unitDistanceSupremeDensity_le_527_div_400000` : `unitDistanceSupremeDensity ≤ 527 / 400000`
   * `unitDistanceSupremeDensity_lt_one_div_759` : `unitDistanceSupremeDensity < 1 / 759`
   * `unitDistanceSupremeDensity_lt_crocker` : `unitDistanceSupremeDensity < 6619951203 / 5000000000000`
   * `unitDistanceSupremeDensity_lt_davies` : `unitDistanceSupremeDensity < 13718654 / 10000000000`
   * `upperCubeDensity_le_527_div_400000` : `upperCubeDensity A ≤ 527 / 400000`
   * `not_exists_measurableUnitDistanceColoring_of_lt_760` : no measurable $k$-coloring for $k < 760$
   * `measurableChromaticNumber_ge_760` : `760 ≤ measurableChromaticNumber`


## Prior Work & Attribution

- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **M. R. Best**, *Binary codes with a minimum distance of four*, *IEEE Transactions on Information Theory* **26** (1980), 738–742: constructs the non-lattice 10D sphere packing $P_{10c}$ of center density $5 / 128$ ($\Delta_{10}(P_{10c}) = \pi^5 / 3072 \approx 0.099615$), yielding the lower bound $m_1(\mathbb{R}^{10}) \ge 2^{-10}\Delta_{10}(P_{10c}) = \pi^5 / 3145728 \approx 0.00009728$.
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428, [arXiv:0808.1822](https://arxiv.org/abs/0808.1822).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808, [arXiv:1401.6140](https://arxiv.org/abs/1401.6140): $m_1(\mathbb{R}^{10}) \le 0.0121426$, $\chi_m(\mathbb{R}^{10}) \ge 83$.
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^{10}) \le \frac{13718654}{10000000000} = 0.0013718654$, $\chi(\mathbb{R}^{10}) = \chi_m(\mathbb{R}^{10}) \ge 729$.
- **Carson Crocker**, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, Zenodo (Oct 18, 2026), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776): unformalized C/Arb numerical certificate (`cert_R10.json`) giving $m_1(\mathbb{R}^{10}) \le \frac{6619951203}{5000000000000} = 0.0013239902406$ and $\chi_m(\mathbb{R}^{10}) \ge 756$.
