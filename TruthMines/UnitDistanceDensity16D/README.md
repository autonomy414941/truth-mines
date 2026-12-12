# Sixteen-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number (`TruthMines.UnitDistanceDensity16D`)

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proof of a strict upper-bound improvement on the maximum centered-cube upper density $m_1(\mathbb{R}^{16})$ of Lebesgue-measurable unit-distance-avoiding subsets of $\mathbb{R}^{16}$ (the Barnes–Wall lattice dimension $d = 16$), together with the corresponding measurable chromatic number lower bound $\chi_m(\mathbb{R}^{16}) \ge 45046$:

$$m_1(\mathbb{R}^{16}) \le \frac{111}{5000000} = 0.0000222 < \frac{1}{45045} \approx 0.000022200022, \qquad \chi_m(\mathbb{R}^{16}) \ge 45046.$$

## Comparison with Published Benchmarks in Dimension $16$

| Reference | Upper bound on $m_1(\mathbb{R}^{16})$ | Lower bound on $\chi_m(\mathbb{R}^{16})$ | Method / Verification |
| :--- | :--- | :--- | :--- |
| Larman–Rogers (1972) / Frankl–Wilson (1981) | Explicit finite configurations | $\chi(\mathbb{R}^{16}) \ge 137$ | Finite intersection-avoiding hypergraph |
| James Davies (Oct 8, 2026, `arXiv:2610.12301`) | $0.000024066521$ | $\chi(\mathbb{R}^{16}) = \chi_m(\mathbb{R}^{16}) \ge 41552$ | Rational Cayley obstruction + LP |
| Carson Crocker (Oct 18, 2026, Zenodo `10.5281/zenodo.23452776`, Section 4) | $\frac{223081451}{10^{13}} = 0.0000223081451$ | $\ge 44827$ | Unformalized Arb ball-arithmetic LP (`cert_R16.json`, 3 symmetric midpoint cuts; checker C not run to completion) |
| **This formalization (`TruthMines.UnitDistanceDensity16D`)** | **$\frac{111}{5000000} = 0.0000222$** | **$\ge 45046$** | **Seven-rung Bessel scale-derivative ladder $(\Omega_{16}, \Omega_{14}, \Omega_{12}, \Omega_{10}, \Omega_8, \Omega_6, \Omega_4, J_2)$ + 3 asymmetric/symmetric dyadic hypermetric cuts across 9 rational radii, pure-kernel Lean 4 (`decide +kernel`)** |

*(Lower bound reference: placing open balls of radius $1/2$ at the centers of the 16D Barnes–Wall lattice sphere packing $\Lambda_{16}$ of packing density $\Delta_{16}(\Lambda_{16}) = \pi^8 / (16 \cdot 8!) = \pi^8 / 645120 \approx 0.0147082$ gives $m_1(\mathbb{R}^{16}) \ge 2^{-16}\Delta_{16}(\Lambda_{16}) = \frac{\pi^8}{42278584320} \approx 2.24429 \times 10^{-7}$.)*

## Mathematical Architecture

1. **Thickened Unit-Gap Torus Periodization (`Defs.lean`, `Periodization.lean`)**:
   Instantiates `TruthMines.Core.EuclideanPeriodization` at $d = 16$, including the explicit $10^{16}$-color proper Borel grid coloring (`boxColorCoord 5`) and periodic torus embedding $(\mathbb{R}/\mathbb{Z})^{16}$ at scale $L + 2$ with uniform shell exclusion $\|h\| \in (1 - \eta, 1 + \eta)$.
2. **Sixteen-Dimensional Spherical Bessel Hierarchy & Rotational Frame (`SphericalProfiles.lean`, `SphericalTwelveProfile.lean`, `SphericalFourteenProfile.lean`, `SphericalSixteenProfile.lean`, `RotationalAverage.lean`)**:
   Defines the smooth entire radial kernel
   $$\Omega_{16}(x) = J_0(x) + \frac{7}{4} J_2(x) + \frac{7}{6} J_4(x) + \frac{7}{12} J_6(x) + \frac{7}{33} J_8(x) + \frac{7}{132} J_{10}(x) + \frac{7}{858} J_{12}(x) + \frac{1}{1716} J_{14}(x) = \frac{2048}{429\pi} \int_0^\pi \cos(x \cos\theta) \sin^{14}\theta\,d\theta = \frac{645120 J_7(x)}{x^7},$$
   establishes its alternating power series remainder, pure rational septic decay $|\Omega_{16}(x)| \le 645120 / x^7$, exact Bessel recurrence $x^2 \Omega_{16}(x) = 168(\Omega_{14}(x) - \Omega_{12}(x))$, global and $[16, \infty)$ decaying second-derivative Taylor bounds ($|\Omega_{16}''(x)| \le 1/2$ globally and $|\Omega_{16}''(x)| \le 4 / x^2$ on $[16, \infty)$), and proves $O(16)$ two-plane rotational averaging on `rotDomain` via Householder reflections on $S^{15}$.
3. **Seven-Rung Even-Dimensional Radial-Derivative Ladder & Asymmetric Hypermetric Dual (`SpectralDual.lean`)**:
   Combines torus Parseval autocorrelation with seven successive scale-derivative transfers
   $$x\,\Omega_{16}' = 14(\Omega_{14} - \Omega_{16}), \; x\,\Omega_{14}' = 12(\Omega_{12} - \Omega_{14}), \; x\,\Omega_{12}' = 10(\Omega_{10} - \Omega_{12}), \; x\,\Omega_{10}' = 8(\Omega_8 - \Omega_{10}), \; x\,\Omega_8' = 6(\Omega_6 - \Omega_8), \; x\,\Omega_6' = 4(\Omega_4 - \Omega_6), \; x\,\Omega_4' = 2(J_0 - \Omega_4)$$
   and $J_2 = \Omega_4 - J_0$ to annihilate $(\Omega_{16}, \Omega_{14}, \Omega_{12}, \Omega_{10}, \Omega_8, \Omega_6, \Omega_4, J_2)$ simultaneously against three dyadic three-point rational hypermetric cuts across $9$ rational radii.
4. **Zero-Mathlib Fixed-Point Interval Verifier & Analytic Soundness (`IntervalChecker.lean`, `BesselSeriesSoundness.lean`, `BesselHankelSoundness.lean`, `BesselHankelEvalSoundness.lean`, `BesselHornerSoundness.lean`, `IntervalSoundness.lean`)**:
   Verifies $1 \le H(0)$, near-origin quadratic positivity on $(0, 1]$, contiguous second-order midpoint Taylor positivity across $[1, 1296]$ (`7,851` intervals at grid resolution $1 / 16384$) via $2^{60}$-scale positive nested-ratio Horner series on $[0, 16)$ and $2^{31}$-scale Hankel $M = 3$ + algebraic recurrence evaluation on $[16, \infty)$, and asymptotic tail positivity on $[1296, \infty)$.
5. **Kernel-Checked Certificate & Main Theorems (`CertificateData.lean`, `Certificate*Band.lean`, `MainBound.lean`, `Questions.lean`)**:
   * `unitDistanceSupremeDensity_le_111_div_5000000` : `unitDistanceSupremeDensity ≤ 111 / 5000000`
   * `unitDistanceSupremeDensity_lt_one_div_45045` : `unitDistanceSupremeDensity < 1 / 45045`
   * `unitDistanceSupremeDensity_lt_crocker` : `unitDistanceSupremeDensity < 223081451 / 10000000000000`
   * `unitDistanceSupremeDensity_lt_davies` : `unitDistanceSupremeDensity < 24066521 / 1000000000000`
   * `upperCubeDensity_le_111_div_5000000` : `upperCubeDensity A ≤ 111 / 5000000`
   * `not_exists_measurableUnitDistanceColoring_of_lt_45046` : no measurable $k$-coloring for $k < 45046$
   * `measurableChromaticNumber_ge_45046` : `45046 ≤ measurableChromaticNumber`

## Prior Work & Attribution

- **E. S. Barnes and G. E. Wall**, *Some extreme forms defined in terms of Abelian groups*, *Journal of the Australian Mathematical Society* **1** (1959), 47–63; **J. H. Conway and N. J. A. Sloane**, *Laminated lattices*, *Annals of Mathematics* **116** (1982), 593–620: constructs the 16D Barnes–Wall lattice sphere packing $\Lambda_{16}$ of packing density $\Delta_{16}(\Lambda_{16}) = \pi^8 / 645120 \approx 0.0147082$, yielding the lower bound $m_1(\mathbb{R}^{16}) \ge 2^{-16}\Delta_{16}(\Lambda_{16}) = \pi^8 / 42278584320 \approx 2.24429 \times 10^{-7}$.
- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428, [arXiv:0808.1822](https://arxiv.org/abs/0808.1822).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808, [arXiv:1401.6140](https://arxiv.org/abs/1401.6140).
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^{16}) \le \frac{24066521}{1000000000000} = 0.000024066521$, $\chi(\mathbb{R}^{16}) = \chi_m(\mathbb{R}^{16}) \ge 41552$.
- **Carson Crocker**, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, Zenodo (Oct 18, 2026), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776): unformalized Arb numerical certificate (`cert_R16.json`, Section 4) giving $m_1(\mathbb{R}^{16}) \le \frac{223081451}{10000000000000} = 0.0000223081451$ and $\chi_m(\mathbb{R}^{16}) \ge 44827$.
