# Fourteen-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number (`TruthMines.UnitDistanceDensity14D`)

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proof of a strict upper-bound improvement on the maximum centered-cube upper density $m_1(\mathbb{R}^{14})$ of Lebesgue-measurable unit-distance-avoiding subsets of $\mathbb{R}^{14}$, together with the corresponding measurable chromatic number lower bound $\chi_m(\mathbb{R}^{14}) \ge 13158$:

$$m_1(\mathbb{R}^{14}) \le \frac{19}{250000} = 0.000076 < \frac{1}{13157} \approx 0.000076005, \qquad \chi_m(\mathbb{R}^{14}) \ge 13158.$$

## Comparison with Published Benchmarks in Dimension $14$

| Reference | Upper bound on $m_1(\mathbb{R}^{14})$ | Lower bound on $\chi_m(\mathbb{R}^{14})$ | Method / Verification |
| :--- | :--- | :--- | :--- |
| Larman–Rogers (1972) / Frankl–Wilson (1981) | Explicit finite configurations | $\chi(\mathbb{R}^{14}) \ge 65$ | Finite intersection-avoiding hypergraph |
| Bachoc–Passuello–Thiery (2015, `arXiv:1401.6140`) | $0.00174212$ | $\ge 575$ | Spherical-average SDP + $K_3$ constraints |
| James Davies (Oct 8, 2026, `arXiv:2610.12301`) | $0.000078820187$ | $\chi(\mathbb{R}^{14}) = \chi_m(\mathbb{R}^{14}) \ge 12688$ | Rational Cayley obstruction + LP |
| Carson Crocker (Oct 18, 2026, Zenodo `10.5281/zenodo.23452776`) | $\frac{190506553}{2.5 \times 10^{12}} = 0.0000762026212$ | $\ge 13123$ | Unformalized C/Arb ball-arithmetic LP (6 radial rungs + 3 symmetric midpoint cuts) |
| **This formalization (`TruthMines.UnitDistanceDensity14D`)** | **$\frac{19}{250000} = 0.000076$** | **$\ge 13158$** | **Six-rung Bessel scale-derivative ladder $(\Omega_{14}, \Omega_{12}, \Omega_{10}, \Omega_8, \Omega_6, \Omega_4, J_2)$ + 3 asymmetric dyadic hypermetric cuts across 8 rational radii, pure-kernel Lean 4 (`decide +kernel`)** |

*(Lower bound reference: placing open balls of radius $1/2$ at the centers of the 14D laminated lattice sphere packing $\Lambda_{14}$ of packing density $\Delta_{14}(\Lambda_{14}) = \pi^7 / (80640\sqrt{3}) \approx 0.0216241$ gives $m_1(\mathbb{R}^{14}) \ge 2^{-14}\Delta_{14}(\Lambda_{14}) = \frac{\pi^7}{1321205760\sqrt{3}} \approx 0.0000013198$.)*

## Mathematical Architecture

1. **Thickened Unit-Gap Torus Periodization (`Defs.lean`, `Periodization.lean`)**:
   Instantiates `TruthMines.Core.EuclideanPeriodization` at $d = 14$, including the explicit $8^{14}$-color proper Borel grid coloring (`boxColorCoord 4`) and periodic torus embedding $(\mathbb{R}/\mathbb{Z})^{14}$ at scale $L + 2$ with uniform shell exclusion $\|h\| \in (1 - \eta, 1 + \eta)$.
2. **Fourteen-Dimensional Spherical Bessel Hierarchy & Rotational Frame (`SphericalProfiles.lean`, `SphericalTwelveProfile.lean`, `SphericalFourteenProfile.lean`, `RotationalAverage.lean`)**:
   Defines the smooth entire radial kernel
   $$\Omega_{14}(x) = J_0(x) + \frac{12}{7} J_2(x) + \frac{15}{14} J_4(x) + \frac{10}{21} J_6(x) + \frac{1}{7} J_8(x) + \frac{2}{77} J_{10}(x) + \frac{1}{462} J_{12}(x) = \frac{1024}{231\pi} \int_0^\pi \cos(x \cos\theta) \sin^{12}\theta\,d\theta = \frac{46080 J_6(x)}{x^6},$$
   establishes its alternating power series remainder, pure rational sextic decay $|\Omega_{14}(x)| \le 46080 / x^6$, exact Bessel recurrence $x^2 \Omega_{14}(x) = 120(\Omega_{12}(x) - \Omega_{10}(x))$, global and $[16, \infty)$ decaying second-derivative Taylor bounds ($|\Omega_{14}''(x)| \le 1/2$ globally and $|\Omega_{14}''(x)| \le 4 / x^2$ on $[16, \infty)$), and proves $O(14)$ two-plane rotational averaging on `rotDomain` via Householder reflections on $S^{13}$.
3. **Six-Rung Even-Dimensional Radial-Derivative Ladder & Asymmetric Hypermetric Dual (`SpectralDual.lean`)**:
   Combines torus Parseval autocorrelation with six successive scale-derivative transfers
   $$x\,\Omega_{14}' = 12(\Omega_{12} - \Omega_{14}), \; x\,\Omega_{12}' = 10(\Omega_{10} - \Omega_{12}), \; x\,\Omega_{10}' = 8(\Omega_8 - \Omega_{10}), \; x\,\Omega_8' = 6(\Omega_6 - \Omega_8), \; x\,\Omega_6' = 4(\Omega_4 - \Omega_6), \; x\,\Omega_4' = 2(J_0 - \Omega_4)$$
   and $J_2 = \Omega_4 - J_0$ to annihilate $(\Omega_{14}, \Omega_{12}, \Omega_{10}, \Omega_8, \Omega_6, \Omega_4, J_2)$ simultaneously against three dyadic three-point rational hypermetric cuts across $8$ rational radii.
4. **Zero-Mathlib Fixed-Point Interval Verifier & Analytic Soundness (`IntervalChecker.lean`, `BesselSeriesSoundness.lean`, `BesselHankelSoundness.lean`, `BesselHankelEvalSoundness.lean`, `BesselHornerSoundness.lean`, `IntervalSoundness.lean`)**:
   Verifies $1 \le H(0)$, near-origin quadratic positivity on $(0, 1]$, contiguous second-order midpoint Taylor positivity across $[1, 3136]$ (`4,939` intervals at grid resolution $1 / 16384$) via $2^{60}$-scale positive nested-ratio Horner series on $[0, 16)$ and $2^{31}$-scale Hankel $M = 3$ + algebraic recurrence evaluation on $[16, \infty)$, and asymptotic tail positivity on $[3136, \infty)$.
5. **Kernel-Checked Certificate & Main Theorems (`CertificateData.lean`, `Certificate*Band.lean`, `MainBound.lean`, `Questions.lean`)**:
   * `unitDistanceSupremeDensity_le_19_div_250000` : `unitDistanceSupremeDensity ≤ 19 / 250000`
   * `unitDistanceSupremeDensity_lt_one_div_13157` : `unitDistanceSupremeDensity < 1 / 13157`
   * `unitDistanceSupremeDensity_lt_crocker` : `unitDistanceSupremeDensity < 190506553 / 2500000000000`
   * `unitDistanceSupremeDensity_lt_davies` : `unitDistanceSupremeDensity < 78820187 / 1000000000000`
   * `upperCubeDensity_le_19_div_250000` : `upperCubeDensity A ≤ 19 / 250000`
   * `not_exists_measurableUnitDistanceColoring_of_lt_13158` : no measurable $k$-coloring for $k < 13158$
   * `measurableChromaticNumber_ge_13158` : `13158 ≤ measurableChromaticNumber`


## Prior Work & Attribution

- **J. H. Conway and N. J. A. Sloane**, *Laminated lattices*, *Annals of Mathematics* **116** (1982), 593–620: constructs the 14D laminated lattice sphere packing $\Lambda_{14}$ of packing density $\Delta_{14}(\Lambda_{14}) = \pi^7 / (80640\sqrt{3}) \approx 0.0216241$, yielding the lower bound $m_1(\mathbb{R}^{14}) \ge 2^{-14}\Delta_{14}(\Lambda_{14}) = \pi^7 / (1321205760\sqrt{3}) \approx 0.0000013198$.
- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428, [arXiv:0808.1822](https://arxiv.org/abs/0808.1822).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808, [arXiv:1401.6140](https://arxiv.org/abs/1401.6140): $m_1(\mathbb{R}^{14}) \le 0.00174212$, $\chi_m(\mathbb{R}^{14}) \ge 575$.
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^{14}) \le \frac{78820187}{1000000000000} = 0.000078820187$, $\chi(\mathbb{R}^{14}) = \chi_m(\mathbb{R}^{14}) \ge 12688$.
- **Carson Crocker**, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, Zenodo (Oct 18, 2026), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776): unformalized C/Arb numerical certificate (`cert_R14.json`) giving $m_1(\mathbb{R}^{14}) \le \frac{190506553}{2500000000000} = 0.0000762026212$ and $\chi_m(\mathbb{R}^{14}) \ge 13123$.
