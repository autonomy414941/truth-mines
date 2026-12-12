# Eighteen-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number (`TruthMines.UnitDistanceDensity18D`)

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proof of a strict upper-bound improvement on the maximum centered-cube upper density $m_1(\mathbb{R}^{18})$ of Lebesgue-measurable unit-distance-avoiding subsets of $\mathbb{R}^{18}$, together with the corresponding measurable chromatic number lower bound $\chi_m(\mathbb{R}^{18}) \ge 181160$:

$$m_1(\mathbb{R}^{18}) \le \frac{69}{12500000} = 0.00000552 < \frac{1}{181159} \approx 0.0000055200128, \qquad \chi_m(\mathbb{R}^{18}) \ge 181160.$$

## Comparison with Published Benchmarks in Dimension $18$

| Reference | Upper bound on $m_1(\mathbb{R}^{18})$ | Lower bound on $\chi_m(\mathbb{R}^{18})$ | Method / Verification |
| :--- | :--- | :--- | :--- |
| Bachoc–Passuello–Thiery (2015, `arXiv:1401.6140`) | $0.00084949$ | $\chi_m(\mathbb{R}^{18}) \ge 1178$ | Spectral Bessel LP without finite-point cuts |
| James Davies (Oct 8, 2026, `arXiv:2610.12301`) | $5.6103486 \times 10^{-6}$ | $\chi(\mathbb{R}^{18}) = \chi_m(\mathbb{R}^{18}) \ge 178243$ | Rational Cayley obstruction + LP |
| Carson Crocker (Oct 18, 2026, Zenodo `10.5281/zenodo.23452776`, Table 2) | $\frac{13866697}{25 \cdot 10^{11}} = 0.0000055466788$ | $\ge 180289$ | Unformalized numerical certificate (`cert_R18.json`, 1 symmetric midpoint cut; heuristic checkers A & B only — rigorous Arb interval checker C not run) |
| **This formalization (`TruthMines.UnitDistanceDensity18D`)** | **$\frac{69}{12500000} = 0.00000552$** | **$\ge 181160$** | **Eight-rung Bessel scale-derivative ladder $(\Omega_{18}, \Omega_{16}, \Omega_{14}, \Omega_{12}, \Omega_{10}, \Omega_8, \Omega_6, \Omega_4, J_2)$ + 3 symmetric/asymmetric dyadic hypermetric cuts across 8 rational radii, $2^{37}$-scale pure-kernel Lean 4 (`decide +kernel`)** |

*(Lower bound reference: placing open balls of radius $1/2$ at the centers of the 18D Conway–Sloane laminated lattice sphere packing $\Lambda_{18}$ of center density $\delta(\Lambda_{18}) = 1 / (8\sqrt{3})$ and packing density $\Delta_{18}(\Lambda_{18}) = \frac{\pi^9}{9! \cdot 8\sqrt{3}} = \frac{\pi^9}{2903040\sqrt{3}} \approx 0.0059283$ gives $m_1(\mathbb{R}^{18}) \ge 2^{-18}\Delta_{18}(\Lambda_{18}) = \frac{\pi^9}{761012879360\sqrt{3}} \approx 2.26146 \times 10^{-8}$.)*

## Mathematical Architecture

1. **Thickened Unit-Gap Torus Periodization (`Defs.lean`, `Periodization.lean`)**:
   Instantiates `TruthMines.Core.EuclideanPeriodization` at $d = 18$, including the explicit $10^{18}$-color proper Borel grid coloring (`boxColorCoord 5`) and periodic torus embedding $(\mathbb{R}/\mathbb{Z})^{18}$ at scale $L + 2$ with uniform shell exclusion $\|h\| \in (1 - \eta, 1 + \eta)$.
2. **Eighteen-Dimensional Spherical Bessel Hierarchy & Rotational Frame (`SphericalProfiles.lean`, `SphericalTwelveProfile.lean`, `SphericalFourteenProfile.lean`, `SphericalSixteenProfile.lean`, `SphericalEighteenProfile.lean`, `RotationalAverage.lean`)**:
   Defines the smooth entire radial kernel
   $$\Omega_{18}(x) = J_0(x) + \frac{16}{9} J_2(x) + \frac{56}{45} J_4(x) + \frac{16}{25} J_6(x) + \frac{14}{55} J_8(x) + \frac{112}{1485} J_{10}(x) + \frac{28}{1755} J_{12}(x) + \frac{16}{7293} J_{14}(x) + \frac{1}{6435} J_{16}(x) = \frac{32768}{6435\pi} \int_0^\pi \cos(x \cos\theta) \sin^{16}\theta\,d\theta = \frac{10321920 J_8(x)}{x^8},$$
   establishes its alternating power series remainder, pure rational octic decay $|\Omega_{18}(x)| \le 10321920 / x^8$, exact Bessel recurrence $x^2 \Omega_{18}(x) = 224(\Omega_{16}(x) - \Omega_{14}(x))$, global and $[16, \infty)$ decaying second-derivative Taylor bounds ($|\Omega_{18}''(x)| \le 1/2$ globally and $|\Omega_{18}''(x)| \le 4 / x^2$ on $[16, \infty)$), and proves $O(18)$ two-plane rotational averaging on `rotDomain` via Householder reflections on $S^{17}$.
3. **Eight-Rung Even-Dimensional Radial-Derivative Ladder & Asymmetric Hypermetric Dual (`SpectralDual.lean`)**:
   Combines torus Parseval autocorrelation with eight successive scale-derivative transfers
   $$x\,\Omega_{18}' = 16(\Omega_{16} - \Omega_{18}), \; x\,\Omega_{16}' = 14(\Omega_{14} - \Omega_{16}), \; x\,\Omega_{14}' = 12(\Omega_{12} - \Omega_{14}), \; x\,\Omega_{12}' = 10(\Omega_{10} - \Omega_{12}), \; x\,\Omega_{10}' = 8(\Omega_8 - \Omega_{10}), \; x\,\Omega_8' = 6(\Omega_6 - \Omega_8), \; x\,\Omega_6' = 4(\Omega_4 - \Omega_6), \; x\,\Omega_4' = 2(J_0 - \Omega_4)$$
   and $J_2 = \Omega_4 - J_0$ to annihilate $(\Omega_{18}, \Omega_{16}, \Omega_{14}, \Omega_{12}, \Omega_{10}, \Omega_8, \Omega_6, \Omega_4, J_2)$ simultaneously against three dyadic three-point rational hypermetric cuts across $8$ rational radii.
4. **Upgraded $2^{37}$-Scale Fixed-Point Interval Verifier & Analytic Soundness (`IntervalChecker.lean`, `BesselSeriesSoundness.lean`, `BesselHankelSoundness.lean`, `BesselHankelEvalSoundness.lean`, `BesselHornerSoundness.lean`, `IntervalSoundness.lean`)**:
   Upgrades fixed-point evaluation precision to `B_EVAL = 2^37 = 64 * B_LO` and dyadic grid resolution to `1 / 65536` (`2^{-16}`), verifying $1 \le H(0)$, near-origin quadratic positivity on $(0, 1]$, contiguous second-order midpoint Taylor positivity across $[1, 2116]$ (`12,385` intervals) via $2^{60}$-scale positive nested-ratio Horner series on $[0, 16)$ and $2^{37}$-scale Hankel $M = 3$ + eight-step algebraic recurrence evaluation on $[16, \infty)$, and asymptotic tail positivity on $[2116, \infty)$.
5. **Kernel-Checked Certificate & Main Theorems (`CertificateData.lean`, `Certificate*Band.lean`, `MainBound.lean`, `Questions.lean`)**:
   * `unitDistanceSupremeDensity_le_69_div_12500000` : `unitDistanceSupremeDensity ≤ 69 / 12500000`
   * `unitDistanceSupremeDensity_lt_one_div_181159` : `unitDistanceSupremeDensity < 1 / 181159`
   * `unitDistanceSupremeDensity_lt_crocker` : `unitDistanceSupremeDensity < 13866697 / 2500000000000`
   * `unitDistanceSupremeDensity_lt_davies` : `unitDistanceSupremeDensity < 56103486 / 10000000000000`
   * `upperCubeDensity_le_69_div_12500000` : `upperCubeDensity A ≤ 69 / 12500000`
   * `not_exists_measurableUnitDistanceColoring_of_lt_181160` : no measurable $k$-coloring for $k < 181160$
   * `measurableChromaticNumber_ge_181160` : `181160 ≤ measurableChromaticNumber`

## Prior Work & Attribution

- **J. H. Conway and N. J. A. Sloane**, *Laminated lattices*, *Annals of Mathematics* **116** (1982), 593–620: constructs the 18D laminated lattice sphere packing $\Lambda_{18}$ of center density $\delta(\Lambda_{18}) = 1 / (8\sqrt{3})$ and packing density $\Delta_{18}(\Lambda_{18}) = \pi^9 / (2903040\sqrt{3}) \approx 0.0059283$, yielding the lower bound $m_1(\mathbb{R}^{18}) \ge 2^{-18}\Delta_{18}(\Lambda_{18}) = \pi^9 / (761012879360\sqrt{3}) \approx 2.26146 \times 10^{-8}$.
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428, [arXiv:0808.1822](https://arxiv.org/abs/0808.1822).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808, [arXiv:1401.6140](https://arxiv.org/abs/1401.6140).
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^{18}) \le 5.6103486 \times 10^{-6}$, $\chi(\mathbb{R}^{18}) = \chi_m(\mathbb{R}^{18}) \ge 178243$.
- **Carson Crocker**, *Triangle inequalities at small scale improve the density bounds for sets avoiding distance one in $\mathbb{R}^d$*, Zenodo (Oct 18, 2026), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776): unformalized numerical certificate (`cert_R18.json`, Table 2; verified by heuristic checkers A & B only) giving $m_1(\mathbb{R}^{18}) \le \frac{13866697}{25 \cdot 10^{11}} = 0.0000055466788$ and $\chi_m(\mathbb{R}^{18}) \ge 180289$.
