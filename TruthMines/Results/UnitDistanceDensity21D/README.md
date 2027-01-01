# Twenty-One-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number (`TruthMines.Results.UnitDistanceDensity21D`)

Pure-kernel Lean 4 (`v4.35.0`, `-DwarningAsError=true`, `0 sorry`, `0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) proof of a strict upper-bound improvement on the maximum centered-cube upper density $m_1(\mathbb{R}^{21})$ of Lebesgue-measurable unit-distance-avoiding subsets of $\mathbb{R}^{21}$, together with the corresponding measurable chromatic number lower bound $\chi_m(\mathbb{R}^{21}) \ge 1485518$:

$$m_1(\mathbb{R}^{21}) \le \frac{33658301}{50000000000000} = 0.00000067316602 < \frac{1}{1485517} \approx 0.0000006731663118, \qquad \chi_m(\mathbb{R}^{21}) \ge 1485518.$$

## Comparison with Published Benchmarks in Dimension $21$

| Reference | Upper bound on $m_1(\mathbb{R}^{21})$ | Lower bound on $\chi_m(\mathbb{R}^{21})$ | Method / Verification |
| :--- | :--- | :--- | :--- |
| Bachoc–Passuello–Thiery (2015, `arXiv:1401.6140`, Table 1) | $0.00031431$ | $\ge 3182$ | Spherical-average SDP + $K_3$ constraints |
| Bogolyubsky–Raigorodskii (2019, *Math. Notes* **105**) | $0.00877193$ (finite subgraph $\alpha$) | $\chi(\mathbb{R}^{21}) \ge 114$ | Finite unit-distance configuration |
| James Davies (Oct 8, 2026, `arXiv:2610.12301`, Table 1) | $\frac{67317355}{10^{14}} = 0.00000067317355$ | $\chi(\mathbb{R}^{21}) = \chi_m(\mathbb{R}^{21}) \ge 1485502$ | Rational Cayley obstruction + radial LP |
| Carson Crocker (Oct 18, 2026, Zenodo `10.5281/zenodo.23452776`, v1) | *(no $d = 21$ certificate)* | — | Lists certificates for $d \in \{6\text{--}8, 10\text{--}12, 14\text{--}16, 18, 20, 22, 23\}$; omits $d = 21$ |
| **This formalization (`TruthMines.Results.UnitDistanceDensity21D`)** | **$\frac{33658301}{50000000000000} = 0.00000067316602$** | **$\ge 1485518$** | **Full 11-rung odd spherical scale-derivative ladder $(\Omega_{21}, \dots, \Omega_3, \cos)$ with rational certificate near $(z_1, z_2, z_3, z_6, z_{13})$ of $\Omega_{23}(z) = 0$, pure-kernel Lean 4 (`decide +kernel`)** |

*(Lower bound reference: placing open balls of radius $1/2$ at the centers of the 21D laminated lattice sphere packing $\Lambda_{21}$ of center density $2^{-5/2}$ and packing density $\Delta_{21}(\Lambda_{21}) = 256\sqrt{2}\,\pi^{10} / 13749310575 \approx 0.002465885$ gives $m_1(\mathbb{R}^{21}) \ge 2^{-21}\Delta_{21}(\Lambda_{21}) = \frac{\sqrt{2}\,\pi^{10}}{112634352230400} \approx 1.175825 \times 10^{-9}$, and Chen–Hu–Li–Wang–Wu's 4-coset antipode packing of center density $2^{-41} \cdot 3^{-23/2} \cdot 43^{21/2}$ gives $2^{-21}\Delta_{21} \approx 1.397051 \times 10^{-9}$.)*

## Mathematical Architecture

1. **Thickened Unit-Gap Torus Periodization (`Statement.lean`, `TruthMines.Core.Geometry.EuclideanPeriodization`)**:
   Specializes the canonical dimension-generic periodization and measurable chromatic framework of `TruthMines.Core.Geometry.EuclideanPeriodization` to $d = 21$, embedding compact unit-distance-avoiding subsets of $[-L/2, L/2]^{21}$ into $(\mathbb{R}/\mathbb{Z})^{21}$ at scale $L + 2$ with uniform shell exclusion $\|h\| \in (1 - \eta, 1 + \eta)$.
2. **Full Eleven-Rung Odd-Dimensional Scale-Derivative Ladder (`SpectralDual.lean`, `SphericalProfiles.lean`)**:
   Uses `TruthMines.Core.Geometry.SphericalRotationalAverage` and `TruthMines.Core.Geometry.TorusSpectralDual` to propagate shell vanishing down the 10-step scale-derivative chain $x\,\Omega_d'(x) = (d - 2)(\Omega_{d-2}(x) - \Omega_d(x))$ across $(\Omega_{21}, \Omega_{19}, \Omega_{17}, \Omega_{15}, \Omega_{13}, \Omega_{11}, \Omega_9, \Omega_7, \Omega_5, \Omega_3, \cos)$ (including the non-decaying $\cos = \Omega_1$ rung via $x\,\Omega_3'(x) = \cos x - \Omega_3(x)$), with rational certificate weights found by numerical LP search near the non-consecutive positive root quintuple $(z_1, z_2, z_3, z_6, z_{13})$ of $\Omega_{23}(z) = 0$ (unverified numerical LP exploration estimates an 11-rung value around $6.731660085 \times 10^{-7}$, indicating little further headroom from this 11-rung ansatz alone, though optimality of the 11-rung LP is not proved in Lean). Clearing $t^{19}$ produces the smooth integer-coefficient trigonometric polynomial numerator $F(t) = W_{\mathrm{DEN}}\,t^{19}\,H_{21}(t) = P_0(t) + A_0(t)\sin t + B_0(t)\cos t$.
3. **Cubic Bernstein `[0, 2]` Check, `2^{200}`-Scale `[2, 60]` Taylor Verifier, and `[60, \infty)` Algebraic Cauchy–Schwarz Tail (`IntervalChecker.lean`, `IntervalSoundness.lean`, `MainBound.lean`)**:
   - On $[0, 2]$, bounds each rung by its 3-term alternating Maclaurin expansion and certifies positivity of the resulting cubic in $y = t^2$ via its homogeneous Bernstein expansion in $(t^2, 4 - t^2)$.
   - On $[2, 60]$, evaluates $(\sin(m / 2^{24}), \cos(m / 2^{24}))$ via 110-term nested-ratio positive Horner series at scale $2^{200}$ with exact dyadic input $w = 2^{102}\,m^4$ and certifies second-order Taylor quadratic positivity across `362` contiguous dyadic intervals (`decide +kernel`).
   - On $[60, \infty)$, proves $(P_0(t))^2 - (A_0(t))^2 - (B_0(t))^2 = \sum_{k=0}^{19} d_k (t^2 - 3600)^k > 0$ with all $20$ integer coefficients $d_k > 0$, closing the infinite tail purely algebraically.
4. **Main Theorems (`Statement.lean`, `CertificateData.lean`, `MainBound.lean`, `Solution.lean`)**:
   * `compact_volume_le_33658301_div_50000000000000` : `(volume K).toReal ≤ (33658301 / 50000000000000) * (L + 2) ^ 21`
   * `upperCubeDensity_le_33658301_div_50000000000000` : `upperCubeDensity A ≤ 33658301 / 50000000000000`
   * `unitDistanceSupremeDensity_le_33658301_div_50000000000000` : `unitDistanceSupremeDensity ≤ 33658301 / 50000000000000`
   * `unitDistanceSupremeDensity_lt_one_div_1485517` : `unitDistanceSupremeDensity < 1 / 1485517`
   * `unitDistanceSupremeDensity_lt_davies` : `unitDistanceSupremeDensity < 67317355 / 100000000000000`
   * `not_exists_measurableUnitDistanceColoring_of_lt_1485518` : no measurable $k$-coloring for $k < 1485518$
   * `measurableChromaticNumber_ge_1485518` : `1485518 ≤ measurableChromaticNumber`

## Prior Work & Attribution

- **John Leech**, *Some sphere packings in higher space*, *Canadian Journal of Mathematics* **16** (1964), 657–682, and **J. H. Conway and N. J. A. Sloane**, *Laminated lattices*, *Annals of Mathematics* **116** (1982), 593–620: 21D laminated lattice sphere packing $\Lambda_{21}$ of center density $2^{-5/2}$ and packing density $\Delta_{21}(\Lambda_{21}) = 256\sqrt{2}\,\pi^{10} / 13749310575 \approx 0.002465885$, giving $m_1(\mathbb{R}^{21}) \ge 2^{-21}\Delta_{21}(\Lambda_{21}) \approx 1.175825 \times 10^{-9}$ (improved to $1.397051 \times 10^{-9}$ by R. Chen, J. Hu, B. Li, L. Wang, and T. Wu, *New sphere packings from the antipode construction*, 2025).
- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428, [arXiv:0808.1822](https://arxiv.org/abs/0808.1822).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808, [arXiv:1401.6140](https://arxiv.org/abs/1401.6140): $m_1(\mathbb{R}^{21}) \le 0.00031431$, $\chi_m(\mathbb{R}^{21}) \ge 3182$.
- **L. I. Bogolyubsky and A. M. Raigorodskii**, *A remark on lower bounds for the chromatic numbers of spaces of small dimension with metrics $\ell_1$ and $\ell_2$*, *Mathematical Notes* **105** (2019), 180–203: finite unit-distance subgraph giving $\chi(\mathbb{R}^{21}) \ge 114$.
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558, [arXiv:1804.09099v4](https://arxiv.org/abs/1804.09099v4).
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^{21}) \le \frac{67317355}{100000000000000} = 0.00000067317355$, $\chi(\mathbb{R}^{21}) = \chi_m(\mathbb{R}^{21}) \ge 1485502$.
- **Carson Crocker**, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, Zenodo (Oct 18, 2026, v1), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776): provides numerical C/Arb certificates for $d \in \{6, 7, 8, 10, 11, 12, 14, 15, 16, 18, 20, 22, 23\}$, with no certificate for $d = 21$.
