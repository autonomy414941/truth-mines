# Upper Density of Unit-Distance-Avoiding Sets, Measurable Chromatic Number of $\mathbb{R}^9$, and All-Arity Hypermetric Insensitivity (`TruthMines.Results.UnitDistanceDensity9D`)

Let $m_1(\mathbb{R}^9)$ denote the supremum of centered-cube upper densities over all Lebesgue-measurable unit-distance-avoiding subsets of $\mathbb{R}^9$, and let $\chi_m(\mathbb{R}^9)$ denote the measurable chromatic number of $\mathbb{R}^9$. Let $z_1 \in (5\pi/2, 3\pi)$ (`firstBesselRoot9D`, enclosed in $(8.182561452, 8.182561453)$) and $z_2 \in (7\pi/2, 4\pi)$ (`secondBesselRoot9D`, enclosed in $(11.704907154, 11.704907155)$) be the first two positive zeros of the eleven-dimensional ultraspherical Fourier kernel $\Omega_{11}(z) = 0$, and let $R_8(z) = z^8 + 10z^6 + 135z^4 + 1575z^2 + 11025$.

This package gives an unconditional, pure-kernel Lean 4 proof that

$$m_1(\mathbb{R}^9) \le B_9^* := \left(1 + \frac{z_1^2 z_2^2}{105} + \frac{z_2^2 \sqrt{R_8(z_1)} + z_1^2 \sqrt{R_8(z_2)}}{105(z_2^2 - z_1^2)}\right)^{-1} < \frac{14009341}{5000000000} = 0.0028018682 < \frac{1}{356},$$

strictly improving James Davies's October 8, 2026 world-record upper bound $m_1(\mathbb{R}^9) \le 0.0028018974 = \frac{14009487}{5000000000}$ (`arXiv:2610.12301v1`, Table 1), and establishing the first formal Lean 4 proof of the sharpest known chromatic lower bound

$$\chi_m(\mathbb{R}^9) \ge 357.$$

Furthermore, we construct the exact 4-atom primal radial correlation kernel

$$F_9^*(r) = w_0 + w_1 \Omega_9(z_1 r) + w_2 \Omega_9(z_2 r) + w_\infty \mathbf{1}_{r = 0}, \qquad w_0 = B_9^* > \frac{28018681}{10^{10}} > \frac{1}{357},$$

prove $F_9^*(r) \ge 0$ for all $r \in \mathbb{R}$, and prove unconditionally that **every** pure integer hypermetric inequality ($\sum_{i=1}^m b_i = 1$, $b_i \in \mathbb{Z}$) of **every** arity $m \in \mathbb{N}$ on **every** point configuration in $\mathbb{R}^9$ has nonnegative expectation under $F_9^*$. This resolves Carson Crocker's October 2026 $d = 9$ hypermetric-insensitivity phenomenon (`doi:10.5281/zenodo.23452776`, §5 / `LIMITATIONS.md` §6) and proves that $B_9^*$ is an exact minimax barrier across all radial-derivative duals, all arbitrary-arity pure integer hypermetric duals, all doubly-nonnegative (`DNN` / Schrijver $\vartheta'$) SDP cuts, all 3-point avoiding Boolean quadric polytope (`BQP_3`) cuts, and canonical centered 9D kissing shells.

## Main Theorems

Headline claims are declared in `TruthMines/Results/UnitDistanceDensity9D/Statement.lean` (`Claim.*`) and exported as verified theorems in `TruthMines/Results/UnitDistanceDensity9D/Solution.lean` (backed by `MainBound.lean` and `BesselDualBarrier.lean`):

- `upperCubeDensity_le_besselDualOpt` and `upperCubeDensity_lt_rational`: for every Lebesgue-measurable unit-distance-avoiding set $A \subseteq \mathbb{R}^9$,
  $$\overline{d}(A) = \limsup_{L \to \infty} \frac{\operatorname{vol}(A \cap [-L/2, L/2]^9)}{L^9} \le B_9^* < \frac{14009341}{5000000000}.$$
- `unitDistanceSupremeDensity_le_besselDualOpt`, `unitDistanceSupremeDensity_lt_rational`, and `unitDistanceSupremeDensity_lt_davies`:
  $$m_1(\mathbb{R}^9) \le B_9^* < \frac{14009341}{5000000000} = 0.0028018682 < \frac{14009487}{5000000000} = 0.0028018974.$$
- `not_exists_measurable_coloring_356`, `card_ge_357_of_measurable_coloring`, and `measurableChromaticNumber_ge_357`: no measurable unit-distance-avoiding $356$-coloring of $\mathbb{R}^9$ exists, and $\chi_m(\mathbb{R}^9) \ge 357$.
- `dualNormCorr_nonneg` and `dualNormCorr_posSemidef`: global nonnegativity and positive semidefiniteness of the 4-atom primal kernel $F_9^*(r)$.
- `allArityHypermetric_dualNormCorr` and `planarHypermetricCut_dualNormCorr_nonneg`: nonnegativity of $F_9^*$ on every pure integer hypermetric configuration of arbitrary arity $m \in \mathbb{N}$ in $\mathbb{R}^9$, unconditionally settling Crocker's 2026 $d = 9$ hypermetric-insensitivity problem.
- `isLeast_radialDual_besselDualOpt`, `isLeast_pureHypermetricDual_besselDualOpt`, and `isLeast_generalCutDual_besselDualOpt`: exact minimax optimality `IsLeast ... besselDualOpt`.
- `dnn_sdp_barrier_dualNormCorr`, `bqp3_avoiding_barrier_dualNormCorr`, and `centered_shell_barrier_dualNormCorr`: exact primal barriers for arbitrary-arity `DNN` SDP matrices, 3-point avoiding `BQP_3` facets, and centered 9D regular-polytope, $D_9$, $E_8$, equatorial 600-cell, and Johnson $J(10, k)$ kissing shells.

## Architecture & Module Inventory

1. **Measure-Theoretic, Ultraspherical, and Torus Spectral Dual Foundation**
   - `Statement.lean` and `TruthMines.Core.Geometry.EuclideanPeriodization`: Euclidean space `Space9 = EuclideanSpace ℝ (Fin 9)`, `centeredCube`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, `measurableChromaticNumber`, finite Borel grid-coloring witness (`exists_measurableUnitDistanceColoring`), and compact periodized reduction.
     The same Core module supplies thickened unit-distance separation for compact avoiding sets and embedding onto the nine-dimensional unit flat torus `UnitAddTorus (Fin 9)`.
   - `SphericalProfiles.lean`: Exact ultraspherical Fourier radial kernels $\Omega_5$, $\Omega_7$, $\Omega_9$, and $\Omega_{11}$, integral representations, alternating Taylor envelopes up to degree $16$, scale-derivative ladder $\Omega_9 \to \Omega_7 \to \Omega_5 \to \operatorname{sinc} \to \cos$, and three-term spherical Bessel recurrences.
   - `RotationalAverage.lean`: Nine-dimensional cap-slice integration, positive semidefiniteness of $\Omega_9$ radial Gram matrices (`omega9_matrix_posSemidef`), and two-vector orthonormal plane-frame integration on $B^9 \times B^9$.
   - `SpectralDual.lean`: Parseval autocorrelation expansion on `UnitAddTorus (Fin 9)`, four-rung radial scale-derivative transfer (`radialLadder9D_vanish`), planar hypermetric cut responses (`PlanarHypermetricCut`), and master dual density theorem `unitDistanceSupremeDensity_le_of_dualProfile`.

2. **Closed-Form Two-Bessel-Root Extremal Dual Profile and All-Arity Primal Barrier**
   - `BesselExtremalProfile.lean`: Isolation and $10^{-9}$-rational enclosure of the first two positive roots $z_1, z_2$ of $\Omega_{11}(z) = 0$; algebraic root identities via $R_8(z) = P_4(z)^2 + Q_3(z)^2$; closed-form optimum `besselDualOpt` ($B_9^* \in (28018681/10^{10}, 14009341/5000000000)$); factored derivative $H_9^{*\prime}(t) = -t(c_9^*/9 + c_7^*/441\,t^2 + B_9^*/945\,t^4)\Omega_{11}(t)$; and mesh-free global nonnegativity `extremalProfile_nonneg` via double zeros at $z_1, z_2$ on $[0, 14]$ and Lagrange Cauchy–Schwarz envelopes on $[14, \infty)$.
   - `MainBound.lean`: Master upper bounds on compact avoiding volume, measurable-set upper cube density, `unitDistanceSupremeDensity`, and $\chi_m(\mathbb{R}^9) \ge 357$.
   - `BesselDualBarrier.lean`: Exact 4-atom primal kernel `dualNormCorr` ($w_0 + w_1 + w_2 + w_\infty = 1$, $w_0 + 5w_\infty > 1.22 > 1$), global nonnegativity via quartic vanishing $(1+d)^7 G_9^*(1+d) = O(d^4)$ at $r = 1$, radical-free derivative factorization with $10^{18}$-scaled integer interval checks (`decide +kernel`), all-arity pure hypermetric nonnegativity via fiberwise parity reduction ($\sum c_x^2 \in \{1, 3\}$ or $\ge 5$) and the metric triangle inequality $G_9^*(a) + G_9^*(c) - G_9^*(d) < 1$, exact minimax optimality, and Barriers (A)–(D).
   - `Statement.lean` / `Solution.lean`: specification of the four settled claims (`Claim.unitDistanceDensity9DBesselOptimumBound`, `Claim.unitDistanceDensity9DBelowRationalRecord`, `Claim.measurableChromaticNumber9DAtLeast357`, `Claim.allArityHypermetricInsensitivity9D`) and their verified theorem exports.

## Prior Work & Attribution

- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428 (`arXiv:0808.1822`).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808 (`arXiv:1401.6140`).
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558 (`arXiv:1804.09099v4`).
- **Leonid L. Ivanov and Nadezhda V. Glushkova**, *New upper bounds for the chromatic numbers of Euclidean spaces*, `arXiv:2609.20436` (Sept 17, 2026): proves $\chi(\mathbb{R}^9) \le 7203$ (see [Leaps in Bounds: Chromatic number of $\mathbb{R}^9$](https://leapsinbounds.org/constants/chromatic-number-space-9)).
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301v1](https://arxiv.org/html/2610.12301v1) (Oct 8, 2026, Table 1): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^9) \le 0.0028018974 = \frac{14009487}{5000000000}$ and $\chi(\mathbb{R}^9) \ge 357$. Our closed-form two-Bessel-root bound lowers the 9D upper density bound to $B_9^* < \frac{14009341}{5000000000} = 0.0028018682$.
- **Carson Crocker**, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776) (Oct 18, 2026, `note.tex` §5 & `LIMITATIONS.md` §6): observes numerically that hypermetric search found no violated pure integer hypermetric inequality at $d = 9 \equiv 1 \pmod 4$. `allArityHypermetric_dualNormCorr` and `isLeast_pureHypermetricDual_besselDualOpt` prove unconditionally that no pure integer hypermetric inequality of any arity can improve upon $B_9^*$ in $\mathbb{R}^9$.

## Verification

```bash
lake build TruthMines.Results.UnitDistanceDensity9D.Solution
python3 tools/verify_lean.py --compiled --require-compiled TruthMines/Results/UnitDistanceDensity9D/*.lean
python3 -E -B tools/check_submission.py --diff main
```
