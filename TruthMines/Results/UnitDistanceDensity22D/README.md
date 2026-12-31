# Twenty-Two-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number

Pure-kernel Lean 4 formalization proving the unconditional upper bound

$$m_1(\mathbb{R}^{22}) \le \frac{327}{1{,}000{,}000{,}000} = 3.27 \times 10^{-7} < \frac{1}{3{,}058{,}103} \approx 3.27000104 \times 10^{-7}$$

on the supreme centered-cube upper density of Lebesgue-measurable subsets of $\mathbb{R}^{22}$ avoiding Euclidean distance $1$, and the resulting measurable Hadwiger–Nelson chromatic number lower bound

$$\chi_m(\mathbb{R}^{22}) \ge 3{,}058{,}104.$$

This strictly improves both Carson Crocker's October 18, 2026 record ($m_1(\mathbb{R}^{22}) \le \frac{1643609}{5 \times 10^{12}} = 3.287218 \times 10^{-7}$, $\chi_m(\mathbb{R}^{22}) \ge 3{,}042{,}087$, $+16{,}017$ colors) and James Davies's October 8, 2026 record ($m_1(\mathbb{R}^{22}) \le 3.3140690 \times 10^{-7}$, $\chi(\mathbb{R}^{22}) = \chi_m(\mathbb{R}^{22}) \ge 3{,}017{,}439$, $+40{,}665$ colors; by Davies's $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ theorem for $d \ge 5$, any measurable chromatic lower bound also applies externally to arbitrary colorings).

## Literature Context

| Source | Method | Bound on $m_1(\mathbb{R}^{22})$ | Bound on $\chi_m(\mathbb{R}^{22})$ |
| --- | --- | --- | --- |
| J. H. Conway & N. J. A. Sloane (1982) | Open balls of radius $1/2$ on laminated lattice $\Lambda_{22}$ ($\Delta_{22}(\Lambda_{22}) = \frac{\sqrt{3}\,\pi^{11}}{2554675200} \approx 0.00212766$) | $\ge 2^{-22}\Delta_{22}(\Lambda_{22}) \approx 5.072737 \times 10^{-10}$ | — |
| R. Chen, J. Hu, B. Li, L. Wang & T. Wu (2025) | Non-lattice 3-coset antipode packing (`arXiv:2505.02394`, $\Delta_{22} \approx 0.00245103$) | $\ge 2^{-22}\Delta_{22} \approx 5.843718 \times 10^{-10}$ | — |
| C. Bachoc, A. Passuello & A. Thiery (2015) | Lovász $\vartheta$ + simplicial $k$-point SDP (`arXiv:1401.6140`, Table 1) | $\le 0.00024622$ | $\ge 4{,}062$ |
| L. I. Bogolyubsky & A. M. Raigorodskii (2019) | Finite unit-distance subgraph independence ratio (*Math. Notes* **105**, 180–203; $\alpha$, distinct from $m_1$) | $\alpha(\mathbb{R}^{22}) \le 0.00722395$ | $\chi(\mathbb{R}^{22}) \ge 139$ |
| J. Davies (Oct 8, 2026) | Shell-derivative spectral LP (`arXiv:2610.12301`, Table 1) | $\le 3.3140690 \times 10^{-7}$ | $\chi(\mathbb{R}^{22}) = \chi_m(\mathbb{R}^{22}) \ge 3{,}017{,}439$ |
| C. Crocker (Oct 18, 2026) | Small-scale triangle-inequality cuts + shell-derivative LP (`doi:10.5281/zenodo.23452776`, Table 2 & `cert_R22.json`) | $\le \dfrac{1643609}{5 \times 10^{12}} = 3.287218 \times 10^{-7}$ | $\ge 3{,}042{,}087$ |
| **This package (`TruthMines.Results.UnitDistanceDensity22D`)** | **11-rung even spherical Bessel ladder $(\Omega_{22}, \Omega_{20}, \dots, \Omega_4, J_2)$ + 2 dyadic collinear $b=(1,-1,1)$ hypermetric cuts (`(1/128, 3/128)` and `(1/64, 1/64)`), pure-kernel verified** | **$\le \dfrac{327}{1{,}000{,}000{,}000} = 3.27 \times 10^{-7}$** | **$\ge 3{,}058{,}104$** |

## Proof Architecture

1. **`Statement.lean` & `TruthMines.Core.Geometry.EuclideanPeriodization`** — Specializes `TruthMines.Core.Geometry.EuclideanPeriodization` to dimension $d = 22$ (`Space22`, `centeredCube`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, `measurableChromaticNumber`, thickened unit-shell torus embedding).
2. **`RotationalAverage.lean` & `SpectralDual.lean`** — Connects `omega22` ($\Omega_{22}(x) = 10!(2/x)^{10} J_{10}(x)$) to `sphericalOmega 22` via `wallisIntegral 20 = 46189 π / 262144` and instantiates `TruthMines.Core.Geometry.TorusSpectralDual` with the 11-rung scale-derivative ladder $(\Omega_{22}, \Omega_{20}, \Omega_{18}, \Omega_{16}, \Omega_{14}, \Omega_{12}, \Omega_{10}, \Omega_8, \Omega_6, \Omega_4, J_2)$ and planar hypermetric cuts.
3. **`IntervalChecker.lean` & `IntervalSoundness.lean`** — Zero-Mathlib fixed-point verifier (`B_EVAL = 2^{40}`, `B_SER = 2^{136}`, `W_DEN = 10^{13}`, grid `1 / 65536`) and its complete real-analytic soundness proof across $t = 0$, $(0, 1/2]$, $[1/2, 2704)$, and $[2704, \infty)$ (`sTail = 52`).
4. **`CertificateData.lean` & `CertificateBand1.lean`..`CertificateBand20.lean`** — Pure-kernel `decide +kernel` verification (`0` `native_decide`, `0` `sorry`, standard axioms only) of `cert22DGlobal` across $68,942$ midpoint second-order Taylor intervals partitioning $[1/2, 2704)$.
5. **`MainBound.lean` & `Questions.lean`** — Combines all twenty bands to prove `unitDistanceSupremeDensity_le_327_div_1000000000`, `unitDistanceSupremeDensity_lt_1_div_3058103`, `unitDistanceSupremeDensity_lt_crocker`, `unitDistanceSupremeDensity_lt_davies`, `upperCubeDensity_le_327_div_1000000000`, `not_exists_measurableUnitDistanceColoring_of_lt_3058104`, and `measurableChromaticNumber_ge_3058104`, and registers settled and open frontier questions.

## References

* D. G. Larman and C. A. Rogers, *The realization of distances within sets in Euclidean space*, Mathematika **19** (1972), 1–24.
* J. H. Conway and N. J. A. Sloane, *Laminated lattices*, Ann. of Math. **116** (1982), 593–620.
* F. M. de Oliveira Filho and F. Vallentin, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, J. Eur. Math. Soc. **12** (2010), 1417–1428 (`arXiv:0808.1822`).
* C. Bachoc, A. Passuello, and A. Thiery, *The density of sets avoiding distance 1 in Euclidean space*, Discrete Comput. Geom. **53** (2015), 783–808 (`arXiv:1401.6140`).
* L. I. Bogolyubsky and A. M. Raigorodskii, *A remark on lower bounds for the chromatic numbers of spaces of small dimension with metrics $\ell_1$ and $\ell_2$*, Math. Notes **105** (2019), 180–203.
* E. DeCorte, F. M. de Oliveira Filho, and F. Vallentin, *Complete positivity and distance-avoiding sets*, Math. Program. **191** (2022), 487–558 (`arXiv:1804.09099`).
* R. Chen, J. Hu, B. Li, L. Wang, and T. Wu, *New sphere packings from the antipode construction*, preprint (May 2025), `arXiv:2505.02394`.
* J. Davies, *Measurable obstructions for unmeasurable colourings*, preprint (Oct 8, 2026), `arXiv:2610.12301`.
* C. Crocker, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers* (with accompanying note *Triangle inequalities at small scale improve the density bounds for sets avoiding distance one in $\mathbb{R}^d$*, Table 2), Zenodo (Oct 18, 2026), `doi:10.5281/zenodo.23452776`.
