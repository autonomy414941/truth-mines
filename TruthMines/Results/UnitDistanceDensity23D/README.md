# Twenty-Three-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number

Pure-kernel Lean 4 formalization proving the unconditional upper bound

$$m_1(\mathbb{R}^{23}) \le \frac{17}{100{,}000{,}000} = 1.7 \times 10^{-7} < \frac{1}{5{,}882{,}352} \approx 1.70000027 \times 10^{-7}$$

on the supreme centered-cube upper density of Lebesgue-measurable subsets of $\mathbb{R}^{23}$ avoiding Euclidean distance $1$, and the resulting measurable Hadwiger–Nelson chromatic number lower bound

$$\chi_m(\mathbb{R}^{23}) \ge 5{,}882{,}353.$$

This improves both James Davies's October 8, 2026 record ($m_1(\mathbb{R}^{23}) \le 1.7655897 \times 10^{-7}$, $\chi_m(\mathbb{R}^{23}) \ge 5{,}663{,}831$, $+218{,}522$ colors) and Carson Crocker's October 18, 2026 record ($m_1(\mathbb{R}^{23}) \le 1.726823 \times 10^{-7}$, $\chi_m(\mathbb{R}^{23}) \ge 5{,}790{,}982$, $+91{,}371$ colors).

## Literature Context

| Source | Method | Bound on $m_1(\mathbb{R}^{23})$ | Bound on $\chi_m(\mathbb{R}^{23})$ |
| --- | --- | --- | --- |
| J. Leech (1967); J. H. Conway & N. J. A. Sloane (1982) | Open balls of radius $1/2$ on laminated lattice $\Lambda_{23}$ ($\Delta_{23} = \frac{2048\,\pi^{11}}{316234143225}$) | $\ge \dfrac{\pi^{11}}{1295295050649600} \approx 2.2713282 \times 10^{-10}$ | — |
| R. Chen, J. Hu, B. Li, L. Wang & T. Wu (2025) | Non-lattice 2-coset antipode packing (`arXiv:2505.02394`, $\delta = 2^{-34}\cdot 3^{-12}\cdot 23^{23/2}$) | $\ge 2^{-23}\Delta_{23} \approx 2.2735531 \times 10^{-10}$ | — |
| C. Bachoc, A. Passuello & A. Thiery (2015) | Lovász $\vartheta$ + simplicial $k$-point SDP (`arXiv:1401.6140`, Table 1) | $\le 0.00021227$ | $\ge 4{,}712$ |
| L. I. Bogolyubsky & A. M. Raigorodskii (2019) | Finite unit-distance subgraph independence ratio (*Math. Notes* **105**, 180–203) | $\alpha(\mathbb{R}^{23}) \le 0.00584796$ | $\chi(\mathbb{R}^{23}) \ge 171$ |
| J. Davies (Oct 8, 2026) | Shell-derivative spectral LP (`arXiv:2610.12301`, Table 1) | $\le 1.7655897 \times 10^{-7}$ | $\ge 5{,}663{,}831$ |
| C. Crocker (Oct 18, 2026) | Small-scale triangle-inequality cuts + shell-derivative LP (`doi:10.5281/zenodo.23452776`, Table 2) | $\le 1.726823 \times 10^{-7}$ | $\ge 5{,}790{,}982$ |
| **This package (`TruthMines.Results.UnitDistanceDensity23D`)** | **11-rung odd spherical Bessel ladder $(\Omega_{23}, \Omega_{21}, \dots, \Omega_3)$ + 6 dyadic collinear $b=(1,-1,1)$ hypermetric cuts across 15 reduced rational radii, pure-kernel verified** | **$\le \dfrac{17}{100{,}000{,}000} = 1.7 \times 10^{-7}$** | **$\ge 5{,}882{,}353$** |

## Proof Architecture

1. **`Statement.lean` and `TruthMines.Core.Geometry.EuclideanPeriodization`** — Specializes `TruthMines.Core.Geometry.EuclideanPeriodization` to dimension $d = 23$ (`Space23`, `centeredCube`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, `measurableChromaticNumber`).
2. **`SpectralDual.lean`** — Instantiates `TruthMines.Core.Geometry.SphericalRotationalAverage` with the 11-rung odd spherical scale-derivative ladder $(\Omega_{23}, \Omega_{21}, \Omega_{19}, \Omega_{17}, \Omega_{15}, \Omega_{13}, \Omega_{11}, \Omega_9, \Omega_7, \Omega_5, \Omega_3)$ ($2k \le 23 - 2$ for $k = 0, \dots, 10$) together with collinear three-point hypermetric cuts $(0, r_1, r_1 + r_2) \subset \mathbb{R} \times \{0\}$ weighted by $b = (1, -1, 1)$.
3. **`SphericalProfiles.lean`** — Derives exact closed-form $(\sin x, \cos x)$ formulas for $\Omega_3, \Omega_5, \dots, \Omega_{23}$ via `sq_mul_sphericalOmega_add_two`, proves monotone polynomial tail and curvature bounds (including $|\Omega_{25}(x)| \le 483(|\Omega_{23}(x)| + |\Omega_{21}(x)|)/x^2$), establishes large-argument ($y \ge 32$) homogenized trigonometric sensitivity bounds, and proves the 58-term even/odd nested-ratio Horner series truncation bound $\le 2^{-42}$ on $[0, 32]$.
4. **`IntervalChecker.lean` & `IntervalSoundness.lean`** — Zero-Mathlib fixed-point verifier (`B_EVAL = 2^42`, `B_SER = 2^96`, `W_DEN = 10^13`, grid `1 / 65536`) and its complete real-analytic soundness proof across $t = 0$, $(0, 1/2]$, $[1/2, 3700]$, and $[3700, \infty)$.
5. **`CertificateData.lean` & `CertificateBand1.lean`..`CertificateBand10.lean`** — Pure-kernel `decide +kernel` verification (`0` `native_decide`, `0` `sorry`) of `cert23D` across $8{,}490$ dyadic midpoint Taylor intervals partitioning $[1/2, 3700]$.
6. **`MainBound.lean` & `Questions.lean`** — Combines all ten bands to prove `compact_volume_le_17_div_100000000`, `upperCubeDensity_le_17_div_100000000`, `unitDistanceSupremeDensity_le_17_div_100000000`, `unitDistanceSupremeDensity_lt_one_div_5882352`, `unitDistanceSupremeDensity_lt_davies`, `unitDistanceSupremeDensity_lt_crocker`, `not_exists_measurableUnitDistanceColoring_of_lt_5882353`, and `measurableChromaticNumber_ge_5882353`, with separated formal claims in `Statement.lean` / `Solution.lean` (`unitDistanceDensity23DBound17Div100000000`, `unitDistanceAvoiding23DMeasurableSetBound17Div100000000`, `measurableChromaticNumber23DAtLeast5882353`) and open follow-up questions in `Questions.lean`.

## References

* J. Leech, *Notes on sphere packings*, Canad. J. Math. **19** (1967), 251–267.
* D. G. Larman and C. A. Rogers, *The realization of distances within sets in Euclidean space*, Mathematika **19** (1972), 1–24.
* J. H. Conway and N. J. A. Sloane, *Laminated lattices*, Ann. of Math. **116** (1982), 593–620.
* F. M. de Oliveira Filho and F. Vallentin, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, J. Eur. Math. Soc. **12** (2010), 1417–1428 (`arXiv:0808.1822`).
* C. Bachoc, A. Passuello, and A. Thiery, *The density of sets avoiding distance 1 in Euclidean space*, Discrete Comput. Geom. **53** (2015), 783–808 (`arXiv:1401.6140`).
* L. I. Bogolyubsky and A. M. Raigorodskii, *A remark on lower bounds for the chromatic numbers of spaces of small dimension with metrics $\ell_1$ and $\ell_2$*, Math. Notes **105** (2019), 180–203.
* E. DeCorte, F. M. de Oliveira Filho, and F. Vallentin, *Complete positivity and distance-avoiding sets*, Math. Program. **191** (2022), 487–558 (`arXiv:1804.09099`).
* R. Chen, J. Hu, B. Li, L. Wang, and T. Wu, *New sphere packings from the antipode construction*, preprint (May 2025), `arXiv:2505.02394`.
* J. Davies, *Measurable obstructions for unmeasurable colourings*, preprint (Oct 8, 2026), `arXiv:2610.12301`.
* C. Crocker, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers* (with accompanying note *Triangle inequalities at small scale improve the density bounds for sets avoiding distance one in $\mathbb{R}^d$*, Table 2), Zenodo (Oct 18, 2026), `doi:10.5281/zenodo.23452776`.
