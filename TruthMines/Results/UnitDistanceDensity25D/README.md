# Twenty-Five-Dimensional Unit-Distance-Avoiding Upper Density and Measurable Chromatic Number

Pure-kernel Lean 4 formalization proving the unconditional upper bound

$$m_1(\mathbb{R}^{25}) \le \frac{99}{2{,}000{,}000{,}000} = 4.95 \times 10^{-8} < \frac{1}{20{,}202{,}020} \approx 4.95000005 \times 10^{-8}$$

on the supreme centered-cube upper density of Lebesgue-measurable subsets of $\mathbb{R}^{25}$ avoiding Euclidean distance $1$, and the resulting measurable Hadwiger–Nelson chromatic number lower bound

$$\chi_m(\mathbb{R}^{25}) \ge 20{,}202{,}021.$$

Prior explicit certified spectral LP and $k$-point SDP tabulations by Bachoc–Passuello–Thiery (2015, $4 \le d \le 24$), Davies (October 8, 2026, $5 \le d \le 24$, Theorem 9.1 and Table 1), and Crocker (October 18, 2026, selected dimensions in $6 \le d \le 23$) terminate at dimension $d \le 24$ (Davies's asymptotic Theorem 1.4, $m_1(\mathbb{R}^d) \le (2 + o(1))^{-d}$, carries an unspecified $o(1)$ term and gives no explicit bound at $d = 25$). Compared to the hyperplane-slicing bounds $m_1(\mathbb{R}^{25}) \le m_1(\mathbb{R}^{24})$ inherited from dimension $24$, this formalization lowers the upper density by $\approx 1.92\times$ over Davies's 24D bound ($9.5102091 \times 10^{-8}$) and by $\approx 1.86\times$ (`184 / 99`) over `TruthMines.Results.UnitDistanceDensity24D` ($9.2 \times 10^{-8}$), raising the measurable chromatic number lower bound in dimension $25$ by $+9{,}687{,}005$ colors over Davies's 24D bound ($\ge 10{,}515{,}016$) and by $+9{,}332{,}455$ colors over `TruthMines.Results.UnitDistanceDensity24D` ($\ge 10{,}869{,}566$).

## Literature Context

| Source | Method | Bound on $m_1(\mathbb{R}^{25})$ | Bound on $\chi_m(\mathbb{R}^{25})$ |
| --- | --- | --- | --- |
| J. H. Conway & N. J. A. Sloane (1982) | Open balls of radius $1/2$ on laminated lattice $\Lambda_{25}$ over Leech lattice $\Lambda_{24}$ ($\delta_{25} = 2^{-1/2}$, $\Delta_{25} = \frac{2^{25/2}\pi^{12}}{7905853580625}$) | $\ge \dfrac{\sqrt{2}\,\pi^{12}}{2^{13}\cdot 7905853580625} \approx 2.0182491 \times 10^{-11}$ | — |
| C. Bachoc, A. Passuello & A. Thiery (2015) | 24D spectral Bessel LP hyperplane slicing (`arXiv:1401.6140`, Tables 2–3, $d = 24$; cf. Davies Table 1) | $\le 0.00018437$ ($1.84366 \times 10^{-4}$) | $\ge 5{,}424$ |
| J. Davies (Oct 8, 2026) | 24D shell-derivative spectral LP hyperplane slicing (`arXiv:2610.12301`, Table 1, $d = 24$) | $\le 9.5102091 \times 10^{-8}$ | $\ge 10{,}515{,}016$ |
| `TruthMines.Results.UnitDistanceDensity24D` | 24D 11-rung Bessel scale-derivative ladder $(\Omega_{24} \to \dots \to \Omega_4 \to J_2)$ + 1 dyadic collinear hypermetric cut hyperplane slicing | $\le \dfrac{23}{250{,}000{,}000} = 9.2 \times 10^{-8}$ | $\ge 10{,}869{,}566$ |
| **This package (`TruthMines.Results.UnitDistanceDensity25D`)** | **12-rung odd spherical Bessel ladder $(\Omega_{25}, \Omega_{23}, \dots, \Omega_3)$ + 2 dyadic collinear $b=(1,-1,1)$ hypermetric cuts across 5 reduced rational radii, pure-kernel verified** | **$\le \dfrac{99}{2{,}000{,}000{,}000} = 4.95 \times 10^{-8}$** | **$\ge 20{,}202{,}021$** |

## Proof Architecture

1. **`Statement.lean` and `TruthMines.Core.Geometry.EuclideanPeriodization`** — Specializes `TruthMines.Core.Geometry.EuclideanPeriodization` to dimension $d = 25$ (`Space25`, `centeredCube`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, `measurableChromaticNumber`).
2. **`SpectralDual.lean`** — Instantiates `TruthMines.Core.Geometry.SphericalRotationalAverage` with the 12-rung odd spherical scale-derivative ladder $(\Omega_{25}, \Omega_{23}, \Omega_{21}, \Omega_{19}, \Omega_{17}, \Omega_{15}, \Omega_{13}, \Omega_{11}, \Omega_9, \Omega_7, \Omega_5, \Omega_3)$ ($2k \le 25 - 2$ for $k = 0, \dots, 11$) together with planar hypermetric cuts (`PlanarHypermetricCut`).
3. **`SphericalProfiles.lean`** — Derives the exact closed-form $(\sin x, \cos x)$ formula `sphericalOmega_25_eq`, proves the monotone degree-11 polynomial tail envelope `abs_sphericalOmega_25_poly_le` and recursive curvature bound `abs_sphericalOmega_27_le` ($|\Omega_{27}(x)| \le 575(|\Omega_{25}(x)| + |\Omega_{23}(x)|)/x^2$), and proves the 70-term ($N = 34$) even/odd nested-ratio Horner series truncation bound $\le 2^{-42}$ across $[0, 40]$.
4. **`IntervalChecker.lean` & `IntervalSoundness.lean`** — Zero-Mathlib fixed-point verifier built on `TruthMines.Core.Verification.SphericalBesselChecker` (`B_EVAL = 2^40`, `B_SER = 2^136`, `W_DEN = 10^13`, grid `1 / 65536`) and its complete real-analytic soundness proof via `TruthMines.Core.Verification.SphericalDualLP` and `TruthMines.Core.Verification.SphericalBesselHorner` across $t = 0$, $(0, 1/2]$, $[1/2, 550]$, and $[550, \infty)$.
5. **`CertificateData.lean` & `CertificateBand1.lean`..`CertificateBand10.lean`** — Pure-kernel `decide +kernel` verification (`0` `native_decide`, `0` `sorry`) of `cert25D` across $7{,}045$ dyadic midpoint Taylor intervals partitioning $[1/2, 550]$.
6. **`MainBound.lean` & `Questions.lean`** — Combines all ten bands to prove `compact_volume_le_99_div_2000000000`, `upperCubeDensity_le_99_div_2000000000`, `unitDistanceSupremeDensity_le_99_div_2000000000`, `unitDistanceSupremeDensity_lt_one_div_20202020`, `unitDistanceSupremeDensity_lt_davies_24d`, `unitDistanceSupremeDensity_lt_24d_bound`, `not_exists_measurableUnitDistanceColoring_of_lt_20202021`, and `measurableChromaticNumber_ge_20202021`, with separated formal claims in `Statement.lean` / `Solution.lean` (`unitDistanceDensity25DBound99Div2000000000`, `unitDistanceAvoiding25DMeasurableSetBound99Div2000000000`, `measurableChromaticNumber25DAtLeast20202021`) and open follow-up questions in `Questions.lean`.

## References

* D. G. Larman and C. A. Rogers, *The realization of distances within sets in Euclidean space*, Mathematika **19** (1972), 1–24.
* J. H. Conway and N. J. A. Sloane, *Laminated lattices*, Ann. of Math. **116** (1982), 593–620.
* F. M. de Oliveira Filho and F. Vallentin, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, J. Eur. Math. Soc. **12** (2010), 1417–1428 (`arXiv:0808.1822`).
* C. Bachoc, A. Passuello, and A. Thiery, *The density of sets avoiding distance 1 in Euclidean space*, Discrete Comput. Geom. **53** (2015), 783–808 (`arXiv:1401.6140`).
* E. DeCorte, F. M. de Oliveira Filho, and F. Vallentin, *Complete positivity and distance-avoiding sets*, Math. Program. **191** (2022), 487–558 (`arXiv:1804.09099`).
* J. Davies, *Measurable obstructions for unmeasurable colourings*, preprint (Oct 8, 2026), `arXiv:2610.12301`.
* C. Crocker, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, Zenodo (Oct 18, 2026), `doi:10.5281/zenodo.23452776`.
