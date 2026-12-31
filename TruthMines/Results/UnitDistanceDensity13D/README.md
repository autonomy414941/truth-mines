# Thirteen-Dimensional Unit-Distance-Avoiding Density, Measurable Chromatic Number, and All-Arity Hypermetric Insensitivity (`TruthMines.Results.UnitDistanceDensity13D`)

This directory contains a pure-kernel Lean 4 formalization of:

1. **A new world-record upper bound on the thirteen-dimensional unit-distance-avoiding upper density $m_1(\mathbb{R}^{13})$** and the **first formal proof of $\chi_m(\mathbb{R}^{13}) \ge 5616$**:
   $$m_1(\mathbb{R}^{13}) \le B_{13}^* < \frac{890424}{5000000000} = 0.0001780848 < \frac{178119}{1000178119} \approx 0.00017808727927,$$
   strictly improving James Davies's October 8, 2026 SDP bound (`arXiv:2610.12301v1`, Table 1), governed by the **non-consecutive** positive zero triple $(z_1, z_2, z_5)$ of the fifteen-dimensional spherical Bessel profile $\Omega_{15}(z) = 0$ (skipping $z_3$ and $z_4$ because the third trough of the extremal dual profile stays strictly positive, $H_{13}^*(z_3) \approx 5.264 \times 10^{-5} > 0$).
2. **An unconditional resolution of Carson Crocker's October 2026 $d = 13$ hypermetric-insensitivity problem** (`doi:10.5281/zenodo.23452776`, `LIMITATIONS.md` §6, *"Dimensions not improved: $d = 5, 9, 13, 17$ ($d \equiv 1 \pmod 4$): no violated hypermetric inequality was found, and Davies' bounds stand. Our explanation is computational, not proved"*): we construct the exact five-atom primal radial correlation kernel
   $$F_{13}^*(r) = w_0 + w_1 \Omega_{13}(z_1 r) + w_2 \Omega_{13}(z_2 r) + w_5 \Omega_{13}(z_5 r) + w_\infty \mathbf{1}_{r = 0} \qquad (w_0 = B_{13}^*),$$
   prove $F_{13}^*(r) \ge 0$ globally on $\mathbb{R}$ with sixth-order vanishing at $r = 1$, prove that **every** pure integer hypermetric inequality ($\sum_{i=1}^m b_i = 1, b_i \in \mathbb{Z}$) of **every** arity $m \in \mathbb{N}$ on **every** point configuration in $\mathbb{R}^{13}$ has nonnegative expectation under $F_{13}^*$, and prove exact minimax optimality (`IsLeast`) of `besselDualOpt` alongside doubly-nonnegative (`DNN` / Schrijver $\vartheta'$) SDP, universal three-point avoiding `BQP_3`, and centered thirteen-dimensional regular-polytope / $D_{13}$ / kissing-shell barriers.

## Historical Benchmarks for $d = 13$

| Reference | Upper Bound on $m_1(\mathbb{R}^{13})$ | Lower Bound on $\chi_m(\mathbb{R}^{13})$ | Method |
| :--- | :--- | :--- | :--- |
| Bachoc, Passuello, and Thiery (2015) | $0.00394335$ | $254$ | $3$-point SDP + triangle hypermetrics |
| Cherkashin, Kulikov, and Raigorodskii (2018) | — | $46$ (for $\chi(\mathbb{R}^{13})$) | Explicit finite unit-distance spindle |
| Davies (`arXiv:2610.12301v1`, Oct 8, 2026) | $\frac{178119}{1000178119} \approx 0.000178087279$ | $5616$ (and $\chi(\mathbb{Q}^{13}) = \chi(\mathbb{R}^{13}) = \chi_m(\mathbb{R}^{13})$) | Radial-derivative spectral LP ($B = 0.000178119$) |
| Crocker (`zenodo.23452776`, Oct 18, 2026) | No improvement over Davies | $5616$ | Computational search over $k \le 5$ hypermetrics |
| **This formalization (`MainBound`, `BesselDualBarrier`)** | **$B_{13}^* < \frac{890424}{5000000000} = 0.0001780848$** | **$5616$ (first formal proof)** | **Exact non-consecutive $(z_1, z_2, z_5)$ Bessel dual + all-arity 5-atom primal barrier** |

## Module Structure

* `Statement.lean` and `TruthMines.Core.Geometry.EuclideanPeriodization`: Centered cubes `[-R, R]^{13}`, unit-distance-avoiding sets, supreme upper cube density `unitDistanceSupremeDensity`, measurable unit-distance colorings, measurable chromatic number `measurableChromaticNumber` (with finite Borel grid-coloring existence), and Lebesgue inner-regularity reductions.
  The same Core module gives the reduction of compact unit-distance-avoiding subsets of `ℝ^{13}` to periodic sets on the thirteen-torus `𝕋^{13}` via `TruthMines.Core.Geometry.EuclideanPeriodization`.
* `SphericalProfiles.lean`: Ultraspherical Bessel profiles `omega5` through `omega15`, Gegenbauer integral identities, alternating quadratic-quartic envelopes, adjacent ladder recurrences, and radial scale-derivative identities.
* `RotationalAverage.lean`: Householder reflections on `ℝ^{13}`, ball-cap volume geometry for `B^{13}`, Bochner positive semidefiniteness `omega13_matrix_posSemidef`, and two-dimensional orthogonal-frame averaging over `rotDomain`.
* `SpectralDual.lean`: Thirteen-torus Plancherel expansion, radial scale-derivative transfer, planar integer hypermetric cuts `PlanarHypermetricCut`, and the master density bound `unitDistanceSupremeDensity_le_of_dualProfile`.
* `BesselExtremalProfile.lean`: Isolation and $10^{-10}$ certification of the first five positive zeros `firstBesselRoot` through `fifthBesselRoot` of `Ω_{15}`, exact closed-form optimum `besselDualOpt` ($B_{13}^* = 0.0001780847125519510278\dots$), and global nonnegativity `extremalProfile_nonneg` of the six-rung extremal profile $H_{13}^*(t)$ (via radial-derivative factorization $H_{13}^{*\prime}(t) = t A(t^2) \Omega_{15}(t)$, strict positivity at the skipped root $H_{13}^*(z_3) > 0$, and an exact degree-$22$ Cauchy–Schwarz polynomial tail for $t \ge 26$).
* `MainBound.lean`: Master upper density theorems (`unitDistanceSupremeDensity_le_besselDualOpt`, `unitDistanceSupremeDensity_lt_rational`, `unitDistanceSupremeDensity_lt_davies`) and measurable chromatic number theorem (`measurableChromaticNumber_ge_5616`).
* `BesselDualBarrierBase.lean`, `BesselDualBarrierMonotonicity.lean`, `BesselDualBarrier.lean`: Construction and global nonnegativity of the five-atom primal kernel `dualNormCorr` ($F_{13}^*$), sixth-order Taylor positivity on $|r - 1| \le 1/10$, `10^{18}`-scaled pure-kernel `decide +kernel` monotonicity and metric triangle grids, unconditional proof of all-arity pure integer hypermetric nonnegativity `allArityHypermetric_dualNormCorr`, minimax `IsLeast` theorems (`isLeast_radialDual_besselDualOpt`, `isLeast_pureHypermetricDual_besselDualOpt`, `isLeast_generalCutDual_besselDualOpt`), and `DNN` SDP / `BQP_3` / centered kissing-shell barriers.
* `Statement.lean` and `Solution.lean`: Public definitions (`Space13`, `omega5`–`omega15`, `PlanarHypermetricCut`, `dualProfile`, `besselDualOpt`), closed `Claim.*` propositions, and public theorems discharging every claim.

## Primary References

* D. G. Larman and C. A. Rogers, *The realization of distances within sets in Euclidean space*, Mathematika 19 (1972), 1–24 (`https://doi.org/10.1112/S0025579300004903`).
* F. M. de Oliveira Filho and F. Vallentin, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, J. Eur. Math. Soc. 12 (2010), 1417–1428 (`https://arxiv.org/abs/0808.1822`).
* C. Bachoc, A. Passuello, and A. Thiery, *The density of sets avoiding distance 1 in Euclidean space*, Discrete Comput. Geom. 53 (2015), 783–808 (`https://arxiv.org/abs/1401.6140`).
* D. Cherkashin, A. Kulikov, and A. Raigorodskii, *On the chromatic numbers of small-dimensional Euclidean spaces*, Discrete Appl. Math. 243 (2018), 125–131.
* E. DeCorte, F. M. de Oliveira Filho, and F. Vallentin, *Complete positivity and distance-avoiding sets*, Math. Program. 191 (2022), 487–558 (`https://arxiv.org/abs/1804.09099v4`).
* J. Davies, *Measurable obstructions for unmeasurable colourings*, October 8, 2026 (`https://arxiv.org/abs/2610.12301`).
* C. Crocker, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, Zenodo, October 18, 2026 (`https://doi.org/10.5281/zenodo.23452776`).
