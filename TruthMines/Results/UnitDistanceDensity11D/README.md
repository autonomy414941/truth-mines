# Upper Density of Unit-Distance-Avoiding Sets and Measurable Chromatic Number of $\mathbb{R}^{11}$ (`TruthMines.Results.UnitDistanceDensity11D`)

Let $m_1(\mathbb{R}^{11})$ be the supremum of centered-cube upper densities over all Lebesgue-measurable unit-distance-avoiding sets in $\mathbb{R}^{11}$, and let $\chi_m(\mathbb{R}^{11})$ be the measurable chromatic number of $\mathbb{R}^{11}$. This package gives an unconditional, pure-kernel Lean 4 proof that

$$m_1(\mathbb{R}^{11}) \le \frac{2663}{4000000} = 0.00066575 < \frac{1}{1502}.$$

For a measurable unit-distance coloring with at most 1,502 colors the sum of the upper densities
of its color classes would be at most $1502 \cdot 2663 / 4000000 = 3999826 / 4000000 < 1$.
This contradicts the fact that the classes cover the whole space.
Thus $\chi_m(\mathbb{R}^{11}) \ge 1503$, up from 1,501.

The [previous certificate](https://isitsolved.com/journal/2612.01255/unconditional-measurable-unit-distance-density-and-chromatic) gave $0.0006666$ as the upper bound on density.
The results here concern Lebesgue-measurable sets and color classes.

## Main theorems

`MainBound.lean` exports the following results and retains the earlier bounds as corollaries.

- `unitDistanceSupremeDensity_le_2663_div_4000000` bounds the supremum over all such avoiding sets.
- `upperCubeDensity_le_2663_div_4000000` gives the bound for each individual set.
- `unitDistanceSupremeDensity_lt_one_div_1502` implies the previously open
  `UnitDistanceDensity11DStrictlyBelowOneDiv1501` in `Questions.lean`.
- `not_exists_measurableUnitDistanceColoring_of_lt_1503` excludes every measurable coloring with fewer
  than 1,503 colors. `measurableChromaticNumber_ge_1503` gives the bound on the minimum.

## Finding and checking the certificate

For positive integers $i,j$, place three points at $0,i/128,(i+j)/128$ on a line and
use signs $(1,-1,1)$. The contribution of a unit weight to the dual profile at frequency $t$ is

$$\Omega_{11}(it/128) + \Omega_{11}(jt/128) - \Omega_{11}((i+j)t/128) - 1.$$

All eight triples have unequal gaps. Their endpoint separations take only the three values
$18/128$, $19/128$ and $20/128$. For example, the triples with gaps $(2,17)/128$ and
$(9,10)/128$ have the same endpoints but contribute different intermediate radii.
Each contribution vanishes at zero, so the normalization $H(0) \ge 1$ is independent of
the triple weights. The search minimized the constant $B$ by linear programming with
nonnegative triple weights, adding constraints near local minima of the profile.
The final coefficients use denominator $10^{12}$, with $B$ rounded upward to leave room for
the interval estimates.

`CertificateData.lean` records 8 triples and 17 distinct positive radii including the unit radius.
Lean checks the distances, the resulting coefficients, the normalization and the bounds near
zero and on $[1146,\infty)$. The 10 band modules cover $[1,1146]$ with 6,624 intervals.
Their lists give half-widths in units of $1/1024$. Each check bounds the value,
derivative and Taylor remainder across an entire interval. All numerical checks use
`decide +kernel`. The proof requires neither the search software nor a floating-point assumption.

## Architecture & Module Inventory

1. **Measure-Theoretic, Ultraspherical, and Spectral Dual Core**
   - `Statement.lean` and `TruthMines.Core.Geometry.EuclideanPeriodization`: Euclidean space `Space11 = EuclideanSpace ℝ (Fin 11)`, `centeredCube`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, `measurableChromaticNumber`, finite Borel grid-coloring witness (`exists_measurableUnitDistanceColoring`), `measurableChromaticNumber_ge_of_supreme_le`, and compact periodized reduction.
     The same Core module supplies thickened unit-distance separation for compact avoiding sets and embedding onto the eleven-dimensional unit flat torus `UnitAddTorus (Fin 11)`.
   - `SphericalProfiles.lean`: Exact ultraspherical Fourier radial kernels $\Omega_5$, $\Omega_7$, $\Omega_9$, and $\Omega_{11}$, one-dimensional ultraspherical integral representations, asymptotic decay envelopes, the five-step scale-derivative ladder $y\,\Omega_{11}'(y) = 9(\Omega_9(y) - \Omega_{11}(y))$ down to $\cos$, near-origin quadratic-quartic bounds, and scale-invariant $1/y_{\mathrm{lo}}^2$ decaying second-order Taylor remainder bounds.
   - `RotationalAverage.lean`: Eleven-dimensional cap-slice polynomial `capPoly11` and two-vector orthonormal plane-frame integration on $B^{11} \times B^{11}$, identifying rotational averages of $\cos\langle \xi, R(p - q)\rangle$ with $\Omega_{11}(\|p - q\|\,\|\xi\|)$.
   - `SpectralDual.lean`: Parseval autocorrelation expansion on `UnitAddTorus (Fin 11)`, five-rung radial derivative transfer (`tsum_scale_deriv_transfer`), planar hypermetric cut inequality (`PlanarHypermetricCut`, `planarHypermetricCut_spectral_nonneg`), and `unitDistanceSupremeDensity_le_of_dualProfile`.

2. **Pure-Kernel Fixed-Point Verifier, Soundness Bridge, and Band Certificates**
   - `IntervalChecker.lean`: Pure (`Nat`/`Bool`/`List`) fixed-point checker verifying exact rational planar hypermetric cuts via cross-multiplied pairwise distance checks, near-origin positivity on $(0, 1]$, asymptotic tail positivity on $[1146, \infty)$, degree-16 small-argument Horner evaluation of $(\Omega_9, \Omega_{11})$ on $[0, 4)$, homogenized signed rational Bessel evaluation on $[4, \infty)$, and $2^{31}$-scale midpoint-derivative-curvature enclosures at grid scale $1024$.
   - `TrigHornerSoundness.lean` & `IntervalSoundness.lean`: Complete soundness proofs connecting `checkGlobalCert11D`, `evalSinCosNat`, `evalOm5Om7Nat`, `evalOm9Om11Nat`, `checkMidpointAt`, and `checkBandChain` to `dualProfile` against `Mathlib.Analysis.Real.Pi.Bounds`.

## Prior Work & Attribution

- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428 (`arXiv:0808.1822`).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808 (`arXiv:1401.6140`): $m_1(\mathbb{R}^{11}) \le 0.00862918$, $\chi_m(\mathbb{R}^{11}) \ge 116$.
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558 (`arXiv:1804.09099v4`).
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^{11}) \le 7.2303784 \times 10^{-4}$, $\chi(\mathbb{R}^{11}) \ge 1384$.
- **Carson Crocker**, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, Zenodo (Oct 18, 2026), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776): numerical certificate giving $m_1(\mathbb{R}^{11}) \le \frac{335249169}{500000000000} = 0.000670498338$ and $\chi_m(\mathbb{R}^{11}) \ge 1492$.

## Verification

```bash
lake build TruthMines.Results.UnitDistanceDensity11D.Questions
python3 -E -B tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/Results/UnitDistanceDensity11D/*.lean
```
