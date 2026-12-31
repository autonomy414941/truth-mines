# Upper Density of Unit-Distance-Avoiding Sets and Measurable Chromatic Number of $\mathbb{R}^7$ (`TruthMines.Results.UnitDistanceDensity7D`)

Let $m_1(\mathbb{R}^7)$ be the supremum of centered-cube upper densities over all Lebesgue-measurable unit-distance-avoiding sets in $\mathbb{R}^7$, and let $\chi_m(\mathbb{R}^7)$ be the measurable chromatic number of $\mathbb{R}^7$. This package gives an unconditional, pure-kernel Lean 4 proof that

$$m_1(\mathbb{R}^7) \le \frac{1143}{125000} = 0.009144 < \frac{1}{109}.$$

This gives $\chi_m(\mathbb{R}^7) \ge 110$. The new density bound still exceeds $1/110$,
so the question of crossing that threshold to exclude 110-color measurable colorings remains open.

The [previous certificate](https://isitsolved.com/journal/2612.01255/unconditional-measurable-unit-distance-density-and-chromatic) gave $0.009165$ as the upper bound on density.
The results here concern Lebesgue-measurable sets and color classes.

## Main theorems

`Statement.lean` declares the claims (`Claim.*`) and `Solution.lean` exports the following results and retains the earlier bounds as corollaries.

- `unitDistanceSupremeDensity_le_1143_div_125000` bounds the supremum over all such avoiding sets.
- `upperCubeDensity_le_1143_div_125000` gives the bound for each individual set.
- `not_exists_measurableUnitDistanceColoring_of_lt_110` excludes every measurable coloring with fewer
  than 110 colors. `measurableChromaticNumber_ge_110` gives the bound on the minimum.

## Finding and checking the certificate

For positive integers $i,j$, place three points at $0,i/75,(i+j)/75$ on a line and
use signs $(1,-1,1)$. The contribution of a unit weight to the dual profile at frequency $t$ is

$$\Omega_{7}(it/75) + \Omega_{7}(jt/75) - \Omega_{7}((i+j)t/75) - 1.$$

Nine triples have unequal gaps, and one has equal gaps $8/75$. Their endpoint separations
take only the three values $15/75$, $16/75$ and $17/75$. For example, the triples with
gaps $(4,12)/75$ and $(8,8)/75$ have the same endpoints but contribute different intermediate radii.
Each contribution vanishes at zero, so the normalization $H(0) \ge 1$ is independent of
the triple weights. The search minimized the constant $B$ by linear programming with
nonnegative triple weights, adding constraints near local minima of the profile.
The final coefficients use denominator $10^{12}$, with $B$ rounded upward to leave room for
the interval estimates.

`CertificateData.lean` records 10 triples and 18 distinct positive radii including the unit radius.
Lean checks the distances, the resulting coefficients, the normalization and the bounds near
zero and on $[512,\infty)$. The 4 band modules cover $[1,512]$ with 6,164 intervals.
Their lists give half-widths in units of $1/1024$. Each check bounds the value,
derivative and Taylor remainder across an entire interval. All numerical checks use
`decide +kernel`. The proof requires neither the search software nor a floating-point assumption.

Each band splits into three parts. `checkBandChain_append` joins their proofs at matching endpoints.

## Architecture & Module Inventory

1. **Measure-Theoretic, Ultraspherical, and Spectral Dual Core**
   - `Statement.lean` and `TruthMines.Core.Geometry.EuclideanPeriodization`: Euclidean space `Space7 = EuclideanSpace ℝ (Fin 7)`, `centeredCube`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, `measurableChromaticNumber`, finite Borel grid-coloring witness (`exists_measurableUnitDistanceColoring`), `measurableChromaticNumber_ge_of_supreme_le`, and compact periodized reduction.
     The same Core module supplies thickened unit-distance separation for compact avoiding sets and embedding onto the seven-dimensional unit flat torus `UnitAddTorus (Fin 7)`.
   - `SphericalProfiles.lean`: Exact ultraspherical Fourier radial kernels $\Omega_5(y) = \frac{3(\sin y - y\cos y)}{y^3}$ (`omega5`) and $\Omega_7(y) = \frac{15((3 - y^2)\sin y - 3y\cos y)}{y^5}$ (`omega7`) for $y \ne 0$, both normalized to $1$ at the origin, one-dimensional integral representations, asymptotic decay envelopes, scale-derivative ladder $y\,\Omega_7'(y) = 5(\Omega_5(y) - \Omega_7(y))$, near-origin quadratic-quartic bounds, and second-order Taylor remainder bounds.
   - `RotationalAverage.lean`: Seven-dimensional cap-slice and two-vector orthonormal plane-frame integration on $B^7 \times B^7$, identifying averages of $\cos\langle \xi, R(p - q)\rangle$ with $\Omega_7(\|p - q\|\,\|\xi\|)$.
   - `SpectralDual.lean`: Parseval autocorrelation expansion on `UnitAddTorus (Fin 7)`, planar hypermetric cut inequality (`PlanarHypermetricCut`, `planarHypermetricCut_spectral_nonneg`), and the general spectral dual density theorem `unitDistanceSupremeDensity_le_of_dualProfile`.

2. **Pure-Kernel Fixed-Point Verifier, Soundness Bridge, and Band Certificates**
   - `IntervalChecker.lean`: Pure (`Nat`/`Bool`/`List`) fixed-point checker verifying exact rational planar hypermetric cuts via cross-multiplied pairwise distance checks, near-origin positivity on $(0, 1]$, asymptotic tail positivity on $[512, \infty)$, and $2^{31}$-scale midpoint-derivative-curvature enclosures across frequency subintervals at grid scale $1024$.
   - `TrigHornerSoundness.lean` & `IntervalSoundness.lean`: Complete soundness proofs connecting `checkGlobalCert7D`, `evalSinCosNat`, `evalOm5Om7Nat`, `checkMidpointAt`, and `checkBandChain` to `dualProfile` against `Mathlib.Analysis.Real.Pi.Bounds`.

## Prior Work & Attribution

- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428 (`arXiv:0808.1822`).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808 (`arXiv:1401.6140`).
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558 (`arXiv:1804.09099v4`): $m_1(\mathbb{R}^7) \le 0.02607820$, $\chi_m(\mathbb{R}^7) \ge 39$.
- **Leonid L. Ivanov and Nadezhda V. Glushkova**, *New upper bounds for the chromatic numbers of Euclidean spaces*, `arXiv:2609.20436` (Sept 17, 2026): $\chi(\mathbb{R}^7) \le 1029$.
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^7) \le 0.010261216$, $\chi(\mathbb{R}^7) \ge 98$.
- **Carson Crocker**, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776) (Oct 18, 2026, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)): certifies $m_1(\mathbb{R}^7) \le \frac{46687388701}{5000000000000} = 0.0093374777402$ and $\chi_m(\mathbb{R}^7) \ge 108$ in Arb (`cert_R7.json`).

## Verification

```bash
lake build TruthMines.Results.UnitDistanceDensity7D.Solution
python3 -E -B tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/Results/UnitDistanceDensity7D/*.lean
```
