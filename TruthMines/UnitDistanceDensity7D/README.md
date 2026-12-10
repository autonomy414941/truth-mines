# Upper Density of Unit-Distance-Avoiding Sets and Measurable Chromatic Number of $\mathbb{R}^7$ (`TruthMines.UnitDistanceDensity7D`)

Let $m_1(\mathbb{R}^7)$ be the supremum of centered-cube upper densities over all Lebesgue-measurable unit-distance-avoiding sets in $\mathbb{R}^7$, and let $\chi_m(\mathbb{R}^7)$ be the measurable chromatic number of $\mathbb{R}^7$. This package gives an unconditional, pure-kernel Lean 4 proof that

$$m_1(\mathbb{R}^7) \le \frac{1833}{200000} = 0.009165 < \frac{917}{100000} = 0.009170 < \frac{1}{109} < \frac{46687388701}{5000000000000},$$

and consequently

$$\chi_m(\mathbb{R}^7) \ge 110.$$

This strictly improves Carson Crocker's October 2026 numerical certificate ($m_1(\mathbb{R}^7) \le \frac{46687388701}{5000000000000} = 0.0093374777402$, $\chi_m(\mathbb{R}^7) \ge 108$) and James Davies's October 2026 bound ($m_1(\mathbb{R}^7) \le 0.010261216$, $\chi(\mathbb{R}^7) = \chi_m(\mathbb{R}^7) \ge 98$).

## Main Theorems

All headline results are exported by `TruthMines/UnitDistanceDensity7D/MainBound.lean` and registered in `#frontier` via `TruthMines/UnitDistanceDensity7D/Questions.lean`:

- `upperCubeDensity_le_1833_div_200000` and `upperCubeDensity_le_917_div_100000`: for every Lebesgue-measurable unit-distance-avoiding set $A \subseteq \mathbb{R}^7$,
  $$\overline{d}(A) = \limsup_{L \to \infty} \frac{\operatorname{vol}(A \cap [-L/2, L/2]^7)}{L^7} \le \frac{1833}{200000} < \frac{917}{100000}.$$
- `unitDistanceSupremeDensity_le_1833_div_200000`, `unitDistanceSupremeDensity_lt_917_div_100000`, and `unitDistanceSupremeDensity_le_917_div_100000`:
  $$m_1(\mathbb{R}^7) \le \frac{1833}{200000} = 0.009165 < \frac{917}{100000}.$$
- `unitDistanceSupremeDensity_lt_crocker` and `unitDistanceSupremeDensity_lt_davies`: strict improvements over Crocker's rational bound $\frac{46687388701}{5000000000000}$ and Davies's published bound $0.010261216$.
- `not_exists_measurableUnitDistanceColoring_of_lt_110` and `measurableChromaticNumber_ge_110`: no measurable unit-distance-avoiding coloring of $\mathbb{R}^7$ uses fewer than $110$ colors, and $\chi_m(\mathbb{R}^7) \ge 110$.

## Architecture & Module Inventory

1. **Measure-Theoretic, Ultraspherical, and Spectral Dual Core**
   - `Defs.lean`: Euclidean space `Space7 = EuclideanSpace ℝ (Fin 7)`, `centeredCube`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, `measurableChromaticNumber`, explicit $16^7$-color Borel subcube witness (`exists_measurableUnitDistanceColoring`), `measurableChromaticNumber_ge_of_supreme_le`, and compact periodized reduction.
   - `Periodization.lean`: Thickened unit-distance separation for compact avoiding sets and embedding onto the seven-dimensional unit flat torus `UnitAddTorus (Fin 7)`.
   - `SphericalProfiles.lean`: Exact ultraspherical Fourier radial kernels $\Omega_5(y) = \frac{3(\sin y - y\cos y)}{y^3}$ (`omega5`) and $\Omega_7(y) = \frac{15((3 - y^2)\sin y - 3y\cos y)}{y^5}$ (`omega7`) for $y \ne 0$, both normalized to $1$ at the origin, one-dimensional integral representations, asymptotic decay envelopes, scale-derivative ladder $y\,\Omega_7'(y) = 5(\Omega_5(y) - \Omega_7(y))$, near-origin quadratic-quartic bounds, and second-order Taylor remainder bounds.
   - `RotationalAverage.lean`: Seven-dimensional cap-slice and two-vector orthonormal plane-frame integration on $B^7 \times B^7$, identifying averages of $\cos\langle \xi, R(p - q)\rangle$ with $\Omega_7(\|p - q\|\,\|\xi\|)$.
   - `SpectralDual.lean`: Parseval autocorrelation expansion on `UnitAddTorus (Fin 7)`, planar hypermetric cut inequality (`PlanarHypermetricCut`, `planarHypermetricCut_spectral_nonneg`), and the general spectral dual density theorem `unitDistanceSupremeDensity_le_of_dualProfile`.

2. **Pure-Kernel Fixed-Point Verifier, Soundness Bridge, and Band Certificates**
   - `IntervalChecker.lean`: Zero-import (`Nat`/`Bool`/`List`) fixed-point checker verifying exact rational planar hypermetric cuts via cross-multiplied pairwise distance checks, near-origin positivity on $(0, 1]$, asymptotic tail positivity on $[336, \infty)$, and $2^{31}$-scale midpoint-derivative-curvature enclosures across frequency subintervals at grid scale $1024$.
   - `TrigHornerSoundness.lean` & `IntervalSoundness.lean`: Complete soundness proofs connecting `checkGlobalCert7D`, `evalSinCosNat`, `evalOm5Om7Nat`, `checkMidpointAt`, and `checkBandChain` to `dualProfile` against `Mathlib.Analysis.Real.Pi.Bounds`.
   - `CertificateData.lean` and the four band modules certify $B = 1833/200000$ using the $18$ distinct positive pairwise distances of four configurations and the unit radius. One configuration consists of four planar points. The other three consist of $5$, $9$, and $7$ collinear points. Lean checks all $2,687$ subintervals covering $[1,336]$ with `decide +kernel`.

## Prior Work & Attribution

- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428 (`arXiv:0808.1822`).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808 (`arXiv:1401.6140`).
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558 (`arXiv:1804.09099v4`): $m_1(\mathbb{R}^7) \le 0.02607820$, $\chi_m(\mathbb{R}^7) \ge 39$.
- **Leonid L. Ivanov and Nadezhda V. Glushkova**, *New upper bounds for the chromatic numbers of Euclidean spaces*, `arXiv:2609.20436` (Sept 17, 2026): $\chi(\mathbb{R}^7) \le 1029$.
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^7) \le 0.010261216$, $\chi(\mathbb{R}^7) \ge 98$.
- **Carson Crocker**, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776) (Oct 18, 2026, [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)): certifies $m_1(\mathbb{R}^7) \le \frac{46687388701}{5000000000000} = 0.0093374777402$ and $\chi_m(\mathbb{R}^7) \ge 108$ in Arb (`cert_R7.json`). The four-cut certificate lowers this density bound by $0.0001724777402$ and crosses $1/109$ to establish $\chi_m(\mathbb{R}^7) \ge 110$.

## Verification

```bash
lake build TruthMines.UnitDistanceDensity7D.MainBound TruthMines.UnitDistanceDensity7D.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/UnitDistanceDensity7D/*.lean
python3 -E -B tools/check_submission.py --diff main --check-frontier
```
