# Upper Density of Unit-Distance-Avoiding Sets and Measurable Chromatic Number of $\mathbb{R}^{11}$ (`TruthMines.UnitDistanceDensity11D`)

Let $m_1(\mathbb{R}^{11})$ be the supremum of centered-cube upper densities over all Lebesgue-measurable unit-distance-avoiding sets in $\mathbb{R}^{11}$, and let $\chi_m(\mathbb{R}^{11})$ be the measurable chromatic number of $\mathbb{R}^{11}$. This package gives an unconditional, pure-kernel Lean 4 proof that

$$m_1(\mathbb{R}^{11}) \le \frac{3333}{5000000} = 0.0006666 < \frac{1}{1500} < \frac{335249169}{500000000000},$$

and consequently

$$\chi_m(\mathbb{R}^{11}) \ge 1501.$$

This strictly improves Carson Crocker's October 2026 numerical certificate ($m_1(\mathbb{R}^{11}) \le \frac{335249169}{500000000000} = 0.000670498338$, $\chi_m(\mathbb{R}^{11}) \ge 1492$) and James Davies's October 2026 bound ($m_1(\mathbb{R}^{11}) \le 7.2303784 \times 10^{-4}$, $\chi(\mathbb{R}^{11}) = \chi_m(\mathbb{R}^{11}) \ge 1384$).

## Main Theorems

All headline results are exported by `TruthMines/UnitDistanceDensity11D/MainBound.lean` and registered in `#frontier` via `TruthMines/UnitDistanceDensity11D/Questions.lean`:

- `upperCubeDensity_le_3333_div_5000000`: for every Lebesgue-measurable unit-distance-avoiding set $A \subseteq \mathbb{R}^{11}$,
  $$\overline{d}(A) = \limsup_{L \to \infty} \frac{\operatorname{vol}(A \cap [-L/2, L/2]^{11})}{L^{11}} \le \frac{3333}{5000000}.$$
- `unitDistanceSupremeDensity_le_3333_div_5000000`, `unitDistanceSupremeDensity_lt_one_div_1500`, and `unitDistanceSupremeDensity_lt_6667_div_10000000`:
  $$m_1(\mathbb{R}^{11}) \le \frac{3333}{5000000} = 0.0006666 < \frac{1}{1500} < \frac{6667}{10000000}.$$
- `unitDistanceSupremeDensity_lt_crocker` and `unitDistanceSupremeDensity_lt_davies`: strict improvements over Crocker's rational bound $\frac{335249169}{500000000000}$ and Davies's published bound $0.00072303784$.
- `not_exists_measurableUnitDistanceColoring_of_lt_1501` and `measurableChromaticNumber_ge_1501`: no measurable unit-distance-avoiding coloring of $\mathbb{R}^{11}$ uses fewer than $1501$ colors, and $\chi_m(\mathbb{R}^{11}) \ge 1501$.

## Architecture & Module Inventory

1. **Measure-Theoretic, Ultraspherical, and Spectral Dual Core**
   - `Defs.lean`: Euclidean space `Space11 = EuclideanSpace ℝ (Fin 11)`, `centeredCube`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, `measurableChromaticNumber`, explicit $16^{11}$-color Borel subcube witness (`exists_measurableUnitDistanceColoring`), `measurableChromaticNumber_ge_of_supreme_le`, and compact periodized reduction.
   - `Periodization.lean`: Thickened unit-distance separation for compact avoiding sets and embedding onto the eleven-dimensional unit flat torus `UnitAddTorus (Fin 11)`.
   - `SphericalProfiles.lean`: Exact ultraspherical Fourier radial kernels $\Omega_5$, $\Omega_7$, $\Omega_9$, and $\Omega_{11}$, one-dimensional ultraspherical integral representations, asymptotic decay envelopes, the five-step scale-derivative ladder $y\,\Omega_{11}'(y) = 9(\Omega_9(y) - \Omega_{11}(y))$ down to $\cos$, near-origin quadratic-quartic bounds, and scale-invariant $1/y_{\mathrm{lo}}^2$ decaying second-order Taylor remainder bounds.
   - `RotationalAverage.lean`: Eleven-dimensional cap-slice polynomial `capPoly11` and two-vector orthonormal plane-frame integration on $B^{11} \times B^{11}$, identifying rotational averages of $\cos\langle \xi, R(p - q)\rangle$ with $\Omega_{11}(\|p - q\|\,\|\xi\|)$.
   - `SpectralDual.lean`: Parseval autocorrelation expansion on `UnitAddTorus (Fin 11)`, five-rung radial derivative transfer (`tsum_scale_deriv_transfer`), planar hypermetric cut inequality (`PlanarHypermetricCut`, `planarHypermetricCut_spectral_nonneg`), and `unitDistanceSupremeDensity_le_of_dualProfile`.

2. **Pure-Kernel Fixed-Point Verifier, Soundness Bridge, and Band Certificates**
   - `IntervalChecker.lean`: Zero-import (`Nat`/`Bool`/`List`) fixed-point checker verifying exact rational planar hypermetric cuts via cross-multiplied pairwise distance checks, near-origin positivity on $(0, 1]$, asymptotic tail positivity on $[1008, \infty)$, degree-16 small-argument Horner evaluation of $(\Omega_9, \Omega_{11})$ on $[0, 4)$, homogenized signed rational Bessel evaluation on $[4, \infty)$, and $2^{31}$-scale midpoint-derivative-curvature enclosures at grid scale $1024$.
   - `TrigHornerSoundness.lean` & `IntervalSoundness.lean`: Complete soundness proofs connecting `checkGlobalCert11D`, `evalSinCosNat`, `evalOm5Om7Nat`, `evalOm9Om11Nat`, `checkMidpointAt`, and `checkBandChain` to `dualProfile` against `Mathlib.Analysis.Real.Pi.Bounds`.
   - `CertificateData.lean` and the ten frequency-band certificate modules (`CertificateOriginBand` through `CertificateFarAsymptoticBand`) certify $B = 3333/5000000$ using six rational configurations ($22$ distinct positive rational radii including unit radius): two planar T-shaped Pythagorean four-point configurations and four collinear alternating-weight chains. Lean checks all $6,271$ subintervals covering $[1, 1008]$ with `decide +kernel`.

## Prior Work & Attribution

- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428 (`arXiv:0808.1822`).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808 (`arXiv:1401.6140`): $m_1(\mathbb{R}^{11}) \le 0.00862918$, $\chi_m(\mathbb{R}^{11}) \ge 116$.
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558 (`arXiv:1804.09099v4`).
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^{11}) \le 7.2303784 \times 10^{-4}$, $\chi(\mathbb{R}^{11}) \ge 1384$.
- **Carson Crocker**, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, Zenodo (Oct 18, 2026), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776): numerical certificate giving $m_1(\mathbb{R}^{11}) \le \frac{335249169}{500000000000} = 0.000670498338$ and $\chi_m(\mathbb{R}^{11}) \ge 1492$.
