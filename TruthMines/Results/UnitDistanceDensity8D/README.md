# Upper Density of Unit-Distance-Avoiding Sets and Measurable Chromatic Number of $\mathbb{R}^8$ (`TruthMines.Results.UnitDistanceDensity8D`)

Let $m_1(\mathbb{R}^8)$ be the supremum of centered-cube upper densities over all Lebesgue-measurable unit-distance-avoiding sets in $\mathbb{R}^8$, and let $\chi_m(\mathbb{R}^8)$ be the measurable chromatic number of $\mathbb{R}^8$. This package gives an unconditional, pure-kernel Lean 4 proof that

$$m_1(\mathbb{R}^8) \le \frac{10149}{2000000} = 0.0050745 < \frac{1}{197} < \frac{5575404229}{1000000000000},$$

and consequently

$$\chi_m(\mathbb{R}^8) \ge 198.$$

This strictly improves Carson Crocker's October 2026 numerical certificate ($m_1(\mathbb{R}^8) \le \frac{5575404229}{1000000000000} = 0.005575404229$, $\chi_m(\mathbb{R}^8) \ge 180$), James Davies's October 2026 bound ($m_1(\mathbb{R}^8) \le 0.0057762907$, $\chi(\mathbb{R}^8) = \chi_m(\mathbb{R}^8) \ge 174$), DeCorte–de Oliveira Filho–Vallentin (2022, $m_1(\mathbb{R}^8) \le 0.01520143$, $\chi_m(\mathbb{R}^8) \ge 66$), and Bachoc–Passuello–Thiery (2015, $m_1(\mathbb{R}^8) \le 0.02581$, $\chi_m(\mathbb{R}^8) \ge 39$).

## Main Theorems

All headline results are exported by `TruthMines/Results/UnitDistanceDensity8D/MainBound.lean`, with canonical `Claim.*` statements and proofs in `Statement.lean` and `Solution.lean` (and open follow-up questions in `Questions.lean`):

- `upperCubeDensity_le_10149_div_2000000`: for every Lebesgue-measurable unit-distance-avoiding set $A \subseteq \mathbb{R}^8$,
  $$\overline{d}(A) = \limsup_{L \to \infty} \frac{\operatorname{vol}(A \cap [-L/2, L/2]^8)}{L^8} \le \frac{10149}{2000000}.$$
- `unitDistanceSupremeDensity_le_10149_div_2000000` and `unitDistanceSupremeDensity_lt_one_div_197`:
  $$m_1(\mathbb{R}^8) \le \frac{10149}{2000000} = 0.0050745 < \frac{1}{197}.$$
- `unitDistanceSupremeDensity_lt_crocker` and `unitDistanceSupremeDensity_lt_davies`: strict improvements over Crocker's rational bound $\frac{5575404229}{1000000000000}$ and Davies's bound $0.0057762907$.
- `not_exists_measurableUnitDistanceColoring_of_lt_198` and `measurableChromaticNumber_ge_198`: no measurable unit-distance-avoiding coloring of $\mathbb{R}^8$ uses fewer than $198$ colors, and $\chi_m(\mathbb{R}^8) \ge 198$.

## Architecture & Module Inventory

1. **Measure-Theoretic, Even-Dimensional Bessel, and Spectral Dual Core**
   - `Statement.lean` and `TruthMines.Core.Geometry.EuclideanPeriodization`: Euclidean space `Space8 = EuclideanSpace ℝ (Fin 8)`, `centeredCube`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, `measurableChromaticNumber`, finite Borel grid-coloring witness (`exists_measurableUnitDistanceColoring`), `measurableChromaticNumber_ge_of_supreme_le`, and compact periodized reduction.
     The same Core module supplies thickened unit-distance separation for compact avoiding sets and embedding onto the eight-dimensional unit flat torus `UnitAddTorus (Fin 8)`.
   - `SphericalProfiles.lean`: Even-dimensional ultraspherical Bessel radial kernels $\Omega_6(x) = 8 J_2(x)/x^2$ and $\Omega_8(x) = 48 J_3(x)/x^3$ alongside $\Omega_4(x) = 2 J_1(x)/x$, integral representations against $\sin^4\theta$ and $\sin^6\theta$, alternating Taylor polynomial remainders, the two-step radial scale-derivative ladder $x\,\Omega_8'(x) = 6(\Omega_6(x) - \Omega_8(x))$ and $x\,\Omega_6'(x) = 4(\Omega_4(x) - \Omega_6(x))$, Pohlke $[4, \infty)$ tail bounds, Hankel $M = 3$ WKB envelopes on $[16, \infty)$, and decaying second-order Taylor remainder bounds.
   - `RotationalAverage.lean`: Eight-dimensional cap-slice polynomial `capPoly8` and two-vector orthonormal plane-frame integration on $B^8 \times B^8$, identifying rotational averages of $\cos\langle \xi, \operatorname{rot2D} p\,x_0\,x_1\rangle$ with $\Omega_8(\|\xi\|\,\sqrt{x_0^2 + x_1^2})$.
   - `SpectralDual.lean`: Parseval autocorrelation expansion on `UnitAddTorus (Fin 8)`, two-rung radial derivative transfer (`tsum_scale_deriv_transfer`), planar integer hypermetric cut inequality (`PlanarHypermetricCut`, `planarHypermetricCut_spectral_nonneg`), and `unitDistanceSupremeDensity_le_of_dualProfile`.

2. **Pure-Kernel Fixed-Point Verifier, Bessel-Hankel Soundness Bridge, and Band Certificates**
   - `IntervalChecker.lean`: Zero-Mathlib (`Nat`/`Bool`/`List`) fixed-point checker verifying exact rational planar hypermetric cuts via cross-multiplied pairwise distance checks, near-origin positivity on $(0, 1]$, asymptotic tail positivity on $[1225, \infty)$ ($s_{\mathrm{tail}} = 35$), positive 14-step nested-ratio Horner evaluation (`evalPosHorner` at scale $2^{60}$) of $(J_0, \Omega_4, \Omega_6, \Omega_8)$ on $[0, 16)$, `Nat.sqrt` + Hankel $M = 3$ WKB evaluation on $[16, \infty)$, and $2^{31}$-scale midpoint-derivative-curvature enclosures at grid scale $1024$.
   - `BesselSeriesSoundness.lean`, `BesselHankelSoundness.lean`, `BesselHankelEvalSoundness.lean`, `BesselHornerSoundness.lean`, & `IntervalSoundness.lean`: Complete soundness proofs connecting `evalPosHorner` on $[0, 16)$, `evalHankelLargeFromSinCos8D` / `evalHankelLarge8D` on $[16, \infty)$, `checkGlobalCert8D`, `evalUnitBessel8D`, `evalOm6Om8Nat`, `checkMidpointAt8D`, and `checkBandChain8D` to `dualProfile`.
   - `CertificateData.lean` and the ten frequency-band certificate modules (`CertificateOriginBand` through `CertificateFarAsymptoticBand`) certify $B = 10149/2000000$ using seven exact rational planar hypermetric configurations ($42$ distinct positive rational radii including unit radius): two planar T-shaped Pythagorean four-point configurations, one six-point shared-leg double-Pythagorean planar configuration, and four collinear alternating-weight chains. Lean checks all $2,410$ subintervals covering $[1, 1225]$ with `decide +kernel`.

## Prior Work & Attribution

- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24, [doi:10.1112/S0025579300004903](https://doi.org/10.1112/S0025579300004903).
- **Fernando Mário de Oliveira Filho and Frank Vallentin**, *Fourier analysis, linear programming, and densities of distance avoiding sets in $\mathbb{R}^n$*, *Journal of the European Mathematical Society* **12** (2010), 1417–1428, [arXiv:0808.1822](https://arxiv.org/abs/0808.1822).
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808, [arXiv:1401.6140](https://arxiv.org/abs/1401.6140): $m_1(\mathbb{R}^8) \le 0.02581$, $\chi_m(\mathbb{R}^8) \ge 39$.
- **Maryna S. Viazovska**, *The sphere packing problem in dimension 8*, *Annals of Mathematics* (2) **185** (2017), 991–1015, [doi:10.4007/annals.2017.185.3.7](https://doi.org/10.4007/annals.2017.185.3.7): proves optimality of the $E_8$ sphere packing ($\Delta_8(E_8) = \pi^4 / 384$), yielding the lower bound $m_1(\mathbb{R}^8) \ge 2^{-8}\Delta_8(E_8) = \pi^4 / 98304 \approx 0.00099089$.
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558, [arXiv:1804.09099v4](https://arxiv.org/abs/1804.09099v4): $m_1(\mathbb{R}^8) \le 0.01520143$, $\chi_m(\mathbb{R}^8) \ge 66$.
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, [arXiv:2610.12301](https://arxiv.org/abs/2610.12301) (Oct 8, 2026): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for $d \ge 5$ and obtains $m_1(\mathbb{R}^8) \le 0.0057762907$, $\chi(\mathbb{R}^8) \ge 174$.
- **Carson Crocker**, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, Zenodo (Oct 18, 2026), [doi:10.5281/zenodo.23452776](https://doi.org/10.5281/zenodo.23452776): numerical certificate (`cert_R8.json`) giving $m_1(\mathbb{R}^8) \le \frac{5575404229}{1000000000000} = 0.005575404229$ and $\chi_m(\mathbb{R}^8) \ge 180$.
