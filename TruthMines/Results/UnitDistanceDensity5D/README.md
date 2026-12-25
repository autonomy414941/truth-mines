# Upper Density of Unit-Distance-Avoiding Sets and Exact Bessel Dual Barrier in $\mathbb{R}^5$ (`TruthMines.Results.UnitDistanceDensity5D`)

Let $m_1(\mathbb{R}^5)$ be the supremum of centered-cube upper densities over all Lebesgue-measurable sets avoiding Euclidean distance $1$ in $\mathbb{R}^5$, and let $y_0 \in (3\pi/2, 2\pi)$ (`besselRoot5D` $\approx 5.76345919689455$) be the unique first positive zero of the seven-dimensional spherical Bessel profile $\Omega_7(y) = 15\bigl((3 - y^2)\sin y - 3 y \cos y\bigr)/y^5$. This package establishes the exact closed-form radial-derivative Bessel bound and rational enclosure

$$m_1(\mathbb{R}^5) \le B_5^* := \frac{3\cos y_0}{y_0^2 - 3 + (y_0^2 + 3)\cos y_0} < \frac{2111724251}{50000000000} = 0.04223448502 < \frac{42234949}{10^{9}} < \frac{1}{23},$$

strictly improving James Davies's October 2026 bound $m_1(\mathbb{R}^5) \le 0.042234949$ (`arXiv:2610.12301`) and certifying $\chi_m(\mathbb{R}^5) \ge 24$.

In addition, we prove a machine-checked **minimax duality and SDP/polyhedral barrier theorem** (`isLeast_generalCutDual_besselDualOpt`) explaining why $d = 5$ resists the standard hypermetric and spherical-shell strengthenings used in dimensions $d = 2, 3, 4$ and $d \ge 6$: the closed-form correlation kernel

$$M^*(u, v) = B_5^* F^*(\|u - v\|), \qquad F^*(0) = 1, \quad F^*(r) = w_0 + w_1 \Omega_5(y_0 r) \quad (r > 0),$$

with positive dual weights $(w_0, w_1, w_\infty) = \bigl(\frac{3\cos y_0}{D}, \frac{y_0^2 - 3}{D}, \frac{y_0^2 \cos y_0}{D}\bigr)$ ($D = y_0^2 - 3 + (y_0^2 + 3)\cos y_0$, $w_0 + w_1 + w_\infty = 1$, $w_\infty + w_0 > 1/2$), is symmetric, positive semidefinite, entrywise nonnegative, and zero at $\|u - v\| = 1$, while simultaneously satisfying:

1. **Every arbitrary-arity doubly-nonnegative (`DNN` / Lovász--Schrijver $\vartheta'$) SDP cut** (`dnnCut_dualExpectation_nonneg`),
2. **Every integer hypermetric inequality of arity $m \le 4$ on $\mathbb{R}^5$** (including all planar and spatial 4-point `pythT` cuts, `hypermetric_arity_le_four_dualExpectation_nonneg`) and **every odd-length alternating-chain hypermetric inequality of arity $2k + 1$** (`hypermetric_oddAlternatingChain_pos`),
3. **Every valid 3-point unit-distance-avoiding Boolean quadric polytope ($\mathrm{BQP}_3$) inequality** via an explicit unit-distance-avoiding probability distribution on $\{0, 1\}^3$ matching $M^*$ on every triple in $\mathbb{R}^5$ (`exists_threePoint_avoiding_probDist`, `threePointAvoidingCut_dualExpectation_nonneg`), and
4. **All centered five-dimensional regular-polytope and kissing spherical-shell cuts** (`centeredPolytopeShells5D_strictly_feasible`): the regular 5-simplex ($r = \sqrt{5/12}$), 5-orthoplex and $D_5$ kissing shell ($r = \sqrt{1/2}$), equatorial 600-cell ($r = \sqrt{1/3}$, which strictly improves the radial-derivative bound in $\mathbb{R}^4$ but has slack $120 F^*(\sqrt{1/3}) < 26$ in $\mathbb{R}^5$), 5-demihypercube and 5-cube ($r = \sqrt{5/8}$), and Johnson $J(6, 3)$ shells ($r = \sqrt{3/8}, \sqrt{3/4}$).

Consequently, no finite combination of the two-rung radial-derivative ladder ($\Omega_5, \operatorname{sinc}, \cos$) with any cuts from these four families can push the dual objective below $B_5^* > \frac{4223448501}{10^{11}} > \frac{1}{24}$.

## Main Theorems

All headline claims are stated in `TruthMines/Results/UnitDistanceDensity5D/Statement.lean` and proved in `TruthMines/Results/UnitDistanceDensity5D/Solution.lean` (via `MainBound.lean` and `BesselDualBarrier.lean`):

- `upperCubeDensity_le_besselDualOpt` and `unitDistanceSupremeDensity_le_besselDualOpt`:
  $$\overline{d}(A) \le m_1(\mathbb{R}^5) \le B_5^* = \frac{3\cos y_0}{y_0^2 - 3 + (y_0^2 + 3)\cos y_0}$$
  for every Lebesgue-measurable unit-distance-avoiding set $A \subseteq \mathbb{R}^5$.
- `unitDistanceSupremeDensity_lt_2111724251_div_50000000000` and `unitDistanceSupremeDensity_lt_davies`:
  $$m_1(\mathbb{R}^5) < \frac{2111724251}{50000000000} = 0.04223448502 < \frac{42234949}{10^{9}} = 0.042234949.$$
- `measurableChromaticNumber_ge_24`, `not_exists_measurableUnitDistanceColoring_of_lt_24`, and `measurable_unitDistanceAvoiding_cover_24_le`:
  $$\chi_m(\mathbb{R}^5) \ge 24.$$
- `isLeast_radialDual_besselDualOpt` and `isLeast_generalCutDual_besselDualOpt`: $B_5^*$ is the exact global minimum of both the radial-derivative spectral dual and any cut-augmented spectral dual whose cuts have nonnegative expectation under `dualCorrKernel`.

## Architecture & Module Inventory

1. **Measure-Theoretic, Periodized Torus, and Spherical-Harmonic Foundation**
   - `Statement.lean` & `Defs.lean`: Instantiates `TruthMines.Core.Geometry.EuclideanPeriodization` at $d = 5$ (`Space5`, `centeredCube`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, `measurableChromaticNumber`) and states the `Claim.*` propositions.
   - `Periodization.lean`: Periodic torus projection onto `UnitAddTorus (Fin 5)` with period $L + 2$, fundamental-cube Jacobian identity, and unit-distance autocorrelation vanishing on an open radial neighborhood of $1$.
   - `SphericalProfiles.lean`: Closed-form spherical Bessel profiles $\Omega_5(x) = 3(\sin x - x\cos x)/x^3$ ($= 3 j_1(x)/x$) and $\Omega_7(x) = 15\bigl((3 - x^2)\sin x - 3 x \cos x\bigr)/x^5$ ($= 15 j_2(x)/x^2$), integral representations against $(1 - t^2)$ and $(1 - t^2)^2$ on $[-1, 1]$, power-series bounds near $0$, scale-derivative ladder $\Omega_5 \to \operatorname{sinc} \to \cos$, and $\Omega_5'(x) = -\frac{x}{5}\Omega_7(x)$.
   - `RotationalAverage.lean`: Five-dimensional `O(5)` rotational averaging over `rotDomain` via Gram--Schmidt frame completion, Bochner positive semidefiniteness `omega5_matrix_posSemidef` of $\Omega_5(\rho\,\mathrm{dist}(u_i, u_j))$ on arbitrary finite subsets of $\mathbb{R}^5$, and planar rotational inner-product integration.
   - `SpectralDual.lean`: Connects `rotFrame5D` and the two-rung radial-derivative ladder (`omega5`, `Real.sinc`, `Real.cos`) to `TruthMines.Core.Geometry.TorusSpectralDual` (`compact_volume_le_of_dualProfile`, `upperCubeDensity_le_of_dualProfile`, `unitDistanceSupremeDensity_le_of_dualProfile`).

2. **Exact Bessel-Extremal Profile, Minimax Duality, and Obstruction Theorems**
   - `BesselExtremalProfile.lean`: Existence, uniqueness, and 11-digit rational enclosure ($\frac{57634591968}{10^{10}} < y_0 < \frac{57634591970}{10^{10}}$) of the root $y_0 \in (3\pi/2, 2\pi)$ of $\Omega_7(y_0) = 0$; global minimum theorem $\Omega_5(y_0) \le \Omega_5(t)$ on $\mathbb{R}$; closed-form constant `besselDualOpt` ($B_5^*$) enclosed in $(\frac{4223448501}{10^{11}}, \frac{2111724251}{5 \cdot 10^{10}})$; exact factored derivative
     $$H^{*\prime}(t) = \frac{t}{15}\bigl(B_5^* t^2 - 3(1 + B_5^*)\bigr)\Omega_7(t)$$
     of $H^*(t) = B_5^* + (1 + B_5^*)\Omega_5(t) - 3 B_5^*\operatorname{sinc}(t) + B_5^*\cos(t)$; completing-the-square positivity on $[9, \infty)$; and global nonnegativity $H^*(t) \ge 0$ for all $t \ge 0$ without interval subdivision.
   - `BesselDualBarrier.lean`: Closed-form three-point dual measure $(w_0, w_1, w_\infty)$ on $\{0, y_0, \infty\}$, asymptotic sampling at $t_k = (2k + 1)\pi$, positive semidefiniteness and unit-distance vanishing of `dualCorrKernel`, general cut barrier `generalCutDual_ge_besselDualOpt`, and machine-checked nonnegativity of `dualExpectation` across all `DNN` SDP cuts, all $m \le 4$ integer hypermetric cuts, all odd alternating chains, all 3-point avoiding $\mathrm{BQP}_3$ cuts, and all six centered 5D regular-polytope spherical shells.
   - `MainBound.lean` & `Solution.lean`: Final assembly of density, measurable chromatic, measurable cover, and `IsLeast` minimax theorems proving every `Claim.*` in `Statement.lean`.

## Prior Work & Attribution

- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24 (`https://doi.org/10.1112/S0025579300004903`): classical simplex/configuration upper bounds on $m_1(\mathbb{R}^d)$.
- **Manfred Padberg**, *The boolean quadric polytope: some characteristics, facets and relatives*, *Mathematical Programming* **45** (1989), 139–172: triangle facet characterization of $\mathrm{BQP}_3$.
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808 (`https://arxiv.org/abs/1401.6140`): Fourier/Bessel LP and spherical-shell strengthening framework.
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558 (`https://arxiv.org/abs/1804.09099v4`): completely positive / Boolean-quadric / hypermetric cone hierarchy on $\mathbb{R}^d$.
- **Leonid L. Ivanov and Nadezhda V. Glushkova**, *Upper bounds on the chromatic number of $\mathbb{R}^d$ in low dimensions*, `arXiv:2609.20436` (Sept 17, 2026): proves the best known upper bound $\chi(\mathbb{R}^5) \le 132$.
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, `arXiv:2610.12301` (Oct 8, 2026, `https://arxiv.org/abs/2610.12301`): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for all $d \ge 5$, introduces the radial-derivative spectral ladder, and obtains $m_1(\mathbb{R}^5) \le 0.042234949$ and $\chi(\mathbb{R}^5) \ge 24$.
- **Carson Crocker**, *Improved density bounds for sets avoiding distance 1 in $\mathbb{R}^d$, $d = 6$ to $23$: certificates and checkers*, Zenodo (Oct 18, 2026, `https://doi.org/10.5281/zenodo.23452776`): numerical rationalized certificates for $d = 6 \dots 23$ (leaving $d = 5$ open beyond Davies's radial-derivative bound).

## Verification

All ten Lean modules use pure analytic and algebraic proofs (`0` `sorry`, `0` `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) and compile under `-DwarningAsError=true`.

```bash
lake build TruthMines.Results.UnitDistanceDensity5D.Solution
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/Results/UnitDistanceDensity5D/*.lean
python3 -E -B tools/check_submission.py --diff main
```
