# Upper Density of Unit-Distance-Avoiding Sets and Exact Bessel Dual Barrier in $\mathbb{R}^5$ (`TruthMines.UnitDistanceDensity5D`)

Let $m_1(\mathbb{R}^5)$ be the supremum of centered-cube upper densities over all Lebesgue-measurable sets avoiding Euclidean distance $1$ in $\mathbb{R}^5$, and let $y_0 \in (3\pi/2, 2\pi)$ (`besselRoot5D` $\approx 5.76345919689455$) be the unique first positive zero of the seven-dimensional spherical Bessel profile $\Omega_7(y) = 15\bigl((3 - y^2)\sin y - 3 y \cos y\bigr)/y^5$. This package establishes the exact closed-form radial-derivative Bessel bound and rational enclosure

$$m_1(\mathbb{R}^5) \le B_5^* := \frac{3\cos y_0}{y_0^2 - 3 + (y_0^2 + 3)\cos y_0} < \frac{2111724251}{50000000000} = 0.04223448502 < \frac{42234949}{10^{9}} < \frac{1}{23},$$

strictly improving James Davies's October 2026 bound $m_1(\mathbb{R}^5) \le 0.042234949$ (`arXiv:2610.12301`) and certifying $\chi_m(\mathbb{R}^5) \ge 24$.

The minimax theorem `isLeast_generalCutDual_besselDualOpt` applies to several families of additional constraints. The closed-form correlation kernel

$$M^*(u, v) = B_5^* F^*(\|u - v\|), \qquad F^*(0) = 1, \quad F^*(r) = w_0 + w_1 \Omega_5(y_0 r) \quad (r > 0),$$

with positive dual weights $(w_0, w_1, w_\infty) = \bigl(\frac{3\cos y_0}{D}, \frac{y_0^2 - 3}{D}, \frac{y_0^2 \cos y_0}{D}\bigr)$ ($D = y_0^2 - 3 + (y_0^2 + 3)\cos y_0$, $w_0 + w_1 + w_\infty = 1$, $w_\infty + w_0 > 1/2$), is symmetric, positive semidefinite, entrywise nonnegative, and zero at $\|u - v\| = 1$, while simultaneously satisfying:

1. **Every arbitrary-arity doubly-nonnegative (`DNN` / Lovász--Schrijver $\vartheta'$) SDP cut** (`dnnCut_dualExpectation_nonneg`),
2. **Every pure integer hypermetric inequality** $Z(Z-1)\ge0$ on any finite tuple of points in $\mathbb R^5$, with arbitrary integer coefficients and no restriction on their sum (`hypermetricCut5D_dualExpectation_nonneg`),
3. **Every valid 3-point unit-distance-avoiding Boolean quadric polytope ($\mathrm{BQP}_3$) inequality** via an explicit unit-distance-avoiding probability distribution on $\{0, 1\}^3$ matching $M^*$ on every triple in $\mathbb{R}^5$ (`exists_threePoint_avoiding_probDist`, `threePointAvoidingCut_dualExpectation_nonneg`), and
4. **All centered five-dimensional regular-polytope and kissing spherical-shell cuts** (`centeredPolytopeShells5D_strictly_feasible`): the regular 5-simplex ($r = \sqrt{5/12}$), 5-orthoplex and $D_5$ kissing shell ($r = \sqrt{1/2}$), equatorial 600-cell ($r = \sqrt{1/3}$, which strictly improves the radial-derivative bound in $\mathbb{R}^4$ but has slack $120 F^*(\sqrt{1/3}) < 26$ in $\mathbb{R}^5$), 5-demihypercube and 5-cube ($r = \sqrt{5/8}$), and Johnson $J(6, 3)$ shells ($r = \sqrt{3/8}, \sqrt{3/4}$).

Consequently, no finite combination of the two-rung radial-derivative ladder ($\Omega_5, \operatorname{sinc}, \cos$) with any cuts from these four families can push the dual objective below $B_5^* > \frac{4223448501}{10^{11}} > \frac{1}{24}$.

## Main Theorems

Import `TruthMines.UnitDistanceDensity5D.MainBound` for the density and minimax theorems. `Questions.lean` registers the main questions in `#frontier`.

- `upperCubeDensity_le_besselDualOpt` and `unitDistanceSupremeDensity_le_besselDualOpt`:
  $$\overline{d}(A) \le m_1(\mathbb{R}^5) \le B_5^* = \frac{3\cos y_0}{y_0^2 - 3 + (y_0^2 + 3)\cos y_0}$$
  for every Lebesgue-measurable unit-distance-avoiding set $A \subseteq \mathbb{R}^5$.
- `unitDistanceSupremeDensity_lt_2111724251_div_50000000000` and `unitDistanceSupremeDensity_lt_davies`:
  $$m_1(\mathbb{R}^5) < \frac{2111724251}{50000000000} = 0.04223448502 < \frac{42234949}{10^{9}} = 0.042234949.$$
- `twentyFour_le_measurableChromaticNumber`, `not_exists_measurableUnitDistanceColoring_of_lt_twentyFour`, and `measurable_unitDistanceAvoiding_cover_twentyFour_le`:
  $$\chi_m(\mathbb{R}^5) \ge 24.$$
- `isLeast_radialDual_besselDualOpt` and `isLeast_generalCutDual_besselDualOpt`: $B_5^*$ is the exact global minimum of both the radial-derivative spectral dual and any cut-augmented spectral dual whose cuts have nonnegative expectation under `dualCorrKernel`.

## Why every integer hypermetric cut passes

Write $Z=\sum_i b_i X_i$ with $b_i\in\mathbb Z$. The kernel assigns $X_i$ the first moment $B_5^*$ and $X_i X_j$ the second moment $M^*(p_i,p_j)$. Under this linear evaluation, $E(b)$ denotes the value of $Z(Z-1)$. No joint distribution on an arbitrary number of indicators is assumed.

**Reduction.** Group equal points and sum their weights. This preserves $E(b)$ and $S=\sum_i b_i$. Compute $Q=\sum_i b_i^2$ **after** grouping. For nonnegative weights all cut coefficients are nonnegative. Otherwise the spectral estimate gives

$$E(b)/B_5^*\ \ge\ w_\infty Q+w_0S^2-S\ \ge\ 0.4675(Q-S)+0.0422S^2-0.5325S.$$

Each $b_i(b_i-1)$ is a nonnegative even integer. A negative weight contributes at least two. At $Q-S\ge4$ the final quadratic is strictly positive by completing the square. At $Q-S=2$ a negative weight must be $-1$ and the remaining nonzero weights must all be $+1$. The other possibility for a contribution of two, a $+2$, belongs to the nonnegative case. The bound is still positive at $S\le2$ and $S\ge11$.

**The eight profiles.** Translate the negative point to zero. Write $x_i=r_i e_i$ for the $k=S+1$ positive points, with $\|e_i\|=1$, and put $f(r)=w_0+w_1\Omega_5(y_0r)$ even at $r=0$. The diagonal of $F^*$ is still $1$. `Hypermetric.one_negative` proves the strict inequality

$$2\sum_i f(r_i)<2+\sum_{i\ne j} f(\|x_i-x_j\|)$$

for every $1\le k\le11$. This covers $S=3,\dots,10$ simultaneously. The sum on the right counts ordered pairs.

**Certificate.** At radius $r_i$ choose four real numbers $(a_i,b_i',c_i,u_i)$ by linear interpolation of `Hypermetric.rows` in `HypermetricGrid.lean`, in millionths. With $t=\langle e_i,e_j\rangle$ and $C=0.921193$, the two bounds are

$$\begin{aligned}
 f(\|x_i-x_j\|)&\ge u_i+u_j+a_i a_j+b_i'b_j't+c_i c_j(5t^2-1)/4,\\
 f(r_i)&<\frac{2-C^2}{2k}+(k-1)u_i+C a_i-\frac{a_i^2+(b_i')^2+c_i^2}{2}.
\end{aligned}$$

Sum the first bound over distinct indices. The two angular terms have nonnegative sums over **all** ordered pairs by the Gram matrices of $e_i$ and $e_i e_i^\top-I/5$. Removing their diagonals costs $\sum_i((b_i')^2+c_i^2)$. The second bound cancels the diagonal costs and the $u_i$ terms, leaving the nonnegative square $(\sum_i a_i-C)^2$.

The numerical search linearized these two bounds around trial coefficients and solved successive linear programs for small changes to the coefficients and $C$. Lean checks the rounded certificate independently. The grid consists of $i/30$ for $0\le i<60$ and a final row for every $r\ge2$. Lean verifies the radial samples by alternating Taylor bounds and every unordered pair of rows, including equal rows, by integer arithmetic.

For positive fixed radii the cosine is affine in the squared distance $z$. The angular coefficients vanish at zero and in the last row. The sampled pair bound has margin $0.0016$. Concavity of $f(\sqrt z)-2z^2$ and a bound on the quadratic term leave at least $0.00098$ between consecutive samples, spaced at most $1/30$ apart in $z$. Positivity on two parallel increments bounds the radial interpolation error by $0.00049$ per radius. This fits the two-point margin and leaves strict slack in the one-point margin of $0.00050$.

**Scope.** `hypermetricCut5D_dualExpectation_nonneg` allows all finite tuples, including coincidences. `hypermetricCut5D_dualExpectation_pos_of_negative` gives strict positivity for distinct points with any negative weight. `isLeast_integerHypermetricDual_besselDualOpt` shows that the exact minimum with any finite list of these cuts remains $B_5^*$. This settles the five-dimensional pure hypermetric obstruction suggested by the numerical results in [Crocker's note, sections 2 and 5](https://doi.org/10.5281/zenodo.23452776). It gives no improvement to the density bound and leaves other Boolean quadric cuts open.

The separate moment theorem `shiftedHypermetric5D_dualExpectation_nonneg` includes $(Z-t)(Z-t-1)$ for every integer $t$. For $t\ge1$ put $x=B_5^*S$. The grouped estimate $w_\infty Q\ge0.46S$ gives a lower bound $(x-t-0.27)^2+0.46t-0.27^2$. Negative shifts reduce to nonnegative shifts by $(Z,t)\mapsto(-Z,-t-1)$. The `IsLeast` theorem concerns the homogeneous cut dual, which has no separate constant term for a shifted inequality.

## Architecture & Module Inventory

1. **Measure-Theoretic, Periodized Torus, and Spherical-Harmonic Foundation**
   - `Defs.lean`: Instantiates `TruthMines.Core.EuclideanPeriodization` at $d = 5$ (`Space5`, `centeredCube`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, `IsMeasurableUnitDistanceColoring`, `measurableChromaticNumber`).
   - `Periodization.lean`: Periodic torus projection onto `UnitAddTorus (Fin 5)` with period $L + 2$, fundamental-cube Jacobian identity, and unit-distance autocorrelation vanishing on an open radial neighborhood of $1$.
   - `SphericalProfiles.lean`: Closed-form spherical Bessel profiles $\Omega_5(x) = 3(\sin x - x\cos x)/x^3$ ($= 3 j_1(x)/x$) and $\Omega_7(x) = 15\bigl((3 - x^2)\sin x - 3 x \cos x\bigr)/x^5$ ($= 15 j_2(x)/x^2$), integral representations against $(1 - t^2)$ and $(1 - t^2)^2$ on $[-1, 1]$, power-series bounds near $0$, scale-derivative ladder $\Omega_5 \to \operatorname{sinc} \to \cos$, and $\Omega_5'(x) = -\frac{x}{5}\Omega_7(x)$.
   - `RotationalAverage.lean`: Five-dimensional `O(5)` rotational averaging over `rotDomain` via Gram--Schmidt frame completion, Bochner positive semidefiniteness `omega5_matrix_posSemidef` of $\Omega_5(\rho\,\mathrm{dist}(u_i, u_j))$ on arbitrary finite subsets of $\mathbb{R}^5$, and planar rotational inner-product integration.
   - `SpectralDual.lean`: Connects `rotFrame5D` and the two-rung radial-derivative ladder (`omega5`, `Real.sinc`, `Real.cos`) to `TruthMines.Core.TorusSpectralDual` (`compact_volume_le_of_dualProfile`, `upperCubeDensity_le_of_dualProfile`, `unitDistanceSupremeDensity_le_of_dualProfile`).

2. **Exact Bessel-Extremal Profile, Minimax Duality, and Obstruction Theorems**
   - `BesselExtremalProfile.lean`: Existence, uniqueness, and 11-digit rational enclosure ($\frac{57634591968}{10^{10}} < y_0 < \frac{57634591970}{10^{10}}$) of the root $y_0 \in (3\pi/2, 2\pi)$ of $\Omega_7(y_0) = 0$; global minimum theorem $\Omega_5(y_0) \le \Omega_5(t)$ on $\mathbb{R}$; closed-form constant `besselDualOpt` ($B_5^*$) enclosed in $(\frac{4223448501}{10^{11}}, \frac{2111724251}{5 \cdot 10^{10}})$; exact factored derivative
     $$H^{*\prime}(t) = \frac{t}{15}\bigl(B_5^* t^2 - 3(1 + B_5^*)\bigr)\Omega_7(t)$$
     of $H^*(t) = B_5^* + (1 + B_5^*)\Omega_5(t) - 3 B_5^*\operatorname{sinc}(t) + B_5^*\cos(t)$; completing-the-square positivity on $[9, \infty)$; and global nonnegativity $H^*(t) \ge 0$ for all $t \ge 0$ without interval subdivision.
   - `BesselDualBarrier.lean` proves the general cut barrier, the spectral estimate, and preservation of expectation and coefficient sum under grouping. It also contains the original low-arity, chain, DNN and shell results.
   - `HypermetricProfile.lean` and `HypermetricSamples.lean` bound the continuous radial profile and verify the rational samples. `HypermetricGrid.lean` stores the coefficients and integer tests. `HypermetricPairs.lean` checks the 1,891 row pairs in the kernel.
   - `HypermetricAngles.lean`, `HypermetricInterpolation.lean` and `HypermetricFeatures.lean` extend the certificate to all angles and radii. `HypermetricSum.lean` sums it over directions. `HypermetricBarrier.lean` proves the unconditional integer and shifted results.
   - `MainBound.lean` & `Questions.lean`: Final assembly of density, measurable chromatic, measurable cover, and `IsLeast` minimax theorems, plus `@[open_question]` frontier declarations.

## Prior Work & Attribution

- **D. G. Larman and C. A. Rogers**, *The realization of distances within sets in Euclidean space*, *Mathematika* **19** (1972), 1–24 (`https://doi.org/10.1112/S0025579300004903`): classical simplex/configuration upper bounds on $m_1(\mathbb{R}^d)$.
- **Manfred Padberg**, *The boolean quadric polytope: some characteristics, facets and relatives*, *Mathematical Programming* **45** (1989), 139–172: triangle facet characterization of $\mathrm{BQP}_3$.
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808 (`https://arxiv.org/abs/1401.6140`): Fourier/Bessel LP and spherical-shell strengthening framework.
- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558 (`https://arxiv.org/abs/1804.09099v4`): completely positive / Boolean-quadric / hypermetric cone hierarchy on $\mathbb{R}^d$.
- **Leonid L. Ivanov and Nadezhda V. Glushkova**, *Upper bounds on the chromatic number of $\mathbb{R}^d$ in low dimensions*, `arXiv:2609.20436` (Sept 17, 2026): proves the best known upper bound $\chi(\mathbb{R}^5) \le 132$.
- **James Davies**, *Measurable obstructions for unmeasurable colourings*, `arXiv:2610.12301` (Oct 8, 2026, `https://arxiv.org/abs/2610.12301`): proves $\chi(\mathbb{Q}^d) = \chi(\mathbb{R}^d) = \chi_m(\mathbb{R}^d)$ for all $d \ge 5$, introduces the radial-derivative spectral ladder, and obtains $m_1(\mathbb{R}^5) \le 0.042234949$ and $\chi(\mathbb{R}^5) \ge 24$.
- **Carson Crocker**, [*Improved density bounds for sets avoiding distance 1*](https://doi.org/10.5281/zenodo.23452776), Zenodo, October 2026. Inequality (H) in the accompanying draft allows unrestricted integer weights. Section 5 reports unsuccessful searches for violations in dimensions 5, 9, 13 and 17 and proposes an explanation involving mass at infinity.

## Verification

The finite computations use `decide +kernel`. A cold build of `HypermetricPairs` can take several minutes. The compiled verifier checks the theorem dependencies against the standard Lean axioms.

```bash
lake build TruthMines.UnitDistanceDensity5D.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/UnitDistanceDensity5D/*.lean
python3 -E -B tools/check_submission.py --diff main
```
