# Upper Density of Unit-Distance-Avoiding Sets in $\mathbb{R}^4$ (`TruthMines.Results.UnitDistanceDensity4D`)

Let $m_1(\mathbb{R}^4)$ be the supremum of centered-cube upper densities over all Lebesgue-measurable sets avoiding distance one. The Lean proof gives

$$m_1(\mathbb{R}^4) \le \frac{447209}{5000000} = 0.0894418 < \frac{44721}{500000} = 0.0894420 < \frac{8964961832167}{10^{14}} < \frac{1}{11},$$

so any cover of $\mathbb{R}^4$ by Lebesgue-measurable unit-distance-avoiding sets requires at least $12$ sets ($\chi_m(\mathbb{R}^4) \ge 12$). The density bound improves the previous repository certificate by $1/5{,}000{,}000$. Crocker already obtained the twelve-color lower bound.

## Main Theorems

All headline results are exported by `TruthMines/Results/UnitDistanceDensity4D/MainBound.lean` with formal statements in `Statement.lean`, proofs in `Solution.lean`, and open follow-up questions in `TruthMines/Results/UnitDistanceDensity4D/Questions.lean`:

- `upperCubeDensity_le_447209_div_5000000`: for every Lebesgue-measurable unit-distance-avoiding set $A \subseteq \mathbb{R}^4$,
  $$\overline{d}(A) = \limsup_{L \to \infty} \frac{\operatorname{vol}(A \cap [-L/2, L/2]^4)}{L^4} \le \frac{447209}{5000000} = 0.0894418.$$
- `unitDistanceSupremeDensity_le_447209_div_5000000`:
  $$m_1(\mathbb{R}^4) = \sup \{\overline{d}(A) : A \subseteq \mathbb{R}^4 \text{ measurable, unit-distance-avoiding}\} \le \frac{447209}{5000000}.$$
- `unitDistanceSupremeDensity_lt_44721_div_500000` and `unitDistanceSupremeDensity_lt_crocker_bound`: strict improvements over the previous rational bound $\frac{44721}{500000} = 0.089442$ (`experiments/four-d-unit-distance-density`) and Carson Crocker's November 2026 rational bound $\frac{8964961832167}{10^{14}} = 0.08964961832167$.
- `measurable_unitDistanceAvoiding_cover_12_le`: every cover $\bigcup_{i=1}^k C_i = \mathbb{R}^4$ by Lebesgue-measurable unit-distance-avoiding sets satisfies $k \ge 12$.

## Architecture & Module Inventory

1. **Measure-Theoretic, Harmonic-Analytic, and Spectral Dual Foundation**
   - `Statement.lean` and `TruthMines.Core.Geometry.EuclideanPeriodization`: Euclidean space `Space4 = EuclideanSpace ℝ (Fin 4)`, centered hypercubes `centeredCube L`, `IsUnitDistanceAvoiding`, `upperCubeDensity`, `unitDistanceSupremeDensity`, and inner-regularity reduction to compact subsets inside a periodized box of side $L + 2$.
     The same Core module embeds the scaled sets in the unit torus; `TruthMines.Core.Geometry.TorusSpectralDual` and `SpectralDual.lean` supply the Fourier coefficient comparison and Parseval identity.
   - `BesselKernels.lean`: Integral definitions of $J_n(x) = \frac{1}{\pi}\int_0^\pi \cos(n\theta - x\sin\theta)\,d\theta$ and the four-dimensional ultraspherical kernel $\Omega_4(x) = \frac{2}{\pi}\int_0^\pi \sin^2\theta \cos(x\cos\theta)\,d\theta$, proving $x\,\Omega_4(x) = 2 J_1(x)$, $\Omega_4(x) = J_0(x) + J_2(x)$, $x\,\Omega_4'(x) = -2 J_2(x)$, and first/second derivative bounds.
   - `RotationalAverage.lean`: Four-dimensional rotational averaging on $S^3 \subset \mathbb{R}^4$ via an explicit orthogonal frame completion (`∫_{S³} e^{i\langle \xi, r u\rangle}\,d\sigma(u) = \Omega_4(r\|\xi\|)$) and differentiation under the periodic autocorrelation integral proving the radial-derivative zero-sum identity (`∑_{n \in \mathbb{Z}^4} |\widehat{1_K}(\xi_n)|^2 \cdot 2 J_2(\|\xi_n\|) = 0`).
   - `SpectralDual.lean`: General dual certificate inequality (`compact_volume_le_of_dualProfile`, `upperCubeDensity_le_of_dualProfile`, `unitDistanceSupremeDensity_le_of_dualProfile`) combining the unit-distance autocorrelation vanishing, the $2 J_2$ radial-derivative constraint, and arbitrary finite valid avoiding cuts.

2. **600-Cell Shell Cut and Pure-Mathlib Bessel-Hankel Analytic Envelopes**
   - `SixHundredCellCert.lean` & `SixHundredCell.lean`: Exact $\mathbb{Z}[\sqrt{5}]$ representation of the $120$-vertex regular 600-cell shell scaled to circumradius $r = 1/\sqrt{3}$ (with edges between pairs at distance $1$), pure-kernel branch-and-bound certificate proving independence number $\alpha = 26$, and realization as a `ValidAvoidingCut` giving $26-120F(1/\sqrt{3})\ge 0$ for the normalized radial autocorrelation $F$.
   - `BesselEnvelopes.lean`: Alternating power-series remainder inequalities for $\Omega_4$, $J_0$, and $J_2$ at arbitrary truncation order $M$; a second-order ODE energy estimate on $[4, \infty)$ ($|J_\nu(x)| \le x^{-1/2}$ for $\nu \in \{1, 2, 3\}$, $|\Omega_4(x)| \le 2 x^{-3/2}$, and decay bounds on $\Omega_4''$ and $J_2''$); and energy estimates for the $M = 3$ Hankel WKB asymptotic bounds $|\sqrt{x}\,J_1(x) - H_1(x)| \le \frac{3}{2\cdot 10^7}$ and $|\sqrt{x}\,J_2(x) - H_2(x)| \le \frac{1}{5\cdot 10^6}$ for all $x \ge 16$.

3. **Pure-Kernel Fixed-Point Verifier, Soundness Bridge, and Frequency-Band Certificates**
   - `IntervalChecker.lean`: Zero-Mathlib (`Nat`/`Bool`/`List`, building on `TruthMines.Core.Verification.KernelFixedPoint`) kernel checker verifying all $21$ rational-coordinate Boolean quadric cuts on $\{0, 1\}^m$, squared-distance cross-multiplication, multiplier aggregation over $W_{\mathrm{DEN}} = 10^{13}$ with the 600-cell shell cut, $2^{48}$-scale enclosures of $r_k$ and $r_k^{-3/2}$, $12$ prefix-truncation radius tiers, $H(0) \ge 1$, $[4096, \infty)$ asymptotic tail positivity, and Rolle second-derivative dyadic interval chains (`2^{48}`-scale 15-term positive even/odd Bessel Horner for $x < 16$ and `2^{31}`-scale range-reduced trigonometric Horner + point-Hankel WKB for $x \ge 16$).
   - `GlobalCertSoundness.lean` & `IntervalSoundness.lean`: Full soundness proofs connecting `checkGlobalData4` and `checkDyadicChain` to `dualProfile` against `Mathlib.Analysis.Real.Pi.Bounds`.
   - `CertificateData.lean` & `Certificate{OriginResonance,SubcriticalShell,HarmonicInterference,IntermediateOscillation,DampedOscillation,PreAsymptotic,AsymptoticTransition,FarAsymptotic}Band.lean`: Exact rational dual certificate data ($B = \frac{447209}{5000000}$, $21$ Boolean cuts + 600-cell shell, $129$ positive radii) and $4,364$ kernel-checked dyadic intervals covering $[0, 4096]$.

## Prior Work & CC BY 4.0 Attribution

- **Evan DeCorte, Fernando Mário de Oliveira Filho, and Frank Vallentin**, *Complete positivity and distance-avoiding sets*, *Mathematical Programming* **191** (2022), 487–558 (`arXiv:1804.09099v4`): $m_1(\mathbb{R}^4) \le 0.09857010$.
- **Christine Bachoc, Alberto Passuello, and Alain Thiery**, *The density of sets avoiding distance 1 in Euclidean space*, *Discrete & Computational Geometry* **53** (2015), 783–808 (`arXiv:1401.6140`): independence number $\alpha = 26$ of the $120$-vertex 600-cell shell at $r^2 = 1/3$.
- **James Davies** proves $\chi(\mathbb{R}^4)=\chi_m(\mathbb{R}^4)$ and derives the radial-derivative constraint for the spectral measure. [Measurable obstructions for unmeasurable colourings](https://arxiv.org/abs/2610.12301).
- **Carson Crocker**, *The chromatic number of $\mathbb{R}^4$ is at least 12*, Zenodo v1.1 (Nov 2, 2026), [Zenodo record](https://doi.org/10.5281/zenodo.23887544): proves $m_1(\mathbb{R}^4) \le \frac{8964961832167}{10^{14}} < \frac{1}{11}$. Two rationalized 4D Boolean cuts in `CertificateData.lean` (derived from `experiments/four-d-unit-distance-density/certificate.json`) are adapted from Crocker's `r4/cert4_ssJ1.json` under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).

## Verification

The earlier rational certificate also verifies the sharper bound when its `constant` field is set to `447209/5000000`. All 129 nonzero-radius coefficients agree exactly with the Lean certificate. The independent Arb checker covers $[0,4096]$ with 4,363 intervals and proves positivity beyond 4,096. The independent Arb checker reference (`experiments/four-d-unit-distance-density/README.md`) is no longer present in the repository.

```bash
lake build TruthMines.Results.UnitDistanceDensity4D.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/Results/UnitDistanceDensity4D/*.lean
python3 -E -B tools/check_submission.py --diff main
```
