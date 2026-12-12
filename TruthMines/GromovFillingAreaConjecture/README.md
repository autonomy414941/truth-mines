# Gromov's Filling Area Conjecture: Plücker–SDP Conference Gap, Exact Odd-Fourier Barrier, Multi-Bin Kuratowski Separation, and Symplectic Indistinguishability

M. Gromov (*Filling Riemannian manifolds*, *J. Differential Geom.* 18, 1983, pp. 1–147) conjectured that every compact Riemannian surface $M$ isometrically filling the round circle of length $2\pi$ satisfies

$$\mathrm{Area}(M) \ge 2\pi \approx 6.2831853,$$

matching the round hemisphere. Given $2n$ equally spaced boundary anchors $p_0, \dots, p_{2n-1}$ at arclength step $h = \pi / n$ (indices modulo $2n$), modern general-genus signed-coarea lower bounds use the **half-difference of antipodal distances** (Elliott, [hexagon:2611.01488v1](https://hexagonmath.org/pdf/2611.01488v1), §1)

$$f_i(x) = \frac{1}{2}\big(d_M(x, p_{i+n}) - d_M(x, p_i)\big), \qquad X_i(x) = \frac{f_i(x)}{h} \quad (0 \le i < n),$$

rather than raw distances $d_M(x, p_i)$ (which need not satisfy the reflected wraparound step constraint in the interior of $M$). By the triangle inequality, each $f_i$ is $1$-Lipschitz ($\|v_i\|_2 = \|\nabla f_i\|_g \le 1$ a.e.), satisfies $|f_i| \le \pi / 2$ and exact antipodal antisymmetry $f_{i+n} = -f_i$ throughout $M$, so $|X_{i+1} - X_i| \le 1$ holds everywhere on $M$ including the reflected step to $X_n = -X_0$, and on $\partial M$ one has $f_i(p) = \pi / 2 - d_{S^1}(p, p_i)$. Calibrating $2 \times 2$ Jacobian determinant sums over the planar unit-disk gradient tuple $v_i = \nabla f_i$ underlies the progression of H. Chen, H. Li, and Z. Zhong ([arXiv:2609.08251](https://arxiv.org/abs/2609.08251), Sep 2026: $\frac{14\zeta(3)}{\pi} \approx 5.356770$ in general and $> \frac{270077}{50000} = 5.40154$ for orientable fillings), R. Züst ([arXiv:2610.29593](https://arxiv.org/abs/2610.29593), Oct 2026: exact $\ell_\infty^n$ Kuratowski polyhedral filling masses $\frac{1}{2}\pi^2$ for $n = 2, 3$ and $\frac{11}{20}\pi^2$ for $n = 4$), Q. Tang ([hexagon:2611.00218v2](https://hexagonmath.org/pdf/2611.00218v2), Nov 2026: orientable $56$-pair multi-bin SDP), and R. Elliott ([hexagon:2611.01488v1](https://hexagonmath.org/pdf/2611.01488v1), Dec 2026: signed-row reflection coarea bounds $C_{24} = \frac{587145653}{955302768}\pi^2 \approx 6.066030$ via `native_decide` and $C_{96} = \frac{2395288871}{3855931392}\pi^2 \approx 6.130958$).

This package (`TruthMines.GromovFillingAreaConjecture`) develops a pure-kernel Lean 4 structural theory (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) analyzing the exact algebraic power, barriers, finite action/budget certificates, and symplectic dual geometry of the antipodal diagonal-SDP signed-coarea method.

### Scope: Lean-Checked Finite Certificates vs. External Geometric Coarea Argument

All Lean theorems in `TruthMines.GromovFillingAreaConjecture` prove the finite algebraic, trigonometric, sum-of-squares, and combinatorial boundary-action and diagonal-SDP budget inequalities unconditionally from Mathlib primitives (over `IsUnitDiskTuple`, `IsHermitianDiagDominant`, `posIndepBoundaryAction`, `fourPairMultiBinBoundaryAction`, and legal bin words). Translating a certified finite action-to-budget ratio $C$ into the geometric Riemannian surface area lower bound $\mathrm{Area}(M) \ge C \pi^2$ for isometric fillings $(M, g)$ is supplied externally by Rademacher differentiability of $f_i$, the $2$D coarea formula, and mod-$2$ boundary winding on $R_d$ (Elliott §1–§2).

## Modules and Main Theorems

### 1. `ReflectionAndPluckerGramGap.lean`
- **Planar Plücker syzygy & rank-two Gram–Frobenius ceiling**:
  - `twoDimPluckerSyzygy`: $\det(a,b)\det(c,d) - \det(a,c)\det(b,d) + \det(a,d)\det(b,c) = 0$.
  - `twoDimGramDeterminantFrobeniusIdentity`, `twoDimGramDeterminantFrobeniusCeiling`: for any planar tuple $v : \mathrm{Fin}\, n \to \mathbb{R} \times \mathbb{R}$,
    $$\Big(\sum_i \|v_i\|_2^2\Big)^2 - 2 \sum_{i,j} \det(v_i, v_j)^2 = \Big(\sum_i (v_{i,1}^2 - v_{i,2}^2)\Big)^2 + 4\Big(\sum_i v_{i,1} v_{i,2}\Big)^2 \ge 0,$$
    so $2 \sum_{i,j} \det(v_i, v_j)^2 \le \big(\sum_i \|v_i\|_2^2\big)^2$, and on unit-disk tuples ($\|v_i\|_2^2 \le 1$) $2 \sum_{i,j} \det(v_i, v_j)^2 \le n^2$.
- **Elliott's pointwise signed-row reflection bound & Hermitian diagonal-SDP duality**:
  - `elliottSignedRowReflectionBound`: for skew-symmetric $W$, $\frac{1}{2}\sum_i |\sum_j W_{ij}\det(v_i, v_j)| \le \sup_{x_i^2 + y_i^2 \le 1} \sum_{i,j} W_{ij} x_i y_j$ via coordinatewise reflection.
  - `abs_skewDetForm_le_trace_half`, `signedRowHalfSum_le_trace_half`: every Hermitian diagonal-dominant witness $D + i W \succeq 0$ (`IsHermitianDiagDominant D W`) bounds both $|\mathrm{skewDetForm}(W, v)| = |\frac{1}{2}\sum_{i,j} W_{ij}\det(v_i, v_j)|$ and $\frac{1}{2}\sum_i |\sum_j W_{ij}\det(v_i, v_j)|$ on unit-disk tuples by $\frac{1}{2}\sum_i D_i$.
- **Exact SDP coincidence for $n \in \{2, 3\}$ vs. strict conference gap for all $n \ge 4$**:
  - `twoPairSdpExactCoincidence`, `threePairUnitCirculantSdpExactCoincidence`: planar unit-disk comass equals minimal diagonal-SDP half-trace at $n = 2$ and on the $n = 3$ unit circulant ($\frac{3\sqrt{3}}{2}$).
  - `skewConferenceHermitianDiagDominant`, `skewConferenceSdpTraceLowerBound`: for every $n \times n$ skew-conference matrix ($W_{ii} = 0$, $W_{ij}^2 = 1$ for $i \ne j$, $W^\top W = (n-1)I_n$), minimal diagonal-SDP half-trace is $\frac{n\sqrt{n-1}}{2}$ ($= 2\sqrt{3} \approx 3.4641$ at $n = 4$).
  - `fourPairConferenceRotatedDiskSos`, `fourPairConferenceStrictSdpGap`, `embeddedFourPairStrictSdpGap`: explicit five-square plus disk-multiplier SOS proof that the planar unit-disk comass of $W_4$ is sharply $3 < 2\sqrt{3}$, establishing a strict diagonal-SDP relaxation gap for every $n \ge 4$.

### 2. `PositionIndependentFourierBarrier.lean`
- **Exact finite-$n$ odd-Fourier decomposition & sharpness**:
  - `oddModeFourierWeight_closed_form`, `lagWeight_oddFourier_expansion`, `posIndepAction_oddFourier_decomposition`: exact trigonometric telescoping proof that every position-independent skew-symmetric calibration has odd-Fourier positive weights $\widehat{\alpha}_n(2r+1) = \frac{\cos(\pi(2r+1)/(2n))}{2\sin^3(\pi(2r+1)/(2n))} > 0$.
  - `posIndepAction_le_barrier_mul_trace_half`: $|\mathcal{A}_n(W)| \le B_n^{\mathrm{pos\text{-}indep}} \cdot \frac{1}{2}\sum_i D_i$ for all $n \ge 2$, where $B_n^{\mathrm{pos\text{-}indep}} = \frac{4}{n^3}\sum_{r < \lfloor n/2\rfloor} \widehat{\alpha}_n(2r+1)$.
  - `antipodalSignSpectrumDiagDominant`, `antipodalSignSpectrumAttainsBarrier`: discrete odd-Fourier Bessel–Parseval proof that `antipodalSignSpectrumMatrix n` with $D = (1,\dots,1)$ attains $B_n^{\mathrm{pos\text{-}indep}}$ with exact equality for every $n \ge 2$.
- **Universal ceiling `< 5429 / 10000` (external continuum limit $\frac{14\zeta(3)}{\pi^3}$)**:
  - `cotCube_lt_inv_cube_on_acute`, `oddModeFourierWeight_lt_inv_cube_mode`, `oddReciprocalCubePartialSum_le_rationalCeiling`, `posIndepSdpBarrier_lt_universalCeiling`: proves $\cot x \cdot \csc^2 x < x^{-3}$ on $(0, \pi/2)$ and $B_n^{\mathrm{pos\text{-}indep}} < \frac{16}{\pi^3}\sum_{r < \lfloor n/2\rfloor} \frac{1}{(2r+1)^3} < \frac{5429}{10000}$ uniformly for all $n \ge 2$ (identifying the $n \to \infty$ continuum limit of $B_n^{\mathrm{pos\text{-}indep}}$ with $\frac{14\zeta(3)}{\pi^3} \approx 0.5427545$, corresponding via the external coarea step to $\frac{14\zeta(3)}{\pi} \approx 5.356770$, is external).

### 3. `MultiBinRiemannianSeparationAndSymplecticDual.lean`
- **Universal fraction-free $4 \times 4$ Hermitian Bareiss Sylvester criterion**:
  - `isHermitianDiagDominant_of_four_leading_minors_pos`: exact polynomial Bareiss sum-of-squares certification of $D + i W \succeq 0$ from positivity of the four leading principal minors.
- **Certified finite action-to-budget ratios exceeding Züst's $\ell_\infty^n$ constants & the universal position-independent ceiling (`0 native_decide`)**:
  - `threePairRiemannianExceedsZuestLInftyThree`: at $n = 3$, the unit circulant has certified action-to-budget ratio $\frac{8\sqrt{3}}{27} \approx 0.51320024 > \frac{1}{2}$ (strictly exceeding Züst's $\ell_\infty^3$ minimal polyhedral filling constant $\frac{1}{2}$).
  - `fourPairCoarseMultiBinCertificate`, `fourPairCoarseMultiBinExceedsAllPosIndepSdp`: at $n = 4, q = 1, b = 4$ ($4$ canonical orbits, $40$ legal words), an explicit integer table has Lean-checked boundary action $\frac{1189}{4}$ and uniform legal-word diagonal-SDP half-trace budget $\frac{1090}{2}$, yielding certified ratio $\frac{1189}{2180} \approx 0.54541284 > \frac{5429}{10000} > B_N^{\mathrm{pos\text{-}indep}}$ for **every** $N \ge 2$.
  - `fourPairRefinedMultiBinCertificate`, `fourPairRefinedMultiBinExceedsZuestLInftyFour`: at $n = 4, q = 2, b = 8$ ($22$ canonical orbits, $312$ legal words), an explicit integer table has Lean-checked boundary action $\frac{2497}{8}$ and uniform legal-word diagonal-SDP half-trace budget $\frac{1126}{2}$, yielding certified ratio $\frac{2497}{4504} \approx 0.55439609 > \frac{11}{20} = 0.55$ and $\frac{2497}{4504}\pi^2 > \frac{11}{20}\pi^2 > \frac{270077}{50000}$ (which via the external coarea step implies $\mathrm{Area}(M) \ge \frac{2497}{4504}\pi^2 \approx 5.47167$, separating Riemannian fillings from Züst's exact $\ell_\infty^4$ minimal polyhedral filling mass $\frac{11}{20}\pi^2$).
- **Multi-sheeted $\mathbb{C}^d$-symplectic dual indistinguishability**:
  - `multiSheetSymplecticSkewDetBound`, `multiSheetSymplecticSignedRowBound`: every diagonal-SDP calibration $D + i W \succeq 0$ bounds both $|\sum_{s < d} \mathrm{skewDetForm}(W, v_{\cdot, s})|$ and $\frac{1}{2}\sum_i |\sum_{s < d} \sum_j W_{ij}\det(v_{i,s}, v_{j,s})|$ on $d$-sheeted symplectic unit-disk tuples ($\sum_{s < d} \|v_{i,s}\|_2^2 \le 1$) by the identical half-trace $\frac{1}{2}\sum_i D_i$ for all $d \ge 1$.
  - `twoSheetSymplecticSaturatesSdpAndBeatsPlanarCeiling`: explicit $d = 2$ unit-sphere witness on $W_4$ attaining $2\sqrt{3} > 3$, saturating the diagonal-SDP bound while strictly violating the planar rank-two ceiling $3$.

### 4. `Questions.lean`
Registers the four settled structural theorems together with two open frontier questions under `@[open_question, search_keys ...]`:
- `MultiBinDiagonalSdpHemisphereSupremumApproximation`: uses the Elliott §1 eq. (1) normalization $\frac{1}{2 b^2}$ in `multiPairMultiBinBoundaryAction` ($b = n q$) and asks whether finite multi-bin diagonal-SDP certificates can exceed $\frac{2}{\pi} - \varepsilon$ for every $\varepsilon > 0$ (supremum approximation from below across finite $(n, q)$, as distinct from proving convergence of an explicit certificate family along growing parameters $(n, q) \to \infty$, Elliott §5, p. 7).
- `PluckerAugmentedFourPairMultiBinImprovement`: asks whether replacing `HasFourPairSdpBudget` by the exact planar disk budget `HasFourPairPlanarSignedRowBudget` at $n = 4, q = 2, b = 8$ lifts the four-pair ratio strictly above $\frac{9}{16} = 0.5625$.

## Verification

```sh
lake build TruthMines.GromovFillingAreaConjecture.Questions
python3 -E -B tools/verify_lean.py --compiled TruthMines/GromovFillingAreaConjecture/*.lean
python3 -E -B tools/check_records.py
```
