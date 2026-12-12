# Gromov's Filling Area Conjecture: Plücker–SDP Conference Gap, Exact Odd-Fourier Barrier, Multi-Bin Kuratowski Separation, and Symplectic Indistinguishability

M. Gromov (*Filling Riemannian manifolds*, *J. Differential Geom.* 18, 1983, pp. 1–147) conjectured that every compact Riemannian surface $M$ isometrically filling the round circle of length $2\pi$ satisfies

$$\mathrm{Area}(M) \ge 2\pi \approx 6.2831853,$$

matching the round hemisphere. Modern general-genus lower bounds embed $M$ via $n$ equally spaced boundary antipodal distance functions $f_i(x) = d_M(x, p_i)$ ($i \in \mathrm{Fin}\, n$) and calibrate $2\times 2$ Jacobian determinant sums over the planar gradient tuple $v_i = \nabla f_i$ ($\|v_i\|_2 \le 1$), culminating in H. Chen, H. Li, and Z. Zhong ([arXiv:2609.08251](https://arxiv.org/abs/2609.08251), Sep 2026: $\frac{14\zeta(3)}{\pi} \approx 5.356770$ in general and $> \frac{270077}{50000} = 5.40154$ for orientable fillings), R. Züst ([arXiv:2610.29593](https://arxiv.org/abs/2610.29593), Oct 2026: exact $\ell_\infty^n$ Kuratowski polyhedral filling masses $\frac{1}{2}\pi^2$ for $n = 2, 3$ and $\frac{11}{20}\pi^2$ for $n = 4$), Q. Tang ([hexagon:2611.00218v2](https://hexagonmath.org/pdf/2611.00218v2), Nov 2026: orientable $56$-pair multi-bin SDP), and R. Elliott ([hexagon:2611.01488v1](https://hexagonmath.org/2611.01488v1), Dec 2026: signed-row reflection coarea bounds $C_{24} = \frac{587145653}{955302768}\pi^2 \approx 6.066030$ via `native_decide` and $C_{96} = \frac{2395288871}{3855931392}\pi^2 \approx 6.130958$).

This package (`TruthMines.GromovFillingAreaConjecture`) develops a pure-kernel Lean 4 structural theory (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) analyzing the exact power, barriers, and dual geometry of the antipodal diagonal-SDP coarea method.

## Modules and Main Theorems

### 1. `ReflectionAndPluckerGramGap.lean`
- **Planar Plücker syzygy & rank-two Gram–Frobenius ceiling**:
  - `twoDimPluckerSyzygy`: $\det(a,b)\det(c,d) - \det(a,c)\det(b,d) + \det(a,d)\det(b,c) = 0$.
  - `twoDimGramDeterminantFrobeniusIdentity`, `twoDimGramDeterminantFrobeniusCeiling`: for any planar unit-disk tuple $v : \mathrm{Fin}\, n \to \mathbb{R} \times \mathbb{R}$ ($\|v_i\|_2^2 \le 1$),
    $$2 \sum_{i,j} \det(v_i, v_j)^2 = \Big(\sum_i \|v_i\|_2^2\Big)^2 - \|G_{\mathrm{sym}}\|_F^2 \le \frac{1}{2}\Big(\sum_i \|v_i\|_2^2\Big)^2, \qquad 2 \sum_{i,j} \det(v_i, v_j)^2 \le n^2.$$
- **Elliott's signed-row reflection coarea bound & Hermitian diagonal-SDP duality**:
  - `elliottSignedRowReflectionBound`: for skew-symmetric $W$, $\sum_i |\sum_j W_{ij}\det(v_i, v_j)| \le 2 \sup_{\|x_i\|^2 + \|y_i\|^2 \le 1} \sum_{i,j} W_{ij} x_i y_j$ (removing orientability requirements via coordinatewise reflection).
  - `abs_skewDetForm_le_trace_half`, `signedRowHalfSum_le_trace_half`: every Hermitian diagonal-dominant witness $D + i W \succeq 0$ (`IsHermitianDiagDominant D W`) bounds both orientable and nonorientable coarea integrands by $\frac{1}{2}\sum_i D_i$.
- **Exact SDP coincidence for $n \in \{2, 3\}$ vs. strict conference gap for all $n \ge 4$**:
  - `twoPairSdpExactCoincidence`, `threePairUnitCirculantSdpExactCoincidence`: planar unit-disk comass equals minimal diagonal-SDP half-trace at $n = 2$ and on the $n = 3$ unit circulant ($\frac{3\sqrt{3}}{2}$).
  - `skewConferenceHermitianDiagDominant`, `skewConferenceSdpTraceLowerBound`: for every $n \times n$ skew-conference matrix ($W_{ii} = 0$, $W_{ij}^2 = 1$ for $i \ne j$, $W^\top W = (n-1)I_n$), minimal diagonal-SDP half-trace is $\frac{n\sqrt{n-1}}{2}$ ($= 2\sqrt{3} \approx 3.4641$ at $n = 4$).
  - `fourPairConferenceRotatedDiskSos`, `fourPairConferenceStrictSdpGap`, `embeddedFourPairStrictSdpGap`: explicit five-square plus disk-multiplier SOS proof that the planar unit-disk comass of $W_4$ is sharply $3 < 2\sqrt{3}$, establishing a strict diagonal-SDP relaxation gap for every $n \ge 4$.

### 2. `PositionIndependentFourierBarrier.lean`
- **Exact finite-$n$ odd-Fourier decomposition & sharpness**:
  - `oddModeFourierWeight_closed_form`, `lagWeight_oddFourier_expansion`, `posIndepAction_oddFourier_decomposition`: exact trigonometric telescoping proof that every position-independent skew-symmetric calibration has odd-Fourier positive weights $\widehat{\alpha}_n(2r+1) = \frac{\cos(\pi(2r+1)/(2n))}{2\sin^3(\pi(2r+1)/(2n))} > 0$.
  - `posIndepAction_le_barrier_mul_trace_half`: $|\mathcal{A}_n(W)| \le B_n^{\mathrm{pos\text{-}indep}} \cdot \frac{1}{2}\sum_i D_i$ for all $n \ge 2$, where $B_n^{\mathrm{pos\text{-}indep}} = \frac{4}{n^3}\sum_{r < \lfloor n/2\rfloor} \widehat{\alpha}_n(2r+1)$.
  - `antipodalSignSpectrumDiagDominant`, `antipodalSignSpectrumAttainsBarrier`: discrete odd-Fourier Bessel–Parseval proof that `antipodalSignSpectrumMatrix n` with $D = (1,\dots,1)$ attains $B_n^{\mathrm{pos\text{-}indep}}$ with exact equality for every $n \ge 2$.
- **Universal ceiling below $\frac{14\zeta(3)}{\pi^3}$**:
  - `cotCube_lt_inv_cube_on_acute`, `oddModeFourierWeight_lt_inv_cube_mode`, `oddReciprocalCubePartialSum_le_rationalCeiling`, `posIndepSdpBarrier_lt_universalCeiling`: proves $\cot x \cdot \csc^2 x < x^{-3}$ on $(0, \pi/2)$ and $B_n^{\mathrm{pos\text{-}indep}} < \frac{16}{\pi^3}\sum_{r < \lfloor n/2\rfloor} \frac{1}{(2r+1)^3} < \frac{5429}{10000}$ uniformly for all $n \ge 2$ (whose continuum limit is $\frac{14\zeta(3)}{\pi^3} \approx 0.5427545$, corresponding to $\frac{14\zeta(3)}{\pi} \approx 5.356770$).

### 3. `MultiBinRiemannianSeparationAndSymplecticDual.lean`
- **Universal fraction-free $4 \times 4$ Hermitian Bareiss Sylvester criterion**:
  - `isHermitianDiagDominant_of_four_leading_minors_pos`: exact polynomial Bareiss sum-of-squares certification of $D + i W \succeq 0$ from positivity of the four leading principal minors.
- **Riemannian vs. Kuratowski $\ell_\infty^n$ separation & four-pair multi-bin escape (`0 native_decide`)**:
  - `threePairRiemannianExceedsZuestLInftyThree`: at $n = 3$, the unit circulant gives Riemannian ratio $\frac{8\sqrt{3}}{27} \approx 0.51320024 > \frac{1}{2}$, exceeding Züst's $\ell_\infty^3$ minimal polyhedral filling constant $\frac{1}{2}$.
  - `fourPairCoarseMultiBinCertificate`, `fourPairCoarseMultiBinExceedsAllPosIndepSdp`: at $n = 4, q = 1, b = 4$ ($4$ canonical orbits, $40$ legal words), an explicit integer table achieves normalized ratio $\frac{1189}{2180} \approx 0.54541284 > \frac{5429}{10000} > B_N^{\mathrm{pos\text{-}indep}}$ for **every** $N \ge 2$, breaking the universal $\frac{14\zeta(3)}{\pi}$ position-independent barrier at $n = 4$.
  - `fourPairRefinedMultiBinCertificate`, `fourPairRefinedMultiBinExceedsZuestLInftyFour`: at $n = 4, q = 2, b = 8$ ($22$ canonical orbits, $312$ legal words), an explicit integer table achieves normalized ratio $\frac{2497}{4504} \approx 0.55439609 > \frac{11}{20} = 0.55$, giving $\frac{2497}{4504}\pi^2 \approx 5.47167 > \frac{11}{20}\pi^2 > \frac{270077}{50000}$ and strictly exceeding both Züst's exact $\ell_\infty^4$ minimal filling mass and Chen–Li–Zhong's orientable cubic bound.
- **Multi-sheeted $\mathbb{C}^d$-symplectic dual indistinguishability**:
  - `multiSheetSymplecticSkewDetBound`, `multiSheetSymplecticSignedRowBound`: every diagonal-SDP calibration $D + i W \succeq 0$ bounds $d$-sheeted symplectic unit-disk tuples ($\sum_{s < d} \|v_{i,s}\|_2^2 \le 1$) by the identical half-trace $\frac{1}{2}\sum_i D_i$ for all $d \ge 1$.
  - `twoSheetSymplecticSaturatesSdpAndBeatsPlanarCeiling`: explicit $d = 2$ unit-sphere witness on $W_4$ attaining $2\sqrt{3} > 3$, saturating the diagonal-SDP bound while strictly violating the planar rank-two ceiling $3$.

### 4. `Questions.lean`
Registers the four settled structural theorems together with two open frontier questions (`MultiBinDiagonalSdpAsymptoticHemisphereConvergence` and `PluckerAugmentedFourPairMultiBinImprovement`) under `@[open_question, search_keys ...]`.

## Verification

```sh
lake build TruthMines.GromovFillingAreaConjecture.Questions
python3 -E -B tools/verify_lean.py --compiled TruthMines/GromovFillingAreaConjecture/*.lean
python3 -E -B tools/check_records.py
```
