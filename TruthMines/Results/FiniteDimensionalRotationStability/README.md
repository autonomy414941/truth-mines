# Finite-dimensional stability of rotations (Problem 5.1)

This directory gives a complete, self-contained Lean 4 formalization resolving **Problem 5.1** of F. Cabello Sánchez, V. Ferenczi, and B. Randrianantoanina, *On Mazur rotations problem and its multidimensional versions* (*São Paulo J. Math. Sci.*, 2022, [arXiv:2012.08344v2](https://arxiv.org/abs/2012.08344), p. 46), over both $\mathbb{R}$ and $\mathbb{C}$, alongside the preserved explicit $p = 4$ quartic extension obstruction.

## Summary of proved claims

All 7 headline theorems are declared as `Claim.*` propositions in `Statement.lean` and proved 1-to-1 as public theorems in `Solution.lean`:

1. **`Claim.quarticPlaneIsometryExtensionObstruction`** (`QuarticPlanes.lean`, preserved baseline): Explicit binomially weighted planes $J_e, J_o : \mathbb{K}^2 \to \ell_4^3$ forming an isometric pair with every linear extension satisfying $\|T\|^4 \ge 68608/66929$, hence admitting no contractive extension.
2. **`Claim.quarticTensorPowerExtensionGrowth`** (`TensorPowers.lean`, preserved baseline): Explicit rational lower bound $\|T\|^4 \ge (68608/66929)^h$ for any linear extension of $u^{\otimes h}$ on $\ell_4^{3^h}$.
3. **`Claim.orbitDefect_banachMazur_bound`** (`OrbitDefect.lean`, Theorem 1 upper bound): For every nonzero finite-dimensional normed space $X$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ with orbit defect $\delta_X < 1$,
   $$d_{\mathrm{BM}}(X, \ell_2^{\dim X}) \le (1 - \delta_X^2)^{-1/2}.$$
4. **`Claim.orbitDefect_banachMazur_sharp`** (`OrbitDefect.lean`, Theorem 1 sharpness and cutoff $\delta < 1$):
   - Regular $(4j+2)$-gon real normed planes ($j \ge 1$) have positive orbit defects $\delta_X = \sin(\pi/(4j+2)) \to 0$ and achieve exact equality $d_{\mathrm{BM}}(X, \ell_2^2) = (1 - \delta_X^2)^{-1/2}$.
   - Real $\ell_\infty^n$ ($n \ge 1$) satisfies $\delta_{\ell_\infty^n} \le 1$ while $d_{\mathrm{BM}}(\ell_\infty^n, \ell_2^n) = \sqrt{n}$, showing the threshold $\delta < 1$ is sharp.
5. **`Claim.lpSpace_unitVector_transport`** (`WeightedTransport.lean`, Theorem 2 unit-vector transport): For every $1 \le p < \infty$ and any two unit vectors $x, y \in \ell_p^n$ ($\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$), there is an automorphism $T$ with $Tx = y$ and $\max(\|T\|, \|T^{-1}\|) \le 18^{|1 - 2/p|}$ (and $1$ for $p = 2$), via weighted finite-dimensional complex Riesz–Thorin interpolation (`RieszThorin.lean`).
6. **`Claim.lpSpace_subspace_isometry_extension_nonEven`** (`PlotkinRudinExtension.lean`, Theorem 2 subspace extension off even integers): For every $1 \le p < \infty$ with $p \notin \{4, 6, 8, \dots\}$, every linear isometry between subspaces of $\ell_p^n$ extends to an automorphism $T$ of the original finite atomic space $\ell_p^n$ with dimension-free two-sided bound $\max(\|T\|, \|T^{-1}\|) \le 18^{|1 - 2/p|}$ (tending to $1$ as $p \to 2$).
7. **`Claim.problem51_asymptotic_transitivity_counterexample`** (`PlotkinRudinExtension.lean`, Corollary): Negative resolution of Problem 5.1 under $\delta$-asymptotic transitivity: for every $\delta > 0$ and $M > 0$ over both $\mathbb{R}$ and $\mathbb{C}$, there exists a nonzero finite-dimensional normed space $X$ that is $\delta$-asymptotically transitive, admits a norm-1 hyperplane projection, and satisfies $(1+\delta)$-extension of all linear isometries between subspaces of every dimension, yet $d_{\mathrm{BM}}(X, \ell_2^{\dim X}) > M$.

### Provenance and relation to prior literature

- **Project manuscript and formalization history**: Theorems 1 and 2 and the counterexample are recorded in this same project's [earlier informal manuscript at commit `e944c22f28bb`](https://github.com/tomato414941/truth-mines/blob/e944c22f28bbc97852143e8df9ab89959dd65b69/experiments/finite-dimensional-rotation-stability/README.md). The experimental manuscript was subsequently removed from the main tree; the base package README explicitly listed these results under "Not formalized here", and only the two quartic claims had been machine-checked. The present work completes the formalization of that manuscript, not a new proof independently rediscovering it. The earlier public git history is part of the provenance of these results, not a separate external settlement of Problem 5.1.

- **The two alternatives and the remark after Problem 5.1**: Cabello Sánchez–Ferenczi–Randrianantoanina ([arXiv:2012.08344v2](https://arxiv.org/pdf/2012.08344v2), pp. 11 and 46) distinguish dense orbits of genuine linear isometries from exact transport by maps with small two-sided distortion. The counterexample refutes the follow-up remark about a $(1+\delta)$-complemented hyperplane **for the $\delta$-asymptotically transitive alternative only**, even with a norm-one projection and $(1+\delta)$-extension of all subspace isometries. A Hilbertian ultraproduct controls fixed finite-dimensional subspaces, not the global Banach–Mazur distance across unbounded ambient dimensions. Theorem 1 instead proves the affirmative answer for $\delta$-transitive spaces without the additional hyperplane hypothesis.

- **Relation to prior $\ell_p$ isometry extension results**: B. Randrianantoanina, *On isometric stability of complemented subspaces of L_p* ([arXiv:math/9709214](https://arxiv.org/abs/math/9709214), Theorem 1 and Corollary 2), extends subspace isometries for non-even $p$ to an isometry on the $L_p$ space of the generated $\sigma$-subalgebra; the corollary concerns preservation of complementedness. This is not an unrestricted surjective isometric extension on the ambient space. V. Ferenczi, J. López-Abad, B. Mbombo and S. Todorčević, *Amalgamation and Ramsey properties of L_p spaces* ([arXiv:1903.05504](https://arxiv.org/abs/1903.05504), Example 2.8 and footnote 2), treat approximate ultrahomogeneity of $L_p(0,1)$, including a surjective $(1+\varepsilon)$-isomorphism extension attributed to Lusky; Proposition 2.10 contrasts the even-exponent case. Neither cited conclusion is the **exact automorphism extension within the same finite atomic space $\ell_p^n$** with dimension-free two-sided bound $18^{|1 - 2/p|} \to 1$ as $p \to 2$ proved here, by finite atomic Plotkin–Rudin equimeasurability and weighted finite-dimensional Riesz–Thorin interpolation.

- **Related recent progress on the survey**: J. Wu, *Finite-codimensional geometry and nonlinear rigidity in Banach spaces* ([arXiv:2612.43981](https://arxiv.org/abs/2612.43981), 27 December 2026), addresses Problems 5.4, 5.5 and 5.11 of the same survey. Its stated results concern the infinite-dimensional setting and do not settle the finite-dimensional, dimension-uniform Problem 5.1 addressed here.

- **Internal Banach–Mazur distance helper**: `LpBanachMazur.lean` proves the classical Gurarii–Kadets–Matsaev (1966) formula $d_{\mathrm{BM}}(\ell_p^n, \ell_2^n) = n^{|1 - 2/p|/2}$ (`banachMazurDist_lpSpace_eq`) as an internal lemma used by `OrbitDefect.lean` and `PlotkinRudinExtension.lean`.

## Module structure

- `Statement.lean`: Shared Problem 5.1 definitions and all 7 `Claim.*` propositions.
- `Solution.lean`: Exact 1-to-1 public theorem proofs for every `Claim.*`.
- `QuarticPlanes.lean`, `TensorPowers.lean`: Preserved $p = 4$ explicit rational certificate and tensor-power lower bound.
- `RieszThorin.lean`: Hadamard three-lines wrapper (using `Mathlib.Analysis.Complex.Hadamard`) and weighted finite-dimensional complex Riesz–Thorin interpolation for $1 \le p < \infty$.
- `LpBanachMazur.lean`: Internal Banach–Mazur distance helpers, including Gurarii–Kadets–Matsaev `banachMazurDist_lpSpace_eq`.
- `OrbitDefect.lean`: Theorem 1 upper bound (via Auerbach's invariant quadratic form) and sharpness (regular $(4j+2)$-gons and $\ell_\infty^n$ cutoff).
- `WeightedTransport.lean`: Weighted coordinate-to-unit transport and unit-vector transport bound $18^{|1 - 2/p|}$.
- `PlotkinRudinExtension.lean`: Finite atomic Plotkin–Rudin equimeasurability, non-even subspace isometry extension inside $\ell_p^n$, and the Problem 5.1 $\delta$-asymptotic transitivity counterexample.

## Verification

```bash
lake build TruthMines.Results.FiniteDimensionalRotationStability.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/FiniteDimensionalRotationStability/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main
```

All declarations depend only on the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero custom `axiom`, and zero `native_decide`.
