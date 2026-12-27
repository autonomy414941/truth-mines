# Unconditional Beyond Endoscopy Isolation of the Trivial and Principal-Series Spectrum from $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ for $\mathrm{GL}_4(\mathbb{Q})$

## Status (v2 Hardened Specification + Machine-Verified Clause 1 & $m = 2$ Cancellation)

This package formalizes the unconditional Beyond Endoscopy Poisson-summation isolation of the
nontempered trivial representation $\mathbf{1}_{\mathrm{GL}_4}$ and the zero-frequency
principal-series contribution $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))$ from
the regular elliptic part $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ of the Arthur–Selberg trace
formula for $\mathrm{GL}_4(\mathbb{Q})$, extending the isolation identity of Altuğ
(*Compositio Math.* **151** (2015)) for $\mathrm{GL}_2(\mathbb{Q})$ and Deng & Espinosa
(`arXiv:2603.21506v2`, Theorem 6; cf. Lee, `arXiv:2607.03083v1`, Theorem 1.3) for
$\mathrm{GL}_3(\mathbb{Q})$ to $\mathrm{GL}_4(\mathbb{Q})$ (towards Arthur, *Problems for Beyond
Endoscopy*, *Adv. Math.* **327** (2018), §§2–3).

*(Status note: `Statement/Setup.lean`, `Statement.lean`, `NonVacuity.lean` [certifying Clause 1],
and `IntermediatePoleCancel.lean` [certifying Clause 5's $m = 2$ pole cancellation] compile with
`0` errors, `0` warnings, and `0` custom axioms under default settings; downstream modules and
`Solution.lean` remain in active formalization.)*

## Scope, Novelty Boundary & Prior-Art Attribution

* **Bypassing vs. solving quartic overorders**: Deng & Espinosa (`arXiv:2608.22431v1`, §1.5, p. 5)
  ask for explicit recursive overorder invariants in degree $4$ after showing that degree-$4$
  non-Gorenstein overorders break the cubic Dedekind correction formula. Rather than solving that
  overorder recursion problem, this package **bypasses** overorder decompositions by working
  directly with Yun's monogenic order $L$-series $L^{\mathrm{Yun}}(s, R_{a, \epsilon p^k}) =
  J_{R_{a, \epsilon p^k}}(s) / \zeta_{\mathbb{Q}}(s)$ whose coefficients $C_4(a, \epsilon p^k; m)$
  are strictly periodic modulo $m$.
* **Known inputs vs. novel $\mathrm{GL}_4(\mathbb{Q})$ isolation**: Clauses (1)–(4) are included as
  non-vacuity and definition-fidelity witnesses—locking Haar/Weyl normalizations on all three real
  Cartan tori ($T_{4, 0}, T_{2, 1}, T_{0, 2}$), spherical Hecke traces, and the known entirity and
  completed functional equation $\Lambda^{\mathrm{Yun}}(s) = \Lambda^{\mathrm{Yun}}(1 - s)$ for
  monogenic orders (Yun, `arXiv:1303.2420`, Theorems 1.2 & 2.5, Corollary 4.6, combined with
  Aramata–Brauer holomorphy of $\zeta_E(s)/\zeta_{\mathbb{Q}}(s)$ from
  `TruthMines.ZetaMultiplicity.Aramata`). The novel contribution is the unconditional
  $\mathrm{GL}_4(\mathbb{Q})$ spectral isolation identity in Clause (5), including swallowtail
  smoothing across $\{\mathrm{Pol}_4 = 0\}$, joint absolute convergence of the 3D Poisson and
  boundary series, exact $m = 2$ residue cancellation ($\mathcal{C}_{2, \alpha}^{(4)} = 0$), and
  the $(-1)^{4-1}/4 = -1/4$ zero-frequency principal-series trace isolation.
* **Regular elliptic scope & remaining asymptotic terms**: For $\mathrm{GL}_4(\mathbb{Q})$, full
  $I_{\mathrm{ell}}(f^{p, k})$ differs from $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ by
  non-regular elliptic classes (characteristic polynomials $Q(X)^2$ with irreducible quadratic $Q$,
  and central scalar classes when $4 \mid k$). As in Altuğ I ($\mathrm{GL}_2$) and Deng–Espinosa
  Theorem 6 ($\mathrm{GL}_3$), Clause (5) establishes the exact structural isolation identity for
  each $(p, k, \alpha, \sigma_1, \eta, \varepsilon_u, T_0)$ while leaving asymptotic $k \to \infty$
  cancellation estimates on $\Sigma_\alpha^{(4)}(\xi \neq 0)$, $\Sigma_\alpha^{(4)}(f^{p, k})$, and
  $\mathcal{Q}_1, \mathcal{Q}_2$ to subsequent analytic stages.

## Architecture Overview

1. **Admissible Archimedean Test Space & Non-Vacuity (`NonVacuity.lean`)**:
   `IsAdmissibleArchTest4` requires $Z_+$-invariance, `ContDiffOn ℝ ⊤` smoothness on the open
   invertible locus $\{A \in \mathrm{Mat}_4(\mathbb{R}) : \det A \neq 0\}$, and compact support on
   $Z_+ \backslash \mathrm{GL}_4(\mathbb{R})$. `NonVacuity.lean` proves Clause (1) via
   $f_\infty(g) = \chi(\|(\det g)^{-1/4}_{\pm} g - I_4\|_F^2)$.
2. **Exact Local-to-Global Measure Compatibility**:
   `centralizerTamagawaVolume4` (`Idele.classSlice`), `localCentralizerHaar4`
   ($\operatorname{vol}(\mathcal{O}_{E, v}^\times) = 1$), `archCenterQuotientMeasure4`
   ($\operatorname{vol} = 1$), and the three torus quotient measures (`16`, `8π`, `4π^2`, matching
   `Place.dmul` with `dx = 2 • volume` on $\mathbb{C}$) yield exact constant $1$ in the
   Hitchin–Steinberg factorization of $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ and lock both
   $\operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_4, \infty}(f_\infty)) = A_4(0)$ and
   $\operatorname{Tr}(\xi_{\mathrm{GL}_4, \infty}(f_\infty)) = 24 \sum_{\epsilon = \pm 1} \int_{\Omega_{4, 0}(\epsilon)} \mathcal{O}_\infty(b, \epsilon; f_\infty)\, db$.
3. **Swallowtail Smoothing, Joint 3D Poisson Convergence & Residue Isolation (`IntermediatePoleCancel.lean`)**:
   Because $1/\Gamma_{\mathrm{Yun}, r_2}(1 - u)$ is entire, shifting $\operatorname{Re}(u) \to +\infty$
   gives $H_{4, r_2}(y) = O_{\sigma'}(y^{-\sigma'})$ ($\forall \sigma' > 0$). Evaluated at
   $y = M / D(x)^{1 - \alpha}$ and $r = M / D(x)^\alpha$, this simultaneously annihilates temperate
   derivative blowups $|\partial^\beta \theta_\infty^\epsilon| \ll |\mathrm{Pol}_4|^{-C_{|\beta|}}$
   (González et al., *J. Number Theory* **183** (2018), Theorem 4.1) as $D(x) \to 0^+$ and supplies
   arbitrary $M^{-\sigma'}$ decay as $M \to \infty$ for joint absolute summability on
   $\mathbb{N} \times (\mathbb{Z}^3 \setminus \{0\})$. Across $\operatorname{Re}(w) > -3/4$, the
   $z = -1/2$ and $u = +1/2$ poles cancel identically (`IntermediatePoleCancel.lean`), isolating
   $\operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_4}(f^{p, k}))$ at $z = 0$ and
   $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))$ at $u = 0$.
