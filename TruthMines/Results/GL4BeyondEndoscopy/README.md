# Unconditional Beyond Endoscopy Isolation of the Trivial and Principal-Series Spectrum from $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ for $\mathrm{GL}_4(\mathbb{Q})$

## Status (v2 Specification Checkpoint)

This package formalizes the unconditional Beyond Endoscopy Poisson-summation isolation of the
nontempered trivial representation $\mathbf{1}_{\mathrm{GL}_4}$ and the zero-frequency
principal-series contribution $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))$ from
the regular elliptic part $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ of the Arthur–Selberg trace
formula for $\mathrm{GL}_4(\mathbb{Q})$ (advancing Arthur, *Problems for Beyond Endoscopy*,
*Adv. Math.* **327** (2018), §§2–3, Problem III, beyond $\mathrm{GL}_2(\mathbb{Q})$ in Altuğ,
*Compositio Math.* **151** (2015), and $\mathrm{GL}_3(\mathbb{Q})$ in Deng & Espinosa,
`arXiv:2603.21506v2`, Theorem 6, and Lee, `arXiv:2607.03083v1`, Theorem 1.3, while bypassing the
degree-4 non-Gorenstein overorder weight problem of Deng & Espinosa, `arXiv:2608.22431v1`, §1.5,
p. 5).

*(Note: `Statement.lean` and `Statement/Setup.lean` are compiled and verified against
`tools/check_submission.py`; `Solution.lean` is in active formalization and no theorem is claimed
as machine-checked until `Solution.lean` compiles and passes `tools/verify_lean.py`.)*

## Non-Proxy Architecture & Reuse of Known / Repository Inputs

1. **Finite-Place Determinant-Shell Hecke Operator (`LocalHecke 4 v`)**:
   $f_p^{p, k} = p^{-3k/2}\mathbf{1}_{M_{p, k}}$ defined as the Cartan double-coset sum over
   ascending integral weights of degree $k$, with $\mathcal{S}(f_p^{p, k}) = h_k$
   (`MvPolynomial.hsymm k`) proved from `GodementJacquet.sphericalZeta_eq_inv_eulerDen`, yielding
   $\operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_4, p}(f_p^{p, k})) = p^{3k/2}\prod_{j=1}^3\frac{1-p^{-(k+j)}}{1-p^{-j}}$
   and $\operatorname{Tr}(\xi_{\mathrm{GL}_4, p}(f_p^{p, k})) = \binom{k+3}{3}$.
2. **Local Orbital / Ideal-Zeta Identity & Functional Equation (Yun `arXiv:1303.2420`)**:
   Using `Weil.quotientMeasureLCSC` on `FinitePlaceGL 4 v ⧸ centralizer` together with Lagrange
   trace duality $R_q^\vee = P'(\gamma)^{-1} R_q$ for monogenic Gorenstein quartic orders (Yun,
   `arXiv:1303.2420`, Theorems 1.2 & 2.5, Corollary 4.6) and `Idele.classSlice` volume
   normalization, $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ factors into
   $\sum_{\epsilon = \pm 1} \sum_{a \in V_4(\epsilon p^k)} \theta_\infty^\epsilon(p^{-k\bullet/4} a) L^{\mathrm{Yun}}(1, R_{a, \epsilon p^k})$.
3. **Entirity & Global Functional Equation via Aramata–Brauer (`TruthMines.ZetaMultiplicity.Aramata`)**:
   Combining Aramata–Brauer holomorphy of $\zeta_E(s)/\zeta_{\mathbb{Q}}(s)$ (`Aramata.lean`,
   `Continuation.lean`) with the local monogenic functional factors yields unconditional entirity
   and $\Lambda^{\mathrm{Yun}}(s, R_P) = \Lambda^{\mathrm{Yun}}(1 - s, R_P)$ for every irreducible
   monic integer quartic $P$.
4. **Overorder-Free Single-Sum AFE, Swallowtail Smoothing & 3D Poisson Summation**:
   Expanding $L^{\mathrm{Yun}}(1, R_{a, \epsilon p^k}) = \sum_{m \ge 1} C_4(a, \epsilon p^k; m) m^{-s}|_{s=1}$
   directly with Gaussian Mellin cutoff $\widetilde{F}(z) = e^{z^2}/z$ and scale
   $A = |\mathrm{Pol}_4(a, \epsilon p^k)|^\alpha$ ($\alpha \in (0, 1)$) bypasses non-Gorenstein
   quartic overorder decompositions; infinite-order decay of $F(y)$ and $H_{4, r_2}(y)$ as
   $y \to +\infty$ smooths temperate orbital-integral singularities across $\{\mathrm{Pol}_4 = 0\}$,
   and 3D Poisson summation evaluates the zero-frequency series via `HigherRankBeyondEndoscopy`
   ($\mathbb{D}_4(w; p^k)$).
5. **Three-Torus $\mathrm{GL}_4(\mathbb{R})$ Weyl Integration & Residue Isolation**:
   Across $T_{4, 0}$ ($|W|=24$), $T_{2, 1}$ ($|W|=4$), and $T_{0, 2}$ ($|W|=8$), swallowtail
   integrability $\operatorname{Re}(w) > -3/4$ opens $\max(-1, -3/(4\alpha)) < \sigma_1 < -3/4$,
   cancels the $z = -1/2$ and $u = +1/2$ residues identically ($\mathcal{C}_{2, \alpha}^{(4)} = 0$),
   and isolates $\operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_4}(f^{p, k}))$ at $z = 0$ and
   $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))$ at $u = 0$ (where
   $\zeta(0)^3 = -1/8$ flips the sign relative to $\mathrm{GL}_3$).
