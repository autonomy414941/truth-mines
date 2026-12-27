# Unconditional Beyond Endoscopy Isolation of the Trivial and Principal-Series Spectrum for $\mathrm{GL}_4(\mathbb{Q})$

## Status (Proposed Specification & Blueprint Checkpoint)

This package targets the unconditional Beyond Endoscopy Poisson-summation isolation of the
nontempered trivial representation $\mathbf{1}_{\mathrm{GL}_4}$ and the zero-frequency
principal-series contribution $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))$ from
the regular elliptic part $I_{\mathrm{ell}}^{\mathrm{reg}}(f^{p, k})$ of the Arthur–Selberg trace
formula for $\mathrm{GL}_4(\mathbb{Q})$ (advancing Arthur, *Problems for Beyond Endoscopy*,
*Adv. Math.* **327** (2018), §§2–3, Problem III, and resolving the degree-4 overorder obstruction
posed in Deng & Espinosa, `arXiv:2608.22431v1`, §1.5, p. 5, beyond $\mathrm{GL}_2(\mathbb{Q})$ in
Altuğ, *Compositio Math.* **151** (2015), and $\mathrm{GL}_3(\mathbb{Q})$ in Deng & Espinosa,
`arXiv:2603.21506v2`, Theorem 6, and Lee, `arXiv:2607.03083v1`, Theorem 1.3).

*(Note: `Statement.lean` and `Solution.lean` are in active formalization; no theorem is yet claimed
as machine-checked until `Solution.lean` compiles and passes `tools/verify_lean.py`.)*

## Six-Link Non-Proxy Proof Architecture on `TruthMines.Core`

1. **Finite-Place Determinant-Shell Hecke Operator (`LocalHecke 4 v`)**:
   $f_p^{p, k} = p^{-3k/2}\mathbf{1}_{M_{p, k}}$ defined directly as the Cartan double-coset sum
   over ascending integral weights of degree $k$, with $\mathcal{S}(f_p^{p, k}) = h_k$
   (`MvPolynomial.hsymm k`) proved non-tautologically from
   `GodementJacquet.sphericalZeta_eq_inv_eulerDen`, yielding the genuine representation traces
   $\operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_4, p}(f_p^{p, k})) = p^{3k/2}\prod_{j=1}^3\frac{1-p^{-(k+j)}}{1-p^{-j}}$
   and $\operatorname{Tr}(\xi_{\mathrm{GL}_4, p}(f_p^{p, k})) = \binom{k+3}{3}$.
2. **Non-Archimedean Orbital Integral = Yun Ideal-Zeta Special Value (`WeilDoubleCoset`)**:
   Using `Weil.quotientMeasureLCSC` and `Weil.indicator_lintegral_eq_supported_tsum` on
   `FinitePlaceGL 4 v ⧸ centralizer`, the genuine $p$-adic orbital integral equals
   $q^{-3 r_q / 2 + \delta_q} (J_{R_{\gamma, q}}(s)/\zeta_{E_\gamma, q}(s))|_{s=1}$, combining with
   $\operatorname{vol}(\gamma) = |D_{E_\gamma}|^{1/2} \operatorname{Res}_{s=1}\zeta_{E_\gamma}(s)$
   (`Idele.classSlice`, `CodifferentHaar`) to produce $\theta_\infty^\epsilon(p^{-kj/4} a) L^{\mathrm{Yun}}(1, R_{a, \epsilon p^k})$.
3. **Monogenic Gorenstein Local Functional Equation (`Yun Thm. 2.5`)**:
   Lagrange trace duality $R_q^\vee = P'(\gamma)^{-1} R_q$ induces the exact lattice involution
   $\Lambda \mapsto (R_q :_{E_q} \Lambda) = P'(\gamma)\Lambda^\vee$, giving
   $P_{R, q}(t) = (q t^2)^{\delta_q} P_{R, q}((q t)^{-1})$ via 1D local Tate duality (`Arith.Thesis`).
4. **Unconditional Entirity & Global Functional Equation of Quartic $L^{\mathrm{Yun}}(s, R_P)$**:
   Every transitive subgroup $G \le S_4$ ($C_4, V_4, D_4, A_4, S_4$) has 1D-monomial permutation
   complement $\operatorname{Ind}_{G \cap S_3}^G(\mathbf{1}) \ominus \mathbf{1}_G$ (at $G = S_4$,
   $\mathrm{Std}_3 \cong \operatorname{Ind}_{D_4}^{S_4}(\psi)$), factoring $\zeta_E(s)/\zeta_{\mathbb{Q}}(s)$
   into nontrivial entire `CFT.Hecke` $L$-functions (`ExtendedRiemannHypothesis.classFieldTheory`).
5. **Overorder-Free Single-Sum AFE, Boundary Completion & 3D Poisson Summation**:
   Expanding $L^{\mathrm{Yun}}(1, R_{a, \epsilon p^k}) = \sum_{m \ge 1} C_4(a, \epsilon p^k; m) m^{-s}|_{s=1}$
   with Gaussian Mellin cutoff $\widetilde{F}(z) = e^{z^2}/z$ and scale $A = |\mathrm{Pol}_4(a, \epsilon p^k)|^\alpha$
   ($0 < \alpha < 1$) bypasses non-Gorenstein quartic overorders completely; parabolic Iwasawa
   descent gives temperate derivative bounds across $\{\mathrm{Pol}_4 = 0\}$, and mod-$m$
   periodicity yields 3D Poisson summation with zero-frequency series $\mathbb{D}_4(w; p^k)$.
6. **Three-Torus $\mathrm{GL}_4(\mathbb{R})$ Weyl Integration & Complete Zero-Mode Residue Isolation**:
   Across $T_{4, 0}$ ($|W|=24$), $T_{2, 1}$ ($|W|=4$), and $T_{0, 2}$ ($|W|=8$), swallowtail
   integrability $\operatorname{Re}(w) > -3/4$ opens $\max(-1, -3/(4\alpha)) < \sigma_1 < -3/4$ for
   all $\alpha \in (0, 1)$, cancels the $z = -1/2$ and $u = +1/2$ residues identically across all
   three real tori, and isolates $\operatorname{Tr}(\mathbf{1}_{\mathrm{GL}_4}(f^{p, k}))$ at $z = 0$
   and $-\frac{1}{4}\operatorname{Tr}(\xi_{\mathrm{GL}_4}(f^{p, k}))$ at $u = 0$ (supported strictly
   on the split chamber $\Omega_{4, 0}^\epsilon$).
