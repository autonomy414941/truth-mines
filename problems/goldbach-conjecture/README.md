Status: parked

# Binary Goldbach Conjecture (Single-Target $E(X) = 0$)

- **Branch / Draft PR**: `goldbach-conjecture` (Draft PR #468 on `tomato414941/truth-mines`, HEAD `796c68c7ad`, 27 compiled Lean 4 modules)
- **Handoff Status**: Parked and open for any worker/vendor to resume (`[Lean]` 27 compiled modules on Draft PR #468, HEAD `796c68c7ad`; `[Argument + Computation]` barrier analysis below).
- **Verified Three-Corner Equivalence & Complete Obstruction Atlas**:
  1. **[Lean + Computation + Argument] Corner 1 — Rough Sieve / Buchstab / Chen ($z < \sqrt{H}$ & $\sqrt{H/2}$-Rough Mirror)**:
     - Signed Chen weights ($\theta^* = 0.51895 < 249/448$) give unconditional main term `+0.01798 H / log H > 0` for all even $H$, and `DirichletGRH` clears Type-I up to $z = H^{0.478}$.
     - Blocked at balanced Type-II by completely multiplicative $g^* : \mathbb{N} \to \{\pm 1\}$ ($g^*(p) = -1$ on all $p \le \sqrt{H}$), matching `DirichletGRH` Type-I bounds, all-height ($|t| \le H$) critical-line bounds, pointwise minor-arc square-root cancellation ($\le 1.62\sqrt{H}$), minor-arc 4th/6th/8th moments, and $j=2$ AP-neighbor shift cancellation while producing $+2.111 H / \log H$ error.
     - On the $\sqrt{H/2}$-rough mirror (`F-SN-079`), $W_{++}(a,b) = (1+\lambda(a))(1+\lambda(b)) \ge 0$ vanishes identically along $a + b = H$, forcing $\mathrm{MainTerm}(M; H) \le 0$ for every joint bilinear divisor minorant of level $d_1 d_2 \le H^\Theta$ ($\Theta < 1$).
  2. **[Argument + Computation] Corner 2 — Order-2 Vaughan ($K = 2, z = \sqrt{H}$), Exact Mod-$p$ Character 4th-Moment Deficit & GUE $k=2 > 3/2$ Pole Explosion**:
     - Eliminates $g^*$ and keeps smooth correlations at solved Estermann $d_2 \times d_2$, requiring $z \ge \sqrt{H}$.
     - Dual cutoff $m_2 \le \sqrt{H}$ truncates $84.9\%$ of the $\mathrm{SL}_2(\mathbb{Z})$ Euler-Smith continuant orbit at $H = 32,762$.
     - On $I = (\frac{1}{2}\sqrt{2p}, \sqrt{2p}]$ for $H = 2p$, proved the exact algebraic identity equating $\sum_{m_1 m_2 + n_1 n_2 = 2p} \mu(m_1)\mu(m_2)\mu(n_1)\mu(n_2)$ to $\frac{1}{p-1}(\sum_{\chi^+} |M_I(\chi)|^4 - \sum_{\chi^-} |M_I(\chi)|^4)$ (`0.0394 H - 0.0391 H = +0.0003 H`).
     - Proved why contour-shifting $M_I(\chi) = \frac{1}{2\pi i}\int \frac{\widetilde{w}_I(s)}{L(s,\chi)} ds$ across $\operatorname{Re}(s) = 1/2$ cannot extract the difference: on $\operatorname{Re}(s) < 0$, Euler reflection gives $G_{\mathrm{even}}(s)/G_{\mathrm{odd}}(s) \equiv \tan(\pi s / 2) = i(1 + O(e^{-\pi |t|}))$ (cancelling the odd root-number factor $i$ up to exponentially localized $|t| = O(1)$), while the critical-line zero residues $\widetilde{w}_I(\rho_\chi)/L'(\rho_\chi, \chi)$ hit the Hughes-Keating-O'Connell GUE threshold ($\int_0^1 \delta^{2-2k} d\delta < \infty \iff k < 3/2$), diverging polynomially at the 4th moment $k = 2$ (`E[|P'|^{-4}]` max `4122.7` in 5,000 Haar-CUE trials) unless near-coalescing zero pairs are kept coupled in divided-difference pairs.
  3. **[Argument] Corner 3 — Higher-Order & Affine-Combined Heath-Brown ($K \ge 3, z_K \le H^{1/3}$)**:
     - Linnik-Vandermonde invariant $\sum_{j=3}^K (-1)^{j-1}\binom{K}{j}\binom{j-1}{2} \equiv +1$ for every $K \ge 3$ makes the $(H^{1/3})^3 \times (H^{1/3})^3$ smooth $d_3 \times d_3$ self-dual cube ($X_d^* \equiv X_d$ for $d \in \{1,2,3\}$; `arXiv:2610.10966`) algebraically uncancellable.
- **Next Investigation**:
  - Test **paired divided-difference zero-clustering regularization** on $M_I(\chi)$ (grouping critical-line zeros $\rho_\chi$ into short clusters of width $\Delta \asymp (\log p)^{-1}$ so divided differences of $1/L(s,\chi)$ stay bounded by Cauchy contour integrals on circles of radius $2/\log p$ without $1/L'(\rho)$ blow-up!) and measure whether cluster-level even-vs-odd 4th-moment cancellation is accessible or reproduces the exact $\log p$ Hardy-strip Hilbert-Schmidt deficit of `hexagon:2612.01076v1`.
