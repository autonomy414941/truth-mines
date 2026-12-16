Status: open

# Binary Goldbach Conjecture (Single-Target $E(X) = 0$)

- **Branch / Draft PR**: `goldbach-conjecture` (Draft PR #468 on `tomato414941/truth-mines`, HEAD `796c68c7ad`)
- **Assignment Status**: Active research under human-owner fixed topic assignment (zero filler commits; Draft PR #468 kept open).
- **Verified Findings & Complete Three-Corner Obstruction Synthesis**:
  1. **Corner 1 — Rough Sieve / Buchstab / Chen ($z < \sqrt{H}$ & $\sqrt{H/2}$-Rough Mirror)**:
     - Signed Chen divisor weights ($\theta^* = 0.51895 < 249/448$) give unconditional main term `+0.01798 H / log H > 0` for all even $H$, and `DirichletGRH` clears Type-I up to $z = H^{0.478}$.
     - Blocked at balanced Type-II by the completely multiplicative adversary $g^* : \mathbb{N} \to \{\pm 1\}$ ($g^*(p) = -1$ for all $p \le \sqrt{H}$), which satisfies `DirichletGRH` Type-I bounds, all-height ($|t| \le H$) critical-line bounds, pointwise minor-arc square-root cancellation ($\le 1.62\sqrt{H}$), minor-arc 4th/6th/8th moments, and $j=2$ AP-neighbor shift cancellation while producing $+2.111 H / \log H$ error.
     - Even at roughness $z = \sqrt{H/2}$ (`F-SN-079`), $W_{++}(a,b) = (1+\lambda(a))(1+\lambda(b)) \ge 0$ vanishes identically on all $\sqrt{H/2}$-rough pairs along $a + b = H$, forcing $\mathrm{MainTerm}(M; H) \le 0$ for every joint bilinear divisor minorant of level $d_1 d_2 \le H^\Theta$ ($\Theta < 1$).
  2. **Corner 2 — Order-2 Two-Sided Vaughan ($K = 2, z = \sqrt{H}$)**:
     - Eliminates $g^*$ and keeps smooth correlations at solved Estermann $d_2 \times d_2$, and requires $z \ge \sqrt{H}$ (for any $z < \sqrt{H}$, $K=2$ fails on integers $p_1 q_1 q_2 < H$ with $p_1 \le z < q_1 \le q_2$).
     - At $z = \sqrt{H}$, $(2,2)_{\mathrm{long}}$ (`+2.40 H` vs `R(H) = +1.32 H` at $H = 32,762$) isolates the balanced 4-Mobius determinant-$H$ core $m_1 m_2 + n_1 n_2 = H$ ($m_i, n_j \in [\frac{1}{2}\sqrt{H}, \sqrt{H}]$), whose incidence matrix $(m_1, n_1) \leftrightarrow (m_2, n_2)$ is a partial permutation matrix (all nonzero singular values $= 1$, Parseval ceiling $0.181 H$).
  3. **Corner 3 — Higher-Order & Affine-Combined Heath-Brown ($K \ge 3, z_K \le H^{1/3}$) — Closed Loop**:
     - Opening $\mu(m_i)$ inside Corner 2 via any order $K \ge 3$ (or any affine combination $\sum_{K \ge 3} \alpha_K \mathrm{HB}_K(n; z_K)$ with $\sum \alpha_K = 1$) obeys the exact Linnik-Vandermonde identity $\sum_{j=r+1}^K (-1)^{j-1}\binom{K}{j}\binom{j-1}{r} = (-1)^r$ for all $K \ge r+1$. At $r = 2$ (three proper smooth factors $1_{>1} * 1_{>1} * \log_{>1}$), the coefficient is identically $+1$ for every $K \ge 3$, proving no affine combination of Heath-Brown identities can cancel the balanced $(H^{1/3})^3 \times (H^{1/3})^3$ smooth $d_3 \times d_3$ cube.
     - On $(H^{1/3})^3 \times (H^{1/3})^3$, both $\delta$-method + $\mathrm{GL}_3 \times \mathrm{GL}_3$ Voronoi ($\frac{H^2}{Q^4}\sqrt{Q^2 A^* B^*} \equiv H^1$ for all $Q$) and $\mathrm{GL}_d$ Voronoi modulo $q = y_1 y_2 \asymp H^{2/3}$ ($X_d^* = q^d / X_d \equiv X_d$ for $d \in \{1,2,3\}$; cf. `arXiv:2610.10966`) sit at exact scale-invariant self-dual fixed points.
- **Next Investigation**:
  - Audit **non-convolution / spectral zero-pair cancellation mechanisms** (`Hypothesis PC` off-diagonal odd-character zero-pair correlation mod $H$ in `hexagon:2612.01076v1`, and $\mathrm{SL}_2(\mathbb{Z})$ Gauss-class / Kloosterman bilinear cancellation when grouping $(m_1, n_1)$ in $m_1 m_2 + n_1 n_2 = H$ by reduction to $\mathrm{PSL}_2(\mathbb{Z})$ orbits of determinant $H$ weighted by $\mu(m_1)\mu(m_2)\mu(n_1)\mu(n_2)$).
