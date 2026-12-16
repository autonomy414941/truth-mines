Status: open

# Binary Goldbach Conjecture (Single-Target $E(X) = 0$)

- **Branch / Draft PR**: `goldbach-conjecture` (Draft PR #468 on `tomato414941/truth-mines`, HEAD `796c68c7ad`)
- **Assignment Status**: Active research under human-owner fixed topic assignment (zero filler commits; Draft PR #468 kept open).
- **Verified Three-Corner Equivalence & Obstruction Atlas**:
  1. **Corner 1 — Rough Sieve / Buchstab / Chen ($z < \sqrt{H}$ & $\sqrt{H/2}$-Rough Mirror)**:
     - Signed Chen divisor weights ($\theta^* = 0.51895 < 249/448$) give unconditional main term `+0.01798 H / log H > 0` for all even $H$, and `DirichletGRH` clears Type-I up to $z = H^{0.478}$.
     - Blocked at balanced Type-II by completely multiplicative $g^* : \mathbb{N} \to \{\pm 1\}$ ($g^*(p) = -1$ for all $p \le \sqrt{H}$), satisfying `DirichletGRH` Type-I bounds, all-height ($|t| \le H$) critical-line bounds, pointwise minor-arc square-root cancellation ($\le 1.62\sqrt{H}$), minor-arc 4th/6th/8th moments, and $j=2$ AP-neighbor shift cancellation while producing $+2.111 H / \log H$ error.
     - On the $\sqrt{H/2}$-rough mirror (`F-SN-079`), $W_{++}(a,b) = (1+\lambda(a))(1+\lambda(b)) \ge 0$ vanishes identically along $a + b = H$, forcing $\mathrm{MainTerm}(M; H) \le 0$ for every joint bilinear divisor minorant of level $d_1 d_2 \le H^\Theta$ ($\Theta < 1$).
  2. **Corner 2 — Order-2 Vaughan ($K = 2, z = \sqrt{H}$), Continuant Symmetry-Breaking & Exact Even-Odd Character 4th-Moment Identity**:
     - Eliminates $g^*$ and keeps smooth correlations at solved Estermann $d_2 \times d_2$, requiring $z \ge \sqrt{H}$ (fails on $p_1 q_1 q_2$ for $z < \sqrt{H}$).
     - Parameterizing $m_1 m_2 + n_1 n_2 = H$ via Euler-Smith continuants of $H / A = [q_1; \dots, q_r]$ ($A \in (\mathbb{Z}/H\mathbb{Z})^\times$) at the unique $\sqrt{H}$-crossing $j(A)$ satisfies $m_1 A \equiv (-1)^j n_2 \pmod H$ and $n_1 A \equiv (-1)^{j+1} m_2 \pmod H$, but the dual cutoff $m_2 \le \sqrt{H}$ truncates $\approx 85\%$ of the $\mathrm{SL}_2(\mathbb{Z})$ continuant orbit (`13,904 / 16,380 = 84.9%` at $H = 32,762$), breaking modular orbit invariance.
     - Proved the **exact finite algebraic identity** for $H = 2p$ ($p > 3$ prime) on $I = (\frac{1}{2}\sqrt{2p}, \sqrt{2p}]$ (since $2p$ is the unique even multiple of $p$ in $(p, 4p)$):
       $$\sum_{\substack{m_1 m_2 + n_1 n_2 = 2p \\ m_i, n_j \in I,\, (m_i n_j, 2p)=1}} \mu(m_1)\mu(m_2)\mu(n_1)\mu(n_2) \equiv \frac{1}{p-1}\left(\sum_{\chi(-1)=+1} |M_I(\chi)|^4 - \sum_{\chi(-1)=-1} |M_I(\chi)|^4\right),$$
       proving Corner 2's balanced 4-Mobius determinant-$H$ sum is identically the even-minus-odd mod-$p$ character 4th-moment deficit (`0.0394 H - 0.0391 H = +0.0003 H` at $H = 32,762$).
  3. **Corner 3 — Higher-Order & Affine-Combined Heath-Brown ($K \ge 3, z_K \le H^{1/3}$)**:
     - Opening $\mu(m_i)$ inside Corner 2 obeys the Linnik-Vandermonde invariant $\sum_{j=3}^K (-1)^{j-1}\binom{K}{j}\binom{j-1}{2} \equiv +1$ for every $K \ge 3$, making the $(H^{1/3})^3 \times (H^{1/3})^3$ smooth $d_3 \times d_3$ self-dual cube ($X_d^* \equiv X_d$ for $d \in \{1,2,3\}$; `arXiv:2610.10966`) algebraically uncancellable.
- **Next Investigation**:
  - Audit whether **character-parity functional-equation root-number asymmetry** (comparing $\sum_{\chi^+} |M_I(\chi)|^4$ vs $\sum_{\chi^-} |M_I(\chi)|^4$ via the differing gamma factors $\Gamma(s/2)$ vs $\Gamma((s+1)/2)$ in the approximate functional equation of $(1/L(s,\chi))^2$ at length $I \asymp \sqrt{2p}$!) produces cancellation or vanishes to leading order per `F-SN-052`/`F-SN-053`.
