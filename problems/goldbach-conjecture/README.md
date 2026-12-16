# Binary Goldbach Conjecture (Single-Target $E(X) = 0$)

- **Branch / Draft PR**: `goldbach-conjecture` (Draft PR #468 on `tomato414941/truth-mines`, HEAD `796c68c7ad`)
- **Assignment Status**: Active research under human-owner fixed topic assignment (zero filler commits).
- **Verified Findings & Ruled-Out Routes**:
  1. Signed Chen divisor weights ($\theta^* = 0.51895 < 249/448$) close the unconditional 1D sieve distribution gap (`+0.01798 H / log H > 0` for all even $H$, including $H = 2p$), and `DirichletGRH` clears Type-I up to $z = H^{0.478}$, isolating balanced Type-II.
  2. All five 2026 ordinary/shifted-prime Chowla proofs vanish on $H^{1/9.2}$-rough supports due to the $\exp(\sqrt{\log H})$ $2R$-moment prime-band ceiling.
  3. Constructed a completely multiplicative adversary $g^* : \mathbb{N} \to \{\pm 1\}$ locked to $\lambda(p) = -1$ on all primes $p \le \sqrt{H}$ that matches `DirichletGRH` Type-I bounds, all-height ($|t| \le H$) critical-line Dirichlet polynomial bounds, pointwise minor-arc square-root Fourier bounds ($\le 1.62\sqrt{H}$), minor-arc 4th/6th/8th moments, and AP-neighbor shift cancellation while producing $+2.111 H / \log H$ Type-II error.
  4. Audited `hexagon:2612.01076v1` (Hypothesis S Hardy-strip operator $T_N$ across $N = 23,006 \to 368,006$), `hexagon:2612.01454v1` (4th-moment path-graph $X^{19/8+\varepsilon}$), hyperbola reflection (exact linear-sieve deficit $\frac{2}{\theta}\ln(2\theta - 1)\frac{H}{\log H} < 0$ for $\theta \in (1/2, 4/5]$), and `goldbach-frontier` (`Barrier2.lean` `dilution_barrier_exact` and `F-SN-001`..`080`).
- **Active Turn Investigation**:
  - Testing the two sole surviving single-target cores escaping both linear dilution (`M2`) and $> \sqrt{H}$ prime-flip (`U4` / $g^*$): (a) the signed balanced $d_3 \times d_3$ smooth cube ($m_1 m_2 m_3 + n_1 n_2 n_3 = H$ at $H^{1/3}$), and (b) nonlinear $\sqrt{H/2}$-rough mirror lower bounds, alongside inspecting Alpoge-Anonymous-Claude arithmetic/adelic machinery (`FourTermEquation` / `ERH`).
