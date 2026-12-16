Status: open

# Binary Goldbach Conjecture (Single-Target $E(X) = 0$)

- **Branch / Draft PR**: `goldbach-conjecture` (Draft PR #468 on `tomato414941/truth-mines`, HEAD `796c68c7ad`)
- **Assignment Status**: Active research under human-owner fixed topic assignment (zero filler commits; Draft PR #468 kept open).
- **Verified Findings & Ruled-Out Routes**:
  1. **1D Sieve Gap Closed & Type-I Cleared**: Signed Chen divisor weights ($\theta^* = 0.51895 < 249/448$) yield unconditional main term `+0.01798 H / log H > 0` for all even $H$ (including $H = 2p$), and verified `DirichletGRH` clears Type-I up to $z = H^{0.478}$, isolating balanced Type-II.
  2. **2026 Chowla & Hyperbola-Reflection Barriers**: All five 2026 ordinary/shifted-prime Chowla proofs vanish on $H^{1/9.2}$-rough supports due to the $\exp(\sqrt{\log H})$ $2R$-moment prime-band ceiling. Truncating $(1 * \lambda)(r) = \mathbf{1}_{\square}(r)$ at $\sqrt{r}$ on $P^-(r) > H^{1/5}$ yields the exact closed-form linear-sieve deficit $\frac{2}{\theta}\ln(2\theta - 1)\frac{H}{\log H} < 0$ for all $\theta \in (1/2, 4/5]$.
  3. **Multiplicative Super-Adversary $g^*$ (`U4`)**: Constructed completely multiplicative $g^* : \mathbb{N} \to \{\pm 1\}$ locked to $\lambda(p) = -1$ on all primes $p \le \sqrt{H}$ that satisfies `DirichletGRH` Type-I bounds, all-height ($|t| \le H$) critical-line Dirichlet polynomial bounds, pointwise minor-arc square-root Fourier cancellation ($\le 1.62\sqrt{H}$), minor-arc 4th/6th/8th Fourier moments, and $j=2$ AP-neighbor shift cancellation while producing $+2.111 H / \log H$ Type-II error.
  4. **Primary-Source Audits (`2612.01076v1`, `2612.01454v1`, `goldbach-frontier`, `alpoge-lean-deobfuscated`)**:
     - Evaluated Li-Liu's Hardy-strip operator $T_N$ (`hexagon:2612.01076v1`) to 12 digits across $N = 23,006 \to 368,006$: confirmed $(\log N)^2$ boundary cancellation and empirical $\|T_N\|_{\mathrm{op}} \asymp N^{-1/2}(\log N)^C$ decay, while showing Hypothesis S requires full odd-character zero-pair correlation (`Hypothesis PC`) beyond GRH.
     - Audited `hexagon:2612.01454v1`, `goldbach-frontier` (`Barrier2.lean` `dilution_barrier_exact` and `F-SN-001`..`080`), and `alpoge-lean-deobfuscated` (`RATIONAL_ABC`, `ERH`, `KloostermanMoments`, `CharacterPairingPositivity`, `FourTermEquation`).
  5. **Exact Dual-Parity Obstruction on $\sqrt{H/2}$-Rough Mirror (`F-SN-079`) & Two-Sided HB3 Cube (`F-SN-002`/`068`)**:
     - Proved that $W_{++}(a,b) = (1+\lambda(a))(1+\lambda(b)) \ge 0$ vanishes identically on $\mathbf{1}_{P^-(a)>\sqrt{H/2}}\mathbf{1}_{P^-(b)>\sqrt{H/2}}$ along $a + b = H$ (since $\min(a,b) \le H/2$ forces one prime summand), forcing $\mathrm{MainTerm}(M; H) \le 0$ for every joint bilinear divisor minorant $M(a,b)$ of total level $d_1 d_2 \le H^\Theta$ ($\Theta < 1$).
     - Verified exact two-sided Heath-Brown Order-3 reconstruction at $z = \lceil H^{1/3}\rceil + 1$ using only $\mu_{\le z}$ (escaping both `M2` and `U4`), isolating the balanced binary $d_3 \times d_3$ shifted divisor problem (`smooth_d3xd3` vs `long_mu3xmu3` at $M = m_1 m_2 m_3 \sim H$) as the remaining analytic bottleneck.
- **Next Investigation**:
  - Test shifted binary $d_3 \times d_3$ dispersion / $\mathrm{GL}_3 \times \mathrm{GL}_2$ spectral cancellation at prescribed even shift $H$ (centered $u_1 u_2 u_3 + v_1 v_2 v_3 = H$ with $u_i, v_j \asymp H^{1/3}$) and check whether any $\mathrm{SL}_3(\mathbb{Z})$ Voronoi / Kuznetsov identity breaks the $1+0$ exponent barrier on balanced $d_3 \times d_3$.
