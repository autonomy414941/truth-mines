# NavierStokesLeiLinRadius

Machine-checked bounds on the critical Lei–Lin bilinear convective constant (on $\mathbb{R}^3$ and
$\mathbb{T}^3$) and on the global mild regularity threshold in $\mathcal{X}^{-1}(\mathbb{T}^3)$ for
$\mathcal{X}^1(\mathbb{T}^3)$ initial data of the 3D incompressible Navier–Stokes equations

$$\partial_t u - \mu \Delta u + \mathbb{P}[(u \cdot \nabla) u] = 0, \qquad \nabla \cdot u = 0$$

in the critical Fourier-$L^1$ scale $\mathcal{X}^s$ introduced by Lei and Lin
(*Comm. Pure Appl. Math.* 64 (2011), 1297–1304) on $\mathbb{R}^3$, adapted to
$\mathbb{T}^3 = (\mathbb{R} / 2\pi\mathbb{Z})^3$ by Ambrose, Lopes Filho, and Nussenzveig Lopes
(`arXiv:2205.12383`), and sharpened on $\mathbb{R}^3$ by Dascaliuc, Pham, and Thomann (*Trans. Amer.
Math. Soc.* 377 (2024), 2335–2365) and Zhang and Liu (`arXiv:2612.05338v1`).

## Literature Progression and Scope Comparison

Under unit-normalized Fourier convolution $(\hat{u} * \hat{u})(\xi) = \int_{\mathbb{R}^3} \hat{u}(\eta) \otimes \hat{u}(\xi - \eta)\,d\eta$
on $\mathbb{R}^3$ and Fourier series $u(x) = \sum_{k \in \mathbb{Z}^3} \hat{u}_k e^{i k \cdot x}$
on $\mathbb{T}^3 = (\mathbb{R} / 2\pi\mathbb{Z})^3$ (note that conventions with a $(2\pi)^{-3}$
prefactor in the continuous Fourier transform scale the $\mathbb{R}^3$ norm threshold by
$(2\pi)^3$):

| Reference | Domain & Initial-Data Space | Bilinear Constant $C$ | Unit-Normalized $\mathcal{X}^{-1}$ Threshold $R_\mu$ |
|---|---|---|---|
| Lei & Lin (2011) | $\mathbb{R}^3$, $u_0 \in \mathcal{X}^{-1}(\mathbb{R}^3)$ | $1$ | $\mu$ |
| Ambrose, Lopes Filho & Nussenzveig Lopes (`arXiv:2205.12383`, Thm. 1) | $\mathbb{T}^3$, $u_0 \in \mathcal{X}^{-1}(\mathbb{T}^3)$ | Unspecified $C > 0$ (Bae space-time contraction) | Unspecified sufficiently small $\varepsilon_0 > 0$ (direct transfer of Lei–Lin $C = 1$ gives $\mu$) |
| Dascaliuc, Pham & Thomann (2024) | $\mathbb{R}^3$, $u_0 \in \mathcal{X}^{-1}(\mathbb{R}^3)$ | $\frac{1}{2} = 0.5$ | $2\,\mu$ |
| Zhang & Liu (`arXiv:2612.05338v1`, Dec 2026) | $\mathbb{R}^3$, $u_0 \in \mathcal{X}^{-1}(\mathbb{R}^3)$ | $\frac{2}{3\sqrt{3}} \approx 0.384900$ | $\frac{3\sqrt{3}}{2}\,\mu \approx 2.598076\,\mu$ |
| **This package (`SolenoidalTensorDuality`, `LacunaryTwoArcLowerBound`, `GlobalMildRegularity`)** | Bilinear upper bound on **$\mathbb{R}^3$ & $\mathbb{T}^3$**; lacunary lower bound & PDE mild regularity on **$\mathbb{T}^3$, $u_0 \in \mathcal{X}^1(\mathbb{T}^3)$** | **$\frac{11}{32} = 0.34375$** ($C_{\mathrm{opt}}(\mathbb{T}^3) \ge \frac{3}{25} + \frac{18}{25\sqrt{13}} > 0.31969$) | **$\frac{32}{11}\,\mu \approx 2.909091\,\mu$** on $\mathbb{T}^3$ for smoother data $u_0 \in \mathcal{X}^1(\mathbb{T}^3)$ |

## Main Results and Checked Scopes

1. **Negative Answer to Zhang & Liu's `2 / (3 √3)` Integrated-Ratio Question via
   Solenoidal Tensor Duality** (`SolenoidalCertificateEngine.lean`, `SolenoidalCertificatePart1.lean`,
   `SolenoidalCertificatePart2.lean`, `SolenoidalCertificateSoundness.lean`,
   `SolenoidalTensorDuality.lean`):
   - Zhang and Liu (`arXiv:2612.05338v1`, Propositions 3 & 4) proved the sharp *single-pair* bound
     $H(p, q; a, b) \le \frac{2}{3\sqrt{3}} W(p, q)\|a\|_2 \|b\|_2$, attained at unequal orthogonal
     frequencies $|p| = \sqrt{2}|q|$, $p \perp q$ with asymmetric polarizations
     $a \perp \operatorname{span}(p, q)$ and $b \parallel p$ (for instance $p = e_1$,
     $q = e_2 / \sqrt{2}$, $a = e_3$, $b = e_1$, where $H = 1 / \sqrt{6}$ and
     $W = 3 / (2\sqrt{2})$), and explicitly asked in §2 Remark and §3 whether the integrated
     bilinear ratio $\|\mathcal{N}(u)\|_{\mathcal{X}^{-1}} / (\|u\|_{\mathcal{X}^{-1}} \|u\|_{\mathcal{X}^1})$
     can approach $C_* = \frac{2}{3\sqrt{3}}$.
   - Because reaching $C_*$ on $(p, q)$ requires asymmetric frequency-polarization roles
     ($a \perp \operatorname{span}(p, q)$ while $b \parallel p$), a single velocity field $u$ cannot
     align all interacting pairs into the single-pair extremal geometry simultaneously. Introducing
     the traceless symmetric $3 \times 3$ outer-product dual tensor
     $$M(p, a)_{i,j} = \frac{9}{70}\!\left(\hat{p}_i \hat{p}_j - \frac{\delta_{ij}}{3}\right) - \frac{29}{100}\!\left(\operatorname{Re}(\hat{a}_i \overline{\hat{a}_j}) - \frac{\delta_{ij}}{3}\right)$$
     (`solenoidalDualTensor`), we prove the pointwise 4D solenoidal inequality
     $H(p, q; a, b) + \|a\|_2 \|b\|_2 \operatorname{Tr}(M(p, a) M(q, b)) \le \frac{11}{32} W(p, q) \|a\|_2 \|b\|_2$
     for all nonzero $p, q \in \mathbb{R}^3$ and $a, b \in \mathbb{C}^3$ with $p \cdot a = q \cdot b = 0$
     (`pointwise_solenoidal_duality_bound_11_32`), checked in the Lean kernel (`decide +kernel`,
     zero `native_decide`) across 20 binary branch-and-bound streams totaling 25,365 verified
     leaves (25,345 internal splits) over $(t, u, \alpha, \beta)$ after $SO(3)$ reduction and
     Hermitian phase synchronization.
   - Summing over $\mathbb{Z}^3 \setminus \{0\}$ and integrating over $\mathbb{R}^3$ drops the
     nonnegative Frobenius square $\sum_{i,j} (\dots)^2 \ge 0$ and establishes the improved
     `11 / 32` critical Lei–Lin bilinear inequality — including strong measurability and
     $\mathcal{X}^{-1}(\mathbb{R}^3)$ Bochner integrability of $\mathcal{N}_{\mathbb{R}^3}(\hat{u})$
     for measurable pointwise divergence-free, Hermitian reality-symmetric
     $\hat{u} \in \mathcal{X}^{-1}(\mathbb{R}^3) \cap \mathcal{X}^1(\mathbb{R}^3)$
     (`r3_navierStokes_leiLin_bilinear_bound_11_32`), as well as $\mathcal{X}^{-1}(\mathbb{T}^3)$
     summability of $\mathcal{N}_{\mathbb{T}^3}(u)$ for mean-zero, divergence-free, Hermitian
     reality-symmetric $u \in \mathcal{X}^1(\mathbb{T}^3)$
     (`torus_tsum_navierStokes_leiLin_bilinear_bound_11_32`). This answers Zhang & Liu's open
     integrated-ratio question negatively (`eleven_div_32_lt_zhang_liu_constant`), while leaving
     the exact optimal integrated constants $C_{\mathrm{opt}}(\mathbb{R}^3) \le 11/32$ and
     $C_{\mathrm{opt}}(\mathbb{T}^3) \le 11/32$ open.

2. **Collision-Free Orthogonal Two-Arc Lacunary Lower Bound on $\mathbb{T}^3$**
   (`LacunaryTwoArcLowerBound.lean`, `two_arc_lacunary_lower_bound`):
   - As an independent periodic ($\mathbb{T}^3$) lower-bound construction complementing the
     $11/32 = 0.34375$ upper bound (note that Zhang & Liu's integrated-ratio question was posed on
     $\mathbb{R}^3$), constructs an explicit finite-support, mean-zero, divergence-free, Hermitian
     reality-symmetric velocity family $u_{N, L}$ on $\mathbb{T}^3$ supported on two orthogonal
     base-4 lacunary lattice arcs $p_m = (3L, 4^m, 4^m)$ and $q_n = (4^{N+n}, 2L, 4^{N+n})$
     ($L = N \cdot 4^{2N}$) whose output modes $\pm p_m \pm q_n$, $p_{m'} - p_m$, and $q_{n'} - q_n$
     have zero additive collisions, proving
     $$C_{\mathrm{opt}}(\mathbb{T}^3) \ge \frac{3}{25} + \frac{18}{25\sqrt{13}} > \frac{31969}{100000}$$
     (`twoArcLacunaryConstant ≈ 0.31969207 < 1/3`) and bracketing the optimal periodic constant
     inside $C_{\mathrm{opt}}(\mathbb{T}^3) \in \left[\frac{3}{25} + \frac{18}{25\sqrt{13}}, \frac{11}{32}\right] \subset (0.31969, 0.34375]$
     with a remaining gap of approximately $0.02406$.

3. **Global Mild Regularity and $\mathcal{X}^1(\mathbb{T}^3)$ Persistence Below
   $R_\mu = \frac{32}{11}\mu$ on $\mathbb{T}^3$ with Explicit Supercritical-to-Zhang–Liu Witness**
   (`GlobalMildRegularity.lean`):
   - For every mean-zero, divergence-free, Hermitian reality-symmetric initial velocity field in
     the smoother space $u_0 \in \mathcal{X}^1(\mathbb{T}^3)$ (`TorusSummableXOne u₀` — a smaller
     initial-data class than the rough space $\mathcal{X}^{-1}$ treated by Lei–Lin, Ambrose et al.,
     Dascaliuc–Pham–Thomann, and Zhang–Liu) satisfying the critical smallness bound
     $\|u_0\|_{\mathcal{X}^{-1}(\mathbb{T}^3)} < \frac{32}{11}\mu$, proves global-in-time mild
     existence on $[0, \infty)$, uniqueness among all mean-zero, divergence-free, Hermitian
     reality-symmetric Duhamel mild solutions in $C([0, \infty); \mathcal{X}^0(\mathbb{T}^3))$
     (`IsTorusNavierStokesMildSolution μ u₀ v`, `torus_navierStokes_mild_unique`), persistence
     $u \in C([0, \infty); \mathcal{X}^1(\mathbb{T}^3))$, monotonic $\mathcal{X}^{-1}(\mathbb{T}^3)$
     Lyapunov decay
     $\|u(t_2)\|_{\mathcal{X}^{-1}} + (\mu - \frac{11}{32}\|u_0\|_{\mathcal{X}^{-1}}) \int_{t_1}^{t_2} \|u(s)\|_{\mathcal{X}^1}\,ds \le \|u(t_1)\|_{\mathcal{X}^{-1}}$,
     global $L^1(0, \infty; \mathcal{X}^1(\mathbb{T}^3))$ viscous dissipation, and uniform global
     $\mathcal{X}^0(\mathbb{T}^3)$ bounds (`torus_navierStokes_global_mild_existence_32_11`).
   - Constructs `beyondZhangLiuVelocity μ` on $\{(\pm 1, 0, 0), (0, \pm 1, 0)\}$ with
     $\|u_0\|_{\mathcal{X}^{-1}(\mathbb{T}^3)} = \frac{14}{5}\mu = 2.8\,\mu \in (\frac{3\sqrt{3}}{2}\mu, \frac{32}{11}\mu)$
     and nonvanishing convective nonlinearity
     $\mathcal{N}_{\mathbb{T}^3}(u_0)_{(1, 1, 0), 2} = -i \left(\frac{7}{10}\mu\right)^2 \neq 0$
     (`torus_navierStokes_beyond_zhang_liu_witness`).

Large-data global mild regularity for arbitrary initial data $u_0 \in \mathcal{X}^1(\mathbb{T}^3)$
(the classical 3D periodic Navier–Stokes regularity problem in the Lei–Lin framework) remains open
(`NavierStokesGlobalMildRegularityArbitraryLeiLinDataQuestion` in `Questions.lean`).
