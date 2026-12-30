# All-Gears Zero-Float Rational Interval Junction Ledger — Archive Part 1 (`Foils 83–84` / `RT-372`–`RT-374`)

Archived verbatim from `all-gears-interval-junction-ledger.md` to keep the active ledger `< 40 KB`.

### 3.1 Exact Replica FTC Identity & `48x` Budget Correction (`RT-372`)

Let $F_p(b; s, t) := \log Z(b; s, t) - \frac{1}{p}\log Z(b; s, p t) = 6 s^3 t \int_0^b [P_{s,t}(u) - P_{s,pt}(u)]\,du$, $D_L(b) := F_p(b; L, L/2)$, and $E_L(b) := F_p(b; L, L)$. Because $2L \times 2L \times 2L \times L$ contains $6 (2L)^3 L = 48 L^4$ plaquettes while $L^4$ contains $6 L^4$ plaquettes ($48 / 6 = 8$), the exact fundamental-theorem-of-calculus identity is

$$48 L^4 I_A(b, \delta, L) \equiv D_{2L}(b + \delta) - 8 E_L(b)$$

(subtracting $8 E_L(b)$ at temporal aspect $1:1$, not $8 D_L(b)$ at aspect $1:2$). Under temporal contraction, $D_L(b) \le f_2(\varepsilon)$ implies $E_L(b) \le f_2(\varepsilon^2)$, where $f_2(r) = \log(1+r) - \frac{1}{2}\log(1+r^2)$. At $\varepsilon = \frac{1}{50} = 0.02$:

- $f_2(0.02) \in [0.019602667285516, 0.019602667285517]$,
- $f_2(0.0004) \in [0.000399840021333, 0.000399840021334]$,
- **True numerator budget** for $48 L^4 I_A(b, \delta, L)$: $f_2(0.02) - 8 f_2(0.0004) \in [0.016403947114849, 0.016403947114850]$, which is **exact factor $48$** larger than the already-divided per-plaquette quota $\frac{f_2(0.02) - 8 f_2(0.0004)}{48} \in [0.000341748898226, 0.000341748898227]$.

### 3.2 Massless Periodic Single-Cube Obstruction & Two Rigorous Infinite-Volume Gap Repairs (`RT-372`, `RT-373`)

- **Thue–Morse Single-Cube Obstruction (`Gap 2`)**: On $(\mathbb{Z}/L\mathbb{Z})^3 \times \mathbb{Z}$ with $c = 64$, cube-free Thue–Morse twist $\alpha_1 = \sum_{m\ge 1} t_{m-1} 2^{-m}$ ($\operatorname{dist}(2^k \alpha_1, \mathbb{Z}) \ge \frac{1}{8}$ for all $k \ge 0$), $\alpha_2 = \sqrt{2}$, $\alpha_3 = 0$, the reflection-positive periodic complex Gaussian scalar satisfies $R_L(L/2) - 1 < 0.00827 < 0.02$ for every dyadic $L = 2^k \ge 8$ ($4.041\times 10^{-11}$ at $L = 8$, $1.171\times 10^{-18}$ at $L = 16$, $1.137\times 10^{-20}$ at $L = 32$), yet unitary phase removal $\phi_x \mapsto e^{-2\pi i \alpha\cdot x}\phi_x$ in infinite volume yields a massless 4D scalar with $\langle\bar{\phi}_{0,0}\phi_{0,t}\rangle \asymp t^{-2}$ and **$\gamma_\infty = 0$**. A periodic single-cube trigger $R_{L_*(b)}(L_*(b)/2) \le 1.02$ at one scale $L_*(b)$ therefore cannot propagate to $\mathbb{R}^4$ without boundary uniformity or spatial-doubling control.
- **Repair Criterion A (Arbitrary-Boundary Finite-Block Wilson Contraction)**: For $I_n = \{1,\dots,n\}^4$ ($N_n = (n+1)n^3$ positively oriented incident links $B_n$) and unmodified conditional Wilson law $\mu_{B_n}^\eta$, let $a_B(e) := \sup_{\eta = \eta'\text{ off }e} W_{1, d_B}(\mu_B^\eta, \mu_B^{\eta'})$ and $\rho_n(b) := \frac{1}{N_n}\sup_e \sum_{x : e \notin x+B_n} a_{x+B_n}(e)$. Whenever **$\rho_n(b) < 1$**, every infinite-volume and large periodic 4D Wilson Gibbs state clusters exponentially with uniform gap

  $$\gamma_4(b, \infty) \ge \frac{\log(1/\rho_n(b))}{n + 3} > 0.$$

  By the Landau-gauge constant-magnetic-field asymptotic $\liminf_{b\to\infty} \rho_n(b) \ge \frac{\lceil(n-1)^2/2\rceil}{2(d-1)(n+1)}$ ($\frac{49}{48} > 1$ at $d=4, n=15$; $\frac{113}{102} > 1$ at $d=4, n=16$; $\frac{181}{168} > 1$ at $d=5, n=20$), the block side $n = L_*(b)$ must grow with the physical correlation scale $b^{-51/121} e^{3\pi^2 b/11}$.
- **Repair Criterion B (Periodic Relative Spatial-Doubling Contraction)**: At fixed $b$, if $D_{L_*}(b) \le f_2(\varepsilon)$ and **$F_2(b; 2L, L) \le K F_2(b; L, L)$** for all dyadic $L = 2^j L_*$ ($j \ge 0$) with **$K < K_{\mathrm{crit}}(\varepsilon) := \frac{f_2(\varepsilon)}{\varepsilon^2} \approx 49.00666821$** ($\varepsilon = 0.02$), then $d_j := D_{2^j L_*}(b)$ contracts quadratically via $C d_j \le (C d_0)^{2^j}$ ($C = K \varepsilon^2 / f_2(\varepsilon)^2$, $C d_0 = K / K_{\mathrm{crit}} < 1$), yielding uniform infinite-volume mass gap

  $$\gamma_4(b, \infty) \ge \frac{2}{L_*}\log\frac{f_2(\varepsilon)}{K \varepsilon^2}$$

  (at $K = 32$: $\gamma_4(b, \infty) \ge \frac{0.852440944}{L_*}$, leaving positive coupling-step budget $f_2(0.02) - 32 f_2(0.0004) \approx 0.00680778660$).
- **Weak-Coupling & Center-Twist Diagnostics**: Fixed-box 4D $\mathrm{SU}(2)$ satisfies $F_2(b; L, L/2) = \frac{1}{2}[\frac{3}{2}\log b + \log\log b + C] + 3 H_L + O_L(1/\log b)$ with $H_\infty = \frac{3}{2}\log 2 + 2\sum_{n\in\mathbb{Z}^3\setminus\{0\}}\operatorname{artanh}(e^{-\pi|n|}) = 2.01135237028\dots$ and $H_L - H_\infty = 26.32813328\dots L^{-2} + O(L^{-4})$; active trigger boxes satisfy $\operatorname{Re}(Z_C/Z) \ge \frac{49}{51} \approx 0.9607843137$, which compact 4D $U(1)$ violates uniformly whenever $\limsup \frac{\log L}{b} < \frac{1}{8}$.

### 3.3 Center-Vortex Observability Obstruction & Spectrally Augmented Multi-Period Functional (`RT-374`)

1. **Exact Center-Sector Formula & Linear Wilson Ceiling**: With spatial center involution $Z^2 = I$ ($[Z, A] = 0$, $C_1 \simeq Z C_0$) and $s(L) = L^4(1 - \cos\frac{\pi}{3 L^2}) \to s_\infty = \frac{\pi^2}{18}$, $F_L := s(L) Q(b, L) = 2\operatorname{artanh}\!\left(\frac{W_-(C_0)}{W_+(C_0)}\right)$. While classical strips with $n$ active plaquettes achieve minimum action $S_{\min}(L, n) = L^2 n(1 - \cos\frac{\pi}{3n})$, Weyl conjugation $\mathcal{Z}(\phi) = \mathcal{Z}(-\phi)$ on the unmodified Wilson boundary layer proves the **unconditional linear ceiling**

   $$0 \le s(L) Q(b, L) \le b L^3\!\left(\cos\frac{\pi}{3 L} - \cos\frac{2\pi}{3 L}\right) \le \frac{\pi^2}{6} b L,$$

   forcing $\lim_{L\to\infty} F_L / L^2 = 0$ at fixed $b$ (and whenever $b = o(L)$), thereby ruling out fixed-thickness positive-area-tension vortex sheets for this flat Abelian boundary pair.
2. **Flat-Boundary Blindness Counterexample**: The strictly positive $4\times 4$ center-symmetric transfer matrix $A = J + p(B - J) + u(I - B)$ ($p(b) = (1 - e^{-6b})^{4096}$) has center-odd eigenvector $(0, 0, 1, -1)$ vanishing identically at the flat boundary states $a, b$. Along $b = \frac{1}{4}\ln L$, $R_{\mathrm{neutral}} \to 2$ and $R_{\mathrm{twist}} \to 3 > 1.02$, yet $Q_{\mathrm{ex}}(b, L) - Q_{\mathrm{ex}}(b, 2L) \to 0$ ($9.24\times 10^{-7}$ at $L = 2^{120}$), disproving abstract derivations of $Q(b, L) - Q(b, 2L) \ge \kappa > 0$ from positivity, center symmetry, and 1-loop asymptotics alone.
3. **Spectrally Augmented Multi-Period Repair**: Defining $Y(b, L) := \max\{Q(b, L), -\frac{1}{8}\log(1 - x_1), \frac{1}{24}\log\frac{\operatorname{Tr} A^L}{\lambda_0^L}\}$, $g(u) = u - \eta\log(1 + u/d)$, $X_L(b) = g(Y(b, L))$, and $\widetilde{Q}_N(b, L) := \frac{1}{N}\sum_{j=0}^{N-1} X_{2^j L}(b)$ enforces $R > 1.02 \implies Y \ge h = \frac{1}{24}\log\frac{102}{101}$, repairs the 4-state counterexample with step $\frac{\ln 2}{8} \approx 0.086643398 > 0$, preserves 3-way discrimination (4D $\mathrm{SU}(2)$ step $\ge c_*$, 4D $U(1) \to 0$, 5D $\mathrm{SU}(2) \sim -\frac{2^N-1}{N} b L$), and reduces Bridge A (`Theorem 9`) to the **single-volume integrated response bound** $\sup_L \int_{b_L^\dagger}^\infty |X_L'(u) - g'(u)|\,du \le B < \infty$ (yielding step $\ge \frac{1}{N}\min\{a/2, N c_* - 2B\} > 0$ once $N c_* > 2B$).
