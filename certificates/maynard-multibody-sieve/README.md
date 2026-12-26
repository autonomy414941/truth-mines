# Certificate Family: `maynard-multibody-sieve`

This directory certifies `MultiBody53EnergyCert` (`TruthMines/Results/MaynardMultiBodySieve/Statement.lean`, discharged in `TruthMines/Results/MaynardMultiBodySieve/Solution.lean`) for the explicit 57-term coordinate-symmetric 4-body rational trial function `witness53Trial` ($k = 53$, $N = 52$, $A = 175$) on the standard 53-simplex $\Delta_{53} = \{t \in \mathbb{R}_{\ge 0}^{53} : \sum_{j=1}^{53} t_j \le 1\}$, discharging
$$M_{53} = \texttt{standardMaynardConstant 52} > \frac{39968}{10000} = 3.9968.$$

Two completely independent verifiers run end-to-end on the $k = 53$ inequality in `manifest.toml` (claim `multibody-lower-53`), alongside a closed-form $k = 2$ positive sanity check and three negative controls:
- **`verify_multibody53.cpp`**: C++20 IEEE-754 outward-rounded interval verifier (`FE_UPWARD` + `neg_bar` barrier, zero unrounded `<cmath>` transcendentals, exact `BigUInt` quadrature moment defects, and exact `__int128` $2^{-55}$-grid Cody–Waite phase evaluation) across two distinct vertical Bromwich contours $\sigma = 37/8 = 4.625$ and $\sigma = 41/8 = 5.125$.
- **`independent_multibody53.py`**: Pure-Python standard-library 80-bit big-integer fixed-point verifier (`SCALE = 2^{80}`, zero floating-point operations anywhere in the proof) on a third vertical Bromwich contour $\sigma = 19/4 = 4.75$.

## Complete Mathematical Derivation Audited Against the Verifiers

### 1. Centered vs. Raw Basis Equivalence (`centered_terms` $\leftrightarrow$ `terms`)

Let $u(x) = (1 + A x)^{-1}$ with $A = 175$ (`witness53A`), and let $P_m(t) = \sum_{j=1}^k u(t_j)^m$ (`channelPowerSum`). In `witness_multibody53.json`, `terms` lists the 57 raw rational basis terms (`witness53Terms` in Lean):
$$F(t) = \sum_{\tau \in \texttt{terms}} \frac{\texttt{num}_\tau}{\texttt{coeff\_den}} \left(1 - \sum_{j=1}^k t_j\right)^{d_\tau} \left(\prod_{j=1}^k u(t_j)\right) \prod_{m \in \texttt{modes}_\tau} P_m(t), \qquad \texttt{coeff\_den} = 100000.$$
To reduce numerical cancellation in high powers, `centered_terms` expresses the same polynomial in shifted power sums $\widetilde{P}_m(t) := P_m(t) - \mu_m = \sum_{j=1}^k \big(u(t_j)^m - \mu_m / k\big)$, where $\mu = (\mu_1, \mu_2, \mu_3) = (5, 2, 1)$ satisfies $0 \le \mu_m \le k$. Expanding $\prod_{m \in M} (P_m - \mu_m) = \sum_{S \subseteq M} (\prod_{m \notin S} (-\mu_m)) \prod_{m \in S} P_m$ over all subsets $S$, both verifiers check in **exact 128-bit / arbitrary-precision integer arithmetic** that `centered_terms` expands identically to `terms` before performing any analytic integration (and negative check `python-reject-tampered-expansion` confirms failure upon a 1-unit perturbation).

### 2. Set-Partition Expansion of $F(t)^2$ and Marginal Splitting of $(M_0 F)(s)^2$

1. **Simplex energy $I_k(F) = \int_{\Delta_k} F(t)^2\,dt$ (`F2_groups`, `Rk_parts`, `block_u_poly`)**:
   Squaring the centered expansion groups terms into pairs $(D, M)$ (`F2_groups`) with collar exponent $D = d_i + d_j$ and combined mode multiset $M = M_i \sqcup M_j$ ($|M| = R \le 8$):
   $$F(t)^2 = \sum_{(D, M)} w_{D, M} \left(1 - \sum_{j=1}^k t_j\right)^D \left(\prod_{j=1}^k u(t_j)^2\right) \prod_{r=1}^R \left(\sum_{j=1}^k \Big(u(t_j)^{m_r} - \frac{\mu_{m_r}}{k}\Big)\right).$$
   Expanding the $R$-fold product over maps $\iota : \{1, \dots, R\} \to \{1, \dots, k\}$ and grouping by the set partition $\pi = \{B_1, \dots, B_p\}$ of $\{1, \dots, R\}$ induced by the fibers of $\iota$ (`set_partitions_blocks`, $0 \le p \le \min(R, k)$): there are $(k)_p = k(k-1)\cdots(k - p + 1)$ (`ffact(k, p)`) injective assignments of the $p$ blocks to distinct coordinates in $\{1, \dots, k\}$. By coordinate symmetry on $\Delta_k$, every injective assignment has the same integral, where each occupied coordinate $j_b$ carries the 1D block polynomial
   $$g_{B_b}(t) := u(t)^2 \prod_{m \in B_b} \Big(u(t)^m - \frac{\mu_m}{k}\Big) = \sum_{q \ge 2} c_{B_b, q}\, u(t)^q \qquad (\texttt{block\_u\_poly}),$$
   and each of the remaining $k - p$ unoccupied coordinates carries $g_\varnothing(t) = u(t)^2$.

2. **Marginal energy $J_0(F) = \int_{\Delta_{k-1}} ((M_0 F)(s))^2\,ds$ (`M0_by_rem`, `Ka_expansion`, `rem_pair_groups`)**:
   For $s = (s_1, \dots, s_{k-1}) \in \Delta_{k-1}$, set $L := 1 - \sum_{j=1}^{k-1} s_j \in [0, 1]$. By `rationalChannelProd_insertNth` and `channelPowerSum_insertNth` (`MultiBodyCorrelations.lean`), each shifted power sum splits additively across $t_0 = u \in [0, L]$ and $s$:
   $$\widetilde{P}_m(u, s) = \Big(u(u)^m - \frac{\mu_m}{k}\Big) + \sum_{j=1}^{k-1} \Big(u(s_j)^m - \frac{\mu_m}{k}\Big).$$
   Expanding $\prod_{m \in M_\tau} \widetilde{P}_m(u, s)$ over subsets $B_0 \subseteq M_\tau$ assigned to coordinate $0$ vs. $M_{\text{rem}} = M_\tau \setminus B_0$ assigned to $\{1, \dots, k-1\}$ (`M0_by_rem`) expresses $(M_0 F)(s) = \int_0^L F(u, s)\,du$ as
   $$(M_0 F)(s) = \left(\prod_{j=1}^{k-1} u(s_j)\right) \sum_{a} K_a(L) \prod_{m \in M_{\text{rem}, a}} \left(\sum_{j=1}^{k-1} \Big(u(s_j)^m - \frac{\mu_m}{k}\Big)\right),$$
   where each 1D marginal profile $K_a(L) = \sum_{(d, q)} c_{a, d, q}\,\mathcal{K}_{d, q}(A, L)$ (`Ka_expansion`) is a linear combination of the exact 1D collar kernels proved in `MultiBodyCorrelations.lean`:
   $$\mathcal{K}_{d, q}(A, L) = \int_0^L (L - u)^d (1 + A u)^{-q}\,du.$$
   Squaring $(M_0 F)(s)$ groups pairs $(a, b)$ by $M' = M_{\text{rem}, a} \sqcup M_{\text{rem}, b}$ (`rem_pair_groups`) with collar kernel $W_{M'}(L) := \sum_{(a, b) \to M'} \text{mult}_{a,b}\, K_a(L) K_b(L)$, and expands the $(k-1)$-coordinate product into set partitions of $M'$ weighted by $(k - 1)_p$ (`Rkm1_compiled`).

### 3. Laplace Convolution, Bromwich Inversion, and Common $S^{2k}$ Scaling

For piecewise continuous functions $h_0, h_1, \dots, h_n : [0, \infty) \to \mathbb{R}$ of at most polynomial growth, the simplex integral $\int_{\Delta_n} h_0(1 - \sum_{j=1}^n t_j) \prod_{j=1}^n h_j(t_j)\,dt$ equals the $(n + 1)$-fold causal convolution $(h_0 * h_1 * \dots * h_n)(1)$ evaluated at $1$ (values of $h_j(t)$ for $t > 1$ do not affect the convolution at $1$). For every $\sigma > 0$, Laplace convolution and Bromwich inversion (using $\overline{\mathcal{L}[h](\sigma + iy)} = \mathcal{L}[h](\sigma - iy)$ for real-valued $h$) yield
$$(h_0 * h_1 * \dots * h_n)(1) = \frac{1}{2\pi i} \int_{\sigma - i\infty}^{\sigma + i\infty} e^z \prod_{j=0}^n \mathcal{L}[h_j](z)\,dz = \frac{1}{\pi} \int_0^\infty \operatorname{Re}\!\left(e^{\sigma + iy} \prod_{j=0}^n \mathcal{L}[h_j](\sigma + iy)\right) dy.$$
- In $I_k(F)$ ($n = k$), $h_0(L) = L^D$ has exact Laplace transform $\mathcal{L}[L^D](z) = D! / z^{D+1}$ (`zD[D]`), while each of the $k$ coordinate factors has Laplace transform $\sum_q c_{B, q} \int_0^\infty e^{-zt} u(t)^q\,dt$.
- In $J_0(F)$ ($n = k - 1$), $h_0(L) = W_{M'}(L)$ has Laplace transform $\mathcal{L}[W_{M'}](z) = \int_0^\infty e^{-z L} W_{M'}(L)\,dL$, paired with $k - 1$ coordinate factors.
- **Common scaling $S^{2k}$ ($S = 13$, $S^2 = 169$)**: To keep intermediate 53rd powers near $O(1)$ without underflow, the verifiers multiply each coordinate Laplace transform $\phi_q(z) := S^2 \int_0^\infty e^{-zt} u(t)^q\,dt$ by $S^2$, and in $J_0$ also multiply $\mathcal{L}[W_{M'}](z)$ by one factor of $S^2$. Thus $I_k$ is scaled by $(S^2)^k = S^{2k}$ and $J_0$ is scaled by $S^2 \cdot (S^2)^{k-1} = S^{2k}$. Because $S^{2k} = 13^{106} > 0$ is identical on both integrals, $S^{2k} I_{53} > 0 \iff I_{53} > 0$ and the Rayleigh quotient $53 J_0 / I_{53}$ is invariant.

### 4. Exact 1D Filon–Taylor Jets and $[T_{\max}, \infty)$ Laplace Tails ($T_{\max} = 22$)

1. **Filon–Taylor jets on $[0, T_{\max}]$ (`TJet`, `jet_K`, `filon_moments`)**:
   $[0, T_{\max}]$ is tiled by exact power-of-2 dyadic panels $[t_L, t_R] = [t_0 - h_t, t_0 + h_t]$ ($h_t \in 2^{-14}\mathbb{Z}$, $A h_t / (1 + A t_0) < 1/2$). On each panel $t = t_0 + h_t \xi$ ($\xi \in [-1, 1]$), $e^{-\sigma t}$, $u(t)^q$, and $\mathcal{K}_{d, q}(A, t)$ are expanded into degree-15 Taylor polynomials in $\xi$ with rigorous remainder balls (`jet_exp`, `jet_u_pow`, `jet_K`):
   - For $A t_L \ge 4/5$, `jet_K[d][q]` evaluates the exact algebraic recurrences proved in `MultiBodyCorrelations.lean`: $\mathcal{K}_{d,0} = t^{d+1}/(d+1)$ (`rationalCollarKernel_zero_right`), $\mathcal{K}_{0,1} = \log(1 + At)/A$ (`rationalCollarKernel_zero_one`), $\mathcal{K}_{0,q} = (1 - u^{q-1})/((q-1)A)$ (`rationalCollarKernel_zero_add_two`), and $\mathcal{K}_{d,q} = ((1 + At)\mathcal{K}_{d-1,q} - \mathcal{K}_{d-1,q-1})/A$ (`rationalCollarKernel_succ_succ`).
   - For $A t_L < 4/5$ (avoiding $1/A$ cancellation near $t = 0$), `jet_K` integrates $\frac{d}{dt}\mathcal{K}_{0,q} = u(t)^q$ and $\frac{d}{dt}\mathcal{K}_{d,q} = d\,\mathcal{K}_{d-1,q}$ term-by-term from $\mathcal{K}_{d,q}(A, 0) = 0$ (`tjet_integrate_from_left`).
   Multiplying by $e^{-i y t} = e^{-i y t_0} e^{-i (y h_t) \xi}$ and integrating over $\xi \in [-1, 1]$ reduces each panel to the Filon moments $M_p(\theta) = \int_{-1}^1 \xi^p e^{-i \theta \xi}\,d\xi$ (`filon_moments`).

2. **Laplace tails on $[T_{\max}, \infty)$ (`t_err_sum`, `block_disk_bound`, `Wmc_disk_bound`)**:
   - For $q \ge 2$ and $\operatorname{Re}(z) = \alpha > 0$: $\left|S^2 \int_{T_{\max}}^\infty e^{-zt} (1 + At)^{-q}\,dt\right| \le \frac{S^2 e^{-\alpha T_{\max}}}{\alpha (1 + A T_{\max})^q}$. Since $0 \le \mu_m / k \le 1$ and $u(t) \in (0, 1]$, $|u(t)^m - \mu_m / k| \le 1$ for all $t \ge 0$, so each block transform tail on $\operatorname{Re}(z) \ge \sigma_{\min}$ is bounded by $\frac{S^2 e^{-\sigma_{\min} T_{\max}}}{\sigma_{\min} (1 + A T_{\max})^2}$.
   - Since $0 \le (1 + A u)^{-q} \le 1$, $0 \le \mathcal{K}_{d, q}(A, L) \le \frac{L^{d+1}}{d+1}$ and $0 \le \mathcal{K}'_{d, q}(A, L) \le L^d$ for all $L \ge 0$. Hence for $L \ge 1$, $|W_{M'}(L)| \le s_{M'} L^M$ where $M = 2 d_{\max} + 2$ (`M_deg = 10` at $k = 53$, `4` at $k = 2$).
   - On the contour ($\operatorname{Re}(z) = \sigma > 1$, with $T_{\max} = 22 \ge M$ verified at runtime), $L \mapsto L^M e^{-L}$ is decreasing on $[T_{\max}, \infty)$, so $\int_{T_{\max}}^\infty L^M e^{-\sigma L}\,dL \le T_{\max}^M e^{-T_{\max}} \int_{T_{\max}}^\infty e^{-(\sigma - 1)L}\,dL = \frac{T_{\max}^M e^{-\sigma T_{\max}}}{\sigma - 1}$.
   - On the Cauchy disk ($\operatorname{Re}(z) \ge \sigma_{\min} > 1/2$), $\sup_{L \ge 0} L^M e^{-L/2} = (2M)^M e^{-M}$ (attained at $L = 2M$, valid for every $M \ge 0$), yielding $\int_{T_{\max}}^\infty L^M e^{-\sigma_{\min} L}\,dL \le \frac{(2M)^M e^{-M} e^{-(\sigma_{\min} - 1/2) T_{\max}}}{\sigma_{\min} - 1/2}$.

### 5. Complete-Monotonicity & Integration-by-Parts Decay in $y$, Cauchy-Disk Quadrature, and $[Y_{\max}, \infty)$ Tail

1. **$1/y$ decay bounds (`block_l1`, `Wmc_ibp_const`, `Wmc_ibp_disk`)**:
   - For $q \ge 1, A > 0, \alpha \ge 0, y > 0$, substituting $(1 + At)^{-q} = \frac{1}{\Gamma(q)} \int_0^\infty s^{q-1} e^{-s(1 + At)}\,ds$ and swapping integrals by Fubini gives $\int_0^\infty e^{-(\alpha + iy)t} (1 + At)^{-q}\,dt = \frac{1}{\Gamma(q)} \int_0^\infty \frac{s^{q-1} e^{-s}}{\alpha + As + iy}\,ds$. Because $|\alpha + As + iy| \ge y$ for all $s \ge 0$, $|\phi_q(\alpha + iy)| \le S^2 / y$, and therefore $|\Phi_B(\alpha + iy)| \le (\sum_q |c_{B,q}|) \frac{S^2}{y} = \texttt{block\_l1}[B] \cdot \frac{S^2}{y}$.
   - Because $W_{M'}(0) = 0$, integrating $\int_0^\infty e^{-(\alpha + iy)L} W_{M'}(L)\,dL$ by parts with $dv = e^{-(\alpha + iy)L}\,dL$ gives $\frac{1}{\alpha + iy} \int_0^\infty e^{-(\alpha + iy)L} W'_{M'}(L)\,dL$. Since $|\alpha + iy| \ge y$ ($\alpha > 0$) and $|(K_a K_b)'(L)| \le |K'_a(L)||K_b(L)| + |K_a(L)||K'_b(L)|$, integrating $\int_0^\infty e^{-\alpha L} L^{d_1 + d_2 + 1}\,dL = \frac{(d_1 + d_2 + 1)!}{\alpha^{d_1 + d_2 + 2}}$ yields $|S^2 \mathcal{L}[W_{M'}](\alpha + iy)| \le \frac{\texttt{Wmc\_ibp}(\alpha)}{y}$ (`Wmc_ibp_const` at $\alpha = \sigma$, `Wmc_ibp_disk` at $\alpha = \sigma_{\min}$).

2. **Self-validating Cauchy-disk quadrature on $[0, Y_{\max}]$ (`cauchy_factor`, `GI_M`, `GJ_M`)**:
   $[0, Y_{\max}]$ ($Y_{\max} = 445$) is partitioned into 285 exact $1/8$-grid panels $[y_0 - h_y, y_0 + h_y]$. On each panel, the integrand $g(u) = h_y f(y_0 + h_y u)$ is holomorphic on the closed disk $|u| \le \rho := R_{\text{disk}} / h_y$ ($R_{\text{disk}} = 39/16 = 2.4375$, $\sigma_{\min} = \sigma - R_{\text{disk}} \ge 35/16 > 1.5$, $\rho^{-1} = h_y / R_{\text{disk}} < 0.9$). On that disk, $|e^z| \le e^{\sigma + R_{\text{disk}}}$ and $|z| \ge z_{\text{disk},\min} := \sqrt{\sigma_{\min}^2 + \max(0, y_0 - R_{\text{disk}})^2}$ (bounded **strictly below** via `hypot_dn` in C++ and `math.isqrt` in Python). By Cauchy's coefficient bound $|c_m| \le M_{\text{disk}} \rho^{-m}$ for $f(y_0 + h_y u) = \sum_{m=0}^\infty c_m u^m$ and verified odd-moment cancellation ($\sum_g W_g = 2$, $X_g = -X_{15-g}$, $W_g = W_{15-g}>0$):
   $$\left|\int_{-1}^1 f(y_0 + h_y u)\,du - \sum_{g=0}^{15} W_g f(y_0 + h_y X_g)\right| \le M_{\text{disk}} \left(\sum_{m=0}^{31} \Delta_m \rho^{-m} + \frac{4 \rho^{-32}}{1 - \rho^{-2}}\right),$$
   where $\Delta_m = |\frac{2}{m+1} - \sum_g W_g X_g^m|$ ($m$ even) is computed in **exact big-integer arithmetic** (`BigUInt` in C++, `int` in Python) for the exact dyadic rational nodes $X_g \in 2^{-52}\mathbb{Z}$, and $y_0 + h_y X_g \in 2^{-55}\mathbb{Z}$ is evaluated with zero unmodeled node displacement (`__int128` $2^{-55}$ grid in C++, `2^{-80}` exact grid in Python).

3. **Asymptotic tail $[Y_{\max}, \infty)$ (`tail_I`, `tail_J0`)**:
   For $y \ge Y_{\max}$ (with $S^2 / Y_{\max} < 0.95$), combining $|e^{\sigma + iy}| = e^\sigma$, $|D! / (\sigma + iy)^{D+1}| \le D! / y^{D+1}$, $k$ coordinate factors $(S^2 / y)$ in $I_k$, and $(k - 1)$ coordinate factors $(S^2 / y)$ times $\texttt{Wmc\_ibp\_const} / y$ in $J_0$:
   $$\int_{Y_{\max}}^\infty \frac{(S^2)^k}{y^{k + D + 1}}\,dy = \frac{(S^2 / Y_{\max})^k}{(k + D) Y_{\max}^D}, \qquad \int_{Y_{\max}}^\infty \frac{(S^2)^{k-1}}{y^k}\,dy = \frac{(S^2 / Y_{\max})^{k-1}}{k - 1}.$$

## Certified Numerical Enclosures ($k = 53$, $A = 175$, $S = 13$)

| Verifier | Contour $\sigma$ | $13^{106} I_{53}(\texttt{witness53Trial})$ | $13^{106} J_0(\texttt{witness53Trial})$ | Certified Ratio $53 J_0 / I_{53}$ |
| :--- | :---: | :---: | :---: | :---: |
| `verify_multibody53.cpp` (IEEE-754 outward) | $37/8 = 4.625$ | $[7.10950946, 7.10957559] \times 10^{-2}$ | $[5.36142553, 5.36149833] \times 10^{-3}$ | $[3.9968005, 3.9968920]$ |
| `independent_multibody53.py` ($2^{80}$ `int`) | $19/4 = 4.750$ | $[7.10954141, 7.10954364] \times 10^{-2}$ | $[5.36142735, 5.36149651] \times 10^{-3}$ | $[3.9968198, 3.9968726]$ |
| `verify_multibody53.cpp` (IEEE-754 outward) | $41/8 = 5.125$ | $[7.10950491, 7.10958013] \times 10^{-2}$ | $[5.36143271, 5.36149116] \times 10^{-3}$ | $[3.9968033, 3.9968892]$ |

All three contours agree mutually and strictly exceed $\frac{39968}{10000} = 3.9968000$.

## Running Verification

```bash
python3 -E -B tools/verify_certificates.py certificates/maynard-multibody-sieve --tier standard
```
