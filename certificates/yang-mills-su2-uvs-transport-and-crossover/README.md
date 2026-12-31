# `yang-mills-su2-uvs-transport-and-crossover`

Pure-stdlib, zero-float, zero-`assert` constructive certificate suite for 4D pure Yang–Mills multiscale area-form polymer propagation `(EM_m)`, perturbed 2-loop coupling transport ($\beta_N \to \beta_*$), higher-time Schatten-$T$ contraction thresholds across spatial boxes $\ell_0 \in \{4, 8, 16\}$, and intermediate-to-weak coupling multiscale box escalation across $[1.50, 70.0]$.

## Certified Constructive Claims

1. **`su2-uvs-allscale-reflection-cone-and-two-regime-em-transport` (Route A — Multiscale Reflection Positivity & Two-Regime Running-Action `(EM_m)` Balance)**:
   - Proves over all `633` 81-shift $W(B_4)$ paths (`6,144`-cleared weights) that every coarse link strictly inside the open half-torus $\{1 \le x_0^{(m)} \le H_m - 1 - \delta_{\mu,0}\}$ ($H_m = L_m / 2$) has its $m$-step backward dependency cone strictly inside $[1,\ 2^m H_m - 1]$ (`0` fine reflection-plane touches for all $m \ge 1$ since $2\cdot 1 - 1 = 1$), so integrating out exterior coarse links via $\int_G T_b(U, dV_c) \equiv 1$ preserves Osterwalder–Seiler site-reflection positivity and period-$(4,4,2,2)$ chessboard factorization (`64`-site reflection cell, `384` plaquette classes whenever $4 \mid L_m$) at all blocking depths $m \ge 1$.
   - Certifies over symbolic $\mathbb{Q}(\sqrt{2}, i)$ with zero floats the exact Brillouin-corner ($p = (\pi,\pi,\pi,\pi)$) $m$-step quadratic Schur coercivity constants $\Lambda_0 = 1$, $\Lambda_1 = \frac{129}{64} = 2.015625$ ($C_1 = \frac{771}{4096} I_4 + \frac{255}{4096}(J_4 - I_4)$, a `55.56x` tightening over pointwise `Lemma 4`'s $A_* = 112$), and $\Lambda_2 = \frac{7409655}{3670016} < \frac{101}{50} = 2.02$ ($C_2 = \frac{10239411}{33554432} I_4 + \frac{42037257}{234881024}(J_4 - I_4)$, $\sqrt{2}$ cancelling identically across the 16 alias fibers).
   - Pairs Bellman optimality $S_m^*(U) + 8\,\mathrm{pen}(U, V) \ge S_{m+1}^*(V)$ (exact step constant `1`) and the full-`96`-plaquette running regulator $c_{\mathrm{safe},96}(G) = \frac{1}{40\dim G}$ ($\lambda_1^{(96)}(G)^2 < \frac{125}{598} < \frac{1}{4}$ across all `15` simple Lie dimensions `3..248`) with the 4D dimensional coarsening trichotomy: small-field births carry surplus $\frac{119}{120}\cdot\frac{64}{129} = \frac{3808}{7740} > \frac{49}{100}$, $d$-dimensional sheets ($d \in \{1,2,3,4\}$) contract coarse cell counts by $2^{-d} \le \frac{1}{2}$ ($\frac{1}{4}$ on 2D vortex sheets), and $0$-dimensional 8-link star cores contract in $L^1$ by $\le (\frac{48}{283})^3 = \frac{110592}{22665187} < \frac{1}{204}$.

2. **`su2-uvs-perturbed-twoloop-rg-transport-and-shooting-surjectivity` (Route A — Perturbed 2-Loop Coupling Transport & Shooting Surjectivity)**:
   - Proves the exact algebraic cancellation identity $\Phi'(\beta)\,\delta(\beta) \equiv \frac{\beta}{\beta + c}\cdot a_1(1 + \frac{c}{\beta}) \equiv a_1$ for the shifted 2-loop Lyapunov potential $\Phi(\beta) = \beta - c\ln(\beta + c)$ ($c = B_2/B_1 = \frac{17}{11\pi^2}$) across all `18` compact simple Lie groups ($h^\vee(G) \in \{2,\dots,30\}$), eliminating $O(1/\beta)$ drift residuals identically.
   - Certifies for the full perturbed recursion $\beta^{(m+1)} = \beta^{(m)} - a_1 - d_m - \frac{a_1 c + e_m}{\beta^{(m)}} + r_m(\beta^{(m)})$ ($|d_m|, |e_m| \le \frac{1}{2}(\frac{26}{100})^m$, $|r_m(\beta)| \le \beta^{-2}$) the $N$-uniform summability bound $\sum_{m=0}^{N-1}(\beta^{(m)})^{-2} < \frac{401}{100\,\beta_{\min}}$ ($\forall N \ge 1$), rigorous shooting brackets $F_N(\beta_{0,\mathrm{under}}) < 10 < F_N(\beta_{0,\mathrm{over}})$ across $N \in \{8, 32, 128\}$, and two-sided Jacobian stability $\frac{\partial\beta^{(N)}}{\partial\beta_0} \in (\frac{9}{10}, \frac{6}{5})$.

3. **`su2-br-higher-time-schatten-thresholds-ell4-ell8-ell16` (Route B — Pure-Stdlib Higher-Time Schatten-$T$ Contraction Thresholds on $\ell_0 \in \{4, 8, 16\}$)**:
   - Eliminates `mpmath.iv` and floats to certify over $\mathbb{Q}$ the symmetric $(T; (2T)^3)$ doubling fixed point $X_* \ge \frac{117514}{10^7}$ ($\alpha_* \ge \frac{231257}{10^7}$) and five explicit integer aspect-extension paths into $(72; 144^3)$:
     - $(T = 3, \ell_0 = 4)$: $X(3; 4^3) \le \frac{4569}{10^6}$,
     - $(T = 4, \ell_0 = 8)$: $X(4; 8^3) \le \frac{2950}{10^5}$,
     - $(T = 5, \ell_0 = 8)$: $X(5; 8^3) \le \frac{1222}{10^5}$,
     - $(T = 6, \ell_0 = 8)$: $X(6; 8^3) \le \frac{4518}{10^6}$,
     - $(T = 12, \ell_0 = 16)$: $X(12; 16^3) \le \frac{4354}{10^6}$ (raising the per-step spectral-radius ceiling `3.83x` while damping excited-state multiplicities as $N_{\mathrm{mult}}^{1/12}$).
   - Certifies the rank-1 vacuum-stripping trace-power inequality $\operatorname{Tr}(R^T) \le \operatorname{Tr}((P+R)^T) - 1 - T\langle\mathbf{1}, R\mathbf{1}\rangle$ ($R \succeq 0$) and Turán–Bessel inflation monotonicity $\frac{u_n(\beta')}{u_n(\beta)} \ge \rho(\beta', \beta)^n$.

4. **`su2-br-intermediate-coupling-multiscale-box-crossover-150-to-2200` (Route B — 4-Rung Intermediate-to-Weak Box Escalation $[1.50, 70.0]$ & Coarse-Polymer Handover)**:
   - Proves from first principles (exact Rusakov 2D $\mathrm{SU}(2)$ torus series + direction-$\{2,3\}$ staple bound $|\mathbb{E}[\frac{1}{2}\operatorname{Tr} U_p]| \le u_1(6 g) < \frac{3}{2} g$ valid uniformly for all $s > 0$) the 4-rung box escalation ladder:
     - $\ell_0 = 4$ ($L_0 = 2$): passes $\alpha_2 < 0.0584912$ at $s = \frac{3}{2} = 1.50$, fails at $s = \frac{5}{2} = 2.50$;
     - $\ell_0 = 8$ ($L_0 = 4$): passes $\alpha_4 < 0.06345$ across $s \in (0, \frac{126}{25} = 5.04]$, fails at $s = 12$;
     - $\ell_0 = 16$ ($L_0 = 8$): passes $\alpha_8 < 0.06392$ across $s \in (0, 20]$, fails at $s = 45$;
     - $\ell_0 = 32$ ($L_0 = 16$): passes $\alpha_{16} < 0.06433$ across $s \in (0, 70]$, fails at $s = 180$.
   - Certifies the Kotecký–Preiss non-wrapping cluster cancellation bound $|\alpha_{L_0}| \le 32 a L_0^4 e^{-m_{\mathrm{KP}} L_0} < \alpha_{\mathrm{crit}}(L_0)$ across $L_0 \in \{4, 8, 16\}$ ($\ell_0 \in \{8, 16, 32\}$) and the frustrated-denominator $e^{+\beta}/(1-h)$ spin-$j$ polynomial cutoff repair `(n, k_max) = (6,24), (8,24), (11,24), (16,27)` (`< 2.0e-6` up to $\beta = \frac{126}{25} = 5.04$).
