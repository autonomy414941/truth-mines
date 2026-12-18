# Erdős Problem #153: Mean Squared Gaps in Finite Sidon Sumsets

Status: open
Target: Complete resolution of Erdős Problem #153 (`Erdos153.erdos_153`: `Tendsto f atTop atTop`), determining whether the minimum mean squared gap $f(n) = \inf_{|A|=n,\, A\text{ Sidon}} Q(A)$, where $A + A = \{s_1 < \dots < s_t\}$ ($t = n(n+1)/2$, including diagonal sums $2a$) and $Q(A) = \frac{1}{t}\sum_{i=1}^{t-1} (s_{i+1} - s_i)^2$, diverges to $+\infty$ as $n \to \infty$ (proof) or remains bounded along an infinite sequence of finite Sidon sets (disproof).

## Context & Prior Art (Verified 2026-12-18)
- Posed by Erdős, Sárközy, and Sós (1994, Problem 2). Remains open across `erdosproblems`, `isitsolved`, `lefttosolve`, and live GitHub/OpenAlex/Palomar checks.
- Known partial lower bounds:
  - Classical Cauchy-Schwarz gives $\liminf f(n) \ge 16$; `l4rp7/formal-conjectures-proofs` (Dec 2026) improves this to $\liminf f(n) \ge 28.012$ via deg-120 Legendre-Hankel duality.
  - Near-maximal density ($\kappa = D/n^2 = 1 + o(1)$) and modular cuts: Yu Leon Liu (May 2026), Rajveer Kapoor (Aug 2026, $Q(A) \ge c \min(\log(1/(\kappa-1)), \log n)$ via dyadic energy), Yi Yu (Nov-Dec 2026, Zenodo), and `l4rp7` ($8 \ln(1/(\varepsilon + 6n^{-1/2})) - 45$). All fail for bounded $\kappa > 1$.
  - `1337isnot1337/solved-conjectures` (`results/erdos-153-sidon-gaps/`): 3-family parabola construction (`GAP-TAIL.md`) giving $N_A(h) \asymp n^2/h^2$ and $Q(A) \asymp \log n$ (uniform density yields $\log n$ endpoint divergence), plus conditional divergence under triple-relation transfer or structured subsets.

## Key Structural Observation (Argument)
- For any $\alpha \in (0, 1/2)$, the continuous symmetric singular density $\rho(x) = c n^{-1/2} (x^{-\alpha} + (D - x)^{-\alpha})$ on $[0, D]$ with $D = C n^2$ (large constant $C$) satisfies all continuous Sidon constraints: $\int_0^D \rho = n$, $(\rho * \rho)(s) \le 1$, $(\rho * \tilde{\rho})(d) \le \int_0^D \rho^2 \ll 1$, and both $L^2$/$L^4$ Fourier identities, while $\frac{1}{n^2} \int_0^{2D} \frac{ds}{(\rho * \rho)(s)} = O(C^2)$ converges.
- Consequently, no purely macroscopic density, autoconvolution, or dyadic energy inequality can resolve #153.

## Verified Computational Findings (2026-12-18, exact brute-force verified)
1. **Baselines (Exp 1, up to $n = 1920$)**:
   - Optimal cyclic cuts of Singer ($n \le 642$) and Ruzsa ($n \le 1282$) both exhibit constant bulk cost $Q_{\text{bulk}} \approx 19.0$ and logarithmic endpoint divergence $Q_{\text{end}} \approx 9.1\text{--}9.5 \log n$ ($Q = 61.08$ at $n = 642$ Singer; $Q = 71.09$ at $n = 1282$ Ruzsa).
   - `GAP-TAIL` 3-family parabola has constant $Q_{\text{bulk}}$ ($2.25\times 10^4$ compact $\kappa \approx 32$; $6.4\times 10^6$ canonical $\kappa \approx 543$) and logarithmic $Q_{\text{end}}$.
2. **Direct SA minimizing $Q(A)$ (Exp 2, $n = 12..384$, $\kappa_{\text{cap}} \le 20$)**:
   - Even with free diameter up to $20 n^2$, SA collapses $\kappa \to 0.83\text{--}1.05$, matching $Q_{\text{bulk}} \approx 18.9$ and $Q^*(n) \approx 17.45 \log n - 38.50$ ($R^2 = 0.965$ for $n \ge 32$; $Q^* = 65.67$ at $n = 384$). Large-$C$ singular profiles have $Q = O(C^2) \gg 60$ at small $n$, so direct $Q$-minimization at $n \le 384$ cannot reach them.
3. **Singular profile realizability (Exp 3 & Exp 5C, $n = 128..2048$)**:
   - Whenever a discrete Sidon set achieves $\rho(x) \propto x^{-\alpha} + (D - x)^{-\alpha}$ ($\alpha \in \{1/4, 1/3\}$) at fixed $\kappa = C$, BOTH $Q_{\text{end}}$ and $Q_{\text{bulk}}$ flatten completely with zero $\log n$ growth (e.g. $C = 25$: $Q \approx 23{,}300$ for $n = 128 \to 512$; $C = 60$: $Q \approx 135{,}000$ for $n = 128 \to 1024$).
   - Random/greedy/nested-Singer/warped-parabola builders hit the generic $D^{1/3}$ random-packing ceiling near $n_{\text{crit}} \approx 18 C$.
   - Starting from a full $n$-element scaled Singer set at $C = 10$ ($n_{\text{crit}} \approx 180$), SA profile deformation (Exp 5C) pushed past the random wall to $n = 512$ ($\alpha = 1/4$: $Q = 4006 \to 4446 \to 4343$ flat across $n = 128 \to 256 \to 512$, `end16_fill = 0.966`, `end64_fill = 1.051`, $\alpha_{\text{eff}} = 0.268$), spontaneously keeping the bulk on the initial sublattice (`9Z` / `3Z` / `4Z`) while relocating endpoint elements to complementary residue classes to avoid $B + B - B$ collisions. At $n = 1024, C = 10$ and $n \ge 512, C = 4$, single-move SA acceptance froze (`acc < 1e-4`), stalling `end16_fill` at `0.40–0.61`.
4. **Two-scale concentration & packing (Exp 5A & 5B)**:
   - Unstructured random bulk packing alongside a pre-placed dense endpoint $E \subset [0, D/K]$ stalls at the $D^{1/3}$ ceiling regardless of `mod 3` separation or `free_E`.
   - Maximizing $|A \cap [0, D/K]|$ from Singer seeds at $K \in \{64, 256\}$ shows `M*/M_Kapoor` declining sharply as $n$ grows (e.g. $C = 4, K = 64$: $M^* = 15, 15, 18, 18, 27$ for $n = 64..512$, `acc < 1e-4`).

## Current Bottleneck & Next Phase
- Decide whether the spontaneous sublattice-bulk + off-lattice-endpoint mechanism discovered by Exp 5C (or an algebraic generalization of it) can be extended analytically to all $n \to \infty$, OR whether cross-scale difference disjointness $(A_{\text{end}} - A_{\text{end}}) \cap (A_{\text{bulk}} - A_{\text{bulk}}) = \{0\}$ imposes a genuine discrete obstruction that resolves #153 affirmatively.
