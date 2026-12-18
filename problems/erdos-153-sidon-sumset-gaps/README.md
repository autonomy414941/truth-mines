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
- For any $\alpha \in (0, 1/2)$, the continuous symmetric singular density $\rho(x) = c n^{-1/2} (x^{-\alpha} + (D - x)^{-\alpha})$ on $[0, D]$ with $D = C n^2$ (large constant $C$) satisfies all continuous Sidon constraints: $\int_0^D \rho = n$, $(\rho * \rho)(s) \le 1$ everywhere, and $(\rho * \tilde{\rho})(d) \le \int_0^D \rho^2 \ll 1$ everywhere (evading dyadic energy barriers at every scale), while $(\rho * \rho)(s) \asymp s^{1-2\alpha}/n$ near $0$ and $2D$ makes $\frac{1}{n^2} \int_0^{2D} \frac{ds}{(\rho * \rho)(s)} = O(1)$ convergent.
- Consequently, no purely macroscopic density or autoconvolution/autocorrelation inequality can resolve #153. Either discrete Sidon sets can realize a singular endpoint-concentrated profile with $Q(A) = O(1)$ (disproving #153), or a genuine discrete arithmetic obstruction prevents such realization (pointing to a proof of #153).

## Active Investigation Plan
- Empirical & structural C++17 probe suite:
  1. Exact $O(n^2)$ Sidon verifier & 128-bit `Q(A)` evaluator on baselines (Erdős-Turán, Singer with optimal cyclic rotation, Ruzsa, 3-family parabola `GAP-TAIL`, symmetric greedy) up to $n \sim 2000$.
  2. Fast incremental simulated annealing / local search minimizing $Q(A)$ directly for $n \in \{12, \dots, 384\}$ across fixed $\kappa$ and free $D \le 20 n^2$, inspecting endpoint concentration ($\alpha_{\text{eff}}$), dyadic energy, and gap tails.
  3. Direct discrete realizability tests for singular profile $\rho(x) \propto x^{-\alpha}$ ($\alpha \in \{1/4, 1/3\}$) up to $n = 2048$ (endpoint-first greedy, multi-scale nested Singer/ET + outer shell filling, non-uniform parabola variants).
  4. Quantitative diagnostics and scaling regressions ($O(1)$ vs $\log \log n$ vs $\log n$).
