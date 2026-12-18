# Erdős Problem #153: Mean Squared Gaps in Finite Sidon Sumsets

Status: parked
Target: Complete resolution of Erdős Problem #153 (`Erdos153.erdos_153`: `Tendsto f atTop atTop`), determining whether the minimum mean squared gap $f(n) = \inf_{|A|=n,\, A\text{ Sidon}} Q(A)$ diverges to $+\infty$ as $n \to \infty$ or remains bounded along an infinite sequence of finite Sidon sets.

## Context & Prior Art (Verified 2026-12-18)
- Posed by Erdős, Sárközy, and Sós (1994, Problem 2). Remains open across `erdosproblems`, `isitsolved`, `lefttosolve`, and live GitHub/OpenAlex/Palomar checks.
- Known partial lower bounds: Cauchy-Schwarz $\ge 16$; `l4rp7/formal-conjectures-proofs` $\ge 28.012$; near-maximal density ($\kappa = D/n^2 = 1 + o(1)$) results fail for bounded $\kappa > 1$.

## Verified Obstruction & Findings (2026-12-18)
- Continuous singular profiles $\rho(x) = c n^{-1/2}(x^{-\alpha} + (D-x)^{-\alpha})$ ($\alpha \in (0, 1/2)$, $D = C n^2$) satisfy all macroscopic Sidon, autoconvolution, and $L^2$/$L^4$ Fourier inequalities while keeping $\frac{1}{n^2}\int_0^{2D} ds/(\rho*\rho)(s) = O(C^2)$ bounded, ruling out purely macroscopic density or dyadic energy proofs.
- Conversely, discrete realizations hit the open additive-energy / cross-scale difference-disjointness barrier $(A_{\text{end}} - A_{\text{end}}) \cap (A_{\text{bulk}} - A_{\text{bulk}}) = \{0\}$: random/greedy/warped constructions stall at the $D^{1/3}$ ceiling, and SA profile deformation from Singer seeds freezes past $n = 512$ (`acc < 1e-4`).
- Parked cleanly without a partial submission; no complete resolution found.
