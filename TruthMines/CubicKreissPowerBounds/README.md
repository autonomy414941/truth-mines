# Sharp Higher-Power and Cubic Kreiss Bounds

Work-in-progress formalization resolving optimal constants in the Kreiss matrix theorem beyond the
two-dimensional Euclidean case settled in [QuadraticKreissPowerBounds](../QuadraticKreissPowerBounds):

1. **Exact two-dimensional arbitrary-norm Kreiss multiplier**: for every two-dimensional complex
   normed space $E$,
   $$C_{\|\cdot\|}(E) = \sup_{\mathcal{K}(A) < \infty} \frac{M(A)}{\mathcal{K}(A)} = 4,$$
   and $\|A^k\| \le 4 K$ for every $k \in \mathbb{N}$ and every bounded operator $A$ on a complex
   Banach space annihilated by a quadratic polynomial with $\mathcal{K}(A) \le K$ ($K \ge 1$),
   closing the gap between $4$ and $128599/25920 \approx 4.96138$ left open in
   `QuadraticKreissPowerBounds`.
2. **All-dimension higher-power Banach Cauchy and Hilbert Möbius–Cauchy bounds**: for every $k \ge 1$
   and $\mathcal{K}(A) \le K$ ($K \ge 1$),
   $$\|A^k\| \le \frac{(k+1)^{k+1}}{k^k} K \quad (\text{Banach}), \qquad
     \|A^k\| \le \frac{(k+1)^{k+1}}{k^k}\left(1 - \frac{1}{(k+1)^2 K^2}\right)^k K \quad (\text{Hilbert}),$$
   giving the sharp second-power constant $\frac{27}{4}$ (and strict non-attainment on Hilbert
   spaces).
3. **Norm-independent nilpotent shift lower bounds**: $C_{\|\cdot\|}(E) \ge 4$ whenever
   $\operatorname{finrank}_{\mathbb{C}} E \ge 2$, and $C_{\|\cdot\|}(E) \ge \frac{27}{4}$ whenever
   $\operatorname{finrank}_{\mathbb{C}} E \ge 3$ (matching LeVeque–Trefethen 1984 across arbitrary
   complex operator norms).
4. **Three-dimensional Euclidean and cubic Kreiss bounds**: $C_2(3) = \frac{27}{4}$ and breaking
   Spijker's (1991) upper bound $C(3) \le 3e \approx 8.154845$.

## Module Status

- [Defs.lean](Defs.lean): `normKreissMultiplier`, `euclideanKreissMultiplier3`,
  `euclideanFixedKEnvelope3`, `IsAnnihilatedByCubic`, linear-factor characterization over `ℂ`, and
  `charpoly` bridge for $\operatorname{finrank}_{\mathbb{C}} E \le 3$.
- Planned next modules: `HigherPowerCauchy.lean`, `NilpotentLowerBounds.lean`,
  `QuadraticSharpBanach.lean`, `CubicBounds.lean`, `Main.lean`.
