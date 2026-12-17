# three-dim-kreiss-constant

Status: open

## Summary
Settling the exact three-dimensional arbitrary-norm Kreiss matrix constant $C(3) = 27/4 = 6.75$ (and norm-specific constant $C_{\|\cdot\|}(E) = 27/4$ on every $3$-dimensional complex normed space $E$), strictly improving Spijker's (*BIT* 31, 1991, 551-555) standing bound $C(3) \le 3e \approx 8.154845$.

## Verified Progress
- **[Lean]** Compiled and pushed three foundational modules on branch `three-dim-kreiss-constant` (`b9b323c953`):
  - `Defs.lean`: cubic annihilation predicate `IsAnnihilatedByCubic`, `normKreissMultiplier`, `arbitraryNormKreissConstant`, `dividedDiff3` identities.
  - `SecondPower.lean`: unconditional sharp second-power theorem `norm_sq_le_twentySeven_div_four` ($\|A^2\| \le \frac{27}{4} K$ on any complex Banach space).
  - `NilpotentLowerBounds.lean`: dual-functional shift construction proving $\frac{27}{4} \le C_{\|\cdot\|}(E)$ whenever $\dim_{\mathbb{C}} E \ge 3$ and $\frac{27}{4} \le C(3)$.
- **[argument + computation]** Unbounded large-$u$ regime ($u \ge 12.0$, all $k \ge 3$): closed analytically without branch-and-bound ($3 \le k \le 19$ via zero-probe Newton identity using $\|1\| \le K, \|A\| \le 4K, \|A^2\| \le \frac{27}{4}K$ with max $5.5460 < 6.75$; $k \ge 20$ via unit-direction ray probes below $2.0 < 6.75$).
- **[argument + computation]** Complete unbounded exterior regime ($d_c \ge 14.0$, $u \in [0, 12]$, ALL $v_b, v_c \in [0, k]$, ALL $k \ge 7$ to $k = \infty$):
  - Verified with `fails = 0` in $106,778$ total nodes across 27 $k$-bands covering $[7, \infty)$ (`T3`: $2,086$ nodes; `T1`: $81,104$ nodes; `T2`: $23,588$ nodes) using pure-polynomial degree-6 binomial lower bounds on $(1 + v/k)^{k-m}$, exact `phi2_split` cancellation for `2-RAY` on $(a,b)$, and unbounded $v \ge 5.6$ tail bounds (`T1b`, `T2b` split at $d_{mr} = 1.8 v_m$, `T3b/d` split at $d_c = 2.0 v_c$ with adaptive ray shift $s_c = s + \lambda v_c$).
- **[argument + computation]** Complete compact core ($d_c \le 14.0$, $u \in [0, 12]$, ALL $k \ge 3$ to $k = \infty$):
  - Reduced all probe interpolants via Leibniz's rule at $w = 0$ to three probe-independent 1st-order Taylor jets `(C2, C1, C0)` in $(w_b, w_c, t = 1/k)$ (`Jet3`), coupled with exact `k_hi`-circle / half-plane probe placement (`min_gap == s`) and exact perpendicular segment lower bound $|1 - s t w| \ge \max(1 - |w|/k_{\text{lo}}, y_{\text{lo}}/\sqrt{x_{\text{hi}}^2 + y_{\text{lo}}^2})$ + polynomial integral remainder $(1-z)^2 \sum_{m=1}^6 m z^{m-1} + z^6(7 - 6z) = 1$.
  - Verified `fails = 0` across all regimes from $k = 3$ through $k = \infty$ on full $d_c \le 14.0$ (`k = 3..6` full disk, `k = 7, 10, 27`, `[37, 38]`, `[47, 50]`, `[70, 79]`, `[136, 175]`, `[241, 360]`, `[361, 650]`, and `[651, \infty)`).

## Next Concrete Steps
1. Build the unified single shared 4D spatial tree across all $k$-bands on $d_c \le 14.0$, and emit fixed-point `S = 16384` integer bit-streams for `CubicSharpBanachCert.lean` (`decide +kernel`).
2. Formalize `CubicSharpBanach.lean`, `Main.lean`, `Questions.lean`, and `README.md`, pass all build/verification/prior-art gates, and open the Ready PR.
