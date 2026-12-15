# Certificate Family: `cubic-kreiss-power-bounds`

Outward 128-bit fixed-point interval-arithmetic verification of the compact normalized 3D cluster predicate `CubicCompactClusterBound` (`TruthMines/CubicKreissPowerBounds/CubicBounds.lean`), discharging the higher-power (`k >= 3`) compact cluster bound `6749 / 1000 < 27 / 4` used in `TruthMines.CubicKreissPowerBounds.Main` to establish the sharp three-dimensional arbitrary-norm and Euclidean Kreiss matrix theorems

$$C(3) = C_2(3) = \frac{27}{4} = 6.75$$

and strict Hilbert/Euclidean supremum non-attainment.

## Exact Statement Verified (`CubicCompactClusterBound`)

In `TruthMines/CubicKreissPowerBounds/CubicBounds.lean`, `HasPolyDivContourBound k M a₁ a₂ a₃` asserts the existence of an exterior contour radius $R > 1$ and complex polynomials $N, D \in \mathbb{C}[X]$ such that $D(z) \ne 0$ for all $|z| \le R$,

$$(X - a_1)(X - a_2)(X - a_3) \mid (X^k D - N),$$

and the normalized $L^1$ contour integral on $|z| = R$ satisfies

$$\frac{R}{2\pi(R - 1)} \int_0^{2\pi} \left|\frac{N(R e^{i\theta})}{D(R e^{i\theta})}\right| d\theta \le M.$$

Lean 4 proves `norm_pow_le_of_hasPolyDivContourBound` (valid on every complex Banach space $E$, preserving full complex phase before taking the norm of the scalar rational kernel) and discharges all unbounded/outer root configurations analytically (`CubicBounds.lean`, `CubicOuterRegion2Dvd.lean`, `CubicOuterRegion2.lean`, `CubicOuterRegion3.lean`, `CubicMasterReduction.lean`), reducing `‖A ^ k‖ <= (6749 / 1000) * K` for all $k \ge 3$ to `CubicCompactClusterBound`:

For every integer $k \ge 3$ and normalized root triple $(b_1, b_2, b_3) \in \mathbb{C}^3$ with $b_1 = r_1 \in [0, 1]$, $|b_2| \le r_1$, $\operatorname{Im}(b_2) \ge 0$, $|b_3| \le 1$, $\max(r_1, |b_3|) > 1/4$, and closest-pair ordering $|b_1 - b_2| \le \min(|b_1 - b_3|, |b_2 - b_3|)$, in $k$-scaled coordinates $x_1 = k(1 - r_1)$, $b_2 = 1 - (x_1 + \Delta x_2)/k + i \Delta y_2 / k$, $b_3 = 1 - (x_1 + \Delta x_3)/k + i \Delta y_3 / k$, $d_{12} = k|b_1 - b_2|$, $d_{13} = k|b_1 - b_3|$:

1. **Box 4A** ($x_1 \le 48$, $d_{12} \le 40$, $d_{13} \ge 300$), and
2. **Box 4B** ($x_1 \le 380$, $d_{12} < 40$, $d_{13} < 300$),

every feasible point satisfies `HasPolyDivContourBound k (6749 / 1000) b₁ b₂ b₃`.

## Witness Families & Arithmetic Soundness

`verify.cpp` uses zero floating-point operations inside bound evaluation: all real intervals (`IVal`) and complex disks (`CDisk`) are represented as signed 64-bit integers scaled by $2^{32}$ (`ONE = 2^32`) with 128-bit (`__int128`) intermediate products, outward-directed floor/ceiling division (`div_floor128`, `div_ceil128`), outward integer square roots (`isqrt_floor`, `isqrt_ceil`), and rigorous Taylor remainder bounds for $\exp(-z)$ and $\log(1 - u)$.

Every leaf upper bound instantiates an explicit $(R, N, D)$ witness for `HasPolyDivContourBound` at $R = 1 + \alpha / k$:

- **Szegő–Poisson kernel-squared Lagrange witness** (including 14-slice $q_j$-monotonicity decomposition and 5D `RJet` Mean-Value enclosure `eval_box4b_szego_mvt`).
- **Even-$k$ half-power Takenaka–Malmquist $L^2$ Parseval witness** ($N = N_{k/2}^2$, $D = \prod_{j=1}^3 (R^2 - \bar b_j z)^2$, where the $L^1$ norm of $(N_{k/2}/D_{k/2})^2$ equals the exact $L^2$ Parseval sum $\sum_{j=1}^3 |c_j|^2$ of the orthonormal Takenaka–Malmquist basis).
- **Odd-$k$ and $1/k$-slice principal-branch square-root Takenaka–Malmquist witness** ($w_j^2 = b_j^k$ via analytic slit-plane $\sqrt{b^k}$ and Hermite–Genocchi $3 \times 3$ divided-difference matrix powering / contour remainder for $2|\xi_{\max}| \le K_0$, plus 5D `CJet` Mean-Value enclosures).
- **Reciprocal 4th-root-of-unity weighted Takenaka–Malmquist Cauchy–Schwarz witness** (`eval_tm_unit4_from_f`, family `11`): for separated roots where unweighted Cauchy–Schwarz $\sum_{j=1}^3 |c_j| |\phi_j|$ peaks around $6.7648 > 27/4$, choosing unit complex multipliers $u_j \in \{1, i, -i\}$ (`|u_j| = 1`, `u_j^{-1} = \bar u_j`) yields a zero-free perturbation $F(z) = \sum_{j=1}^3 c_j \phi_j(z)$ factored via Cauchy–Schwarz with $(u_1, u_2, u_3)$, dropping the separated-root saddle from $6.7648$ down to $6.0715 < 6.749$.
- **Newton–Blaschke squared-kernel witness** across all 6 root permutations (essential when one or more roots lie deep inside the unit disk).

For finite powers $3 \le k \le 1535$, `verify.cpp` uses exact binary $3 \times 3$ triangular Newton matrix powering (`eval_powers_exact`). For $k \ge 1536$ (where $K_0 \ge 1536 > 2 \times 680 \ge 2 |\xi_{\max}|$ across all of Box 4B), `verify.cpp` covers $[1536, \infty)$ in four exact $1/k$-interval blocks (`[1536, 2400]`, `[2401, 4000]`, `[4001, 8000]`, `[8001, \infty)`).

## Running Verification

From the repository root:

```bash
# Run standard-tier controls (independent Python contour-quadrature audit, critical regimes, and negative controls):
python3 -E -B -O tools/verify_certificates.py certificates/cubic-kreiss-power-bounds --tier standard

# Run full all-tier verification (including heavy exhaustive k >= 3 certification):
python3 -E -B -O tools/verify_certificates.py certificates/cubic-kreiss-power-bounds --tier all
```
