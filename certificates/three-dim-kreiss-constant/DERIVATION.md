# Mathematical Derivation of the `three-dim-kreiss-constant` Certificate

This document gives a self-contained derivation linking the Lean 4 reduction target `TruthMines.ArbitraryNormCubicKreiss.BoundedCubicResolventCoverHolds` (`TruthMines/ArbitraryNormCubicKreiss/CubicSharpBanach.lean`, `Defs.lean`) to every coordinate change, domain partition, analytical inequality, and IEEE-754 interval enclosure in `verify.cpp` and `verify_rational.py`.

---

## 1. Reduction Target and Rescaled Coordinates

In `Defs.lean`, for $a, b, c \in \mathbb{C}$ and $k \in \mathbb{N}$:
- The divided differences are $D_k(x, y) = \sum_{j=0}^{k-1} x^j y^{k-1-j}$ (`dividedDiff`) and $D^{(3)}_k(a, b, c) = \sum_{i+j+l=k-2} a^i b^j c^l$ (`dividedDiff3`).
- For probes $z_1, z_2, z_3 \in \mathbb{C}$ with $|z_i| > 1$, the probe numerators are
  $$\Phi_k(a, b, c; z_w) = D_k(b, c) - D^{(3)}_k(a, b, c)(z_w - a),$$
  $$\Psi_k(a, b, c; z_p, z_q) = \bigl(b^k + (c - a) D_k(b, c)\bigr) - D_k(b, c)\bigl((z_p - a) + (z_q - a)\bigr) + D^{(3)}_k(a, b, c)(z_p - a)(z_q - a).$$
- By `cubic_resolvent_two_point` and `cubic_resolvent_three_point` (`Defs.lean`), using $\|1\| \le 1 \le K(A)$ and $\|(zI - A)^{-1}\| \le K(A)/(|z| - 1)$, the two-point and three-point resolvent envelopes are:
  $$E_2(a, b, c, k; z_1, z_2) = |\Psi_k(z_1, z_2)| + \frac{|\Phi_k(z_2)|\,|z_1 - a|\,|z_1 - b|\,|z_1 - c|}{|z_1 - z_2|\,(|z_1| - 1)} + \frac{|\Phi_k(z_1)|\,|z_2 - a|\,|z_2 - b|\,|z_2 - c|}{|z_2 - z_1|\,(|z_2| - 1)},$$
  $$E_3(a, b, c, k; z_1, z_2, z_3) = \sum_{\text{cyc}} \frac{|\Psi_k(z_2, z_3)|\,|z_1 - a|\,|z_1 - b|\,|z_1 - c|}{|z_1 - z_2|\,|z_1 - z_3|\,(|z_1| - 1)}.$$

Notice that when $a, b, c$ are distinct, $\Psi_k$ admits the exact Lagrange representation
$$\Psi_k(z_p, z_q) = \frac{a^k (z_p - a)(z_q - a)}{(a - b)(a - c)} + \frac{b^k (z_p - b)(z_q - b)}{(b - a)(b - c)} + \frac{c^k (z_p - c)(z_q - c)}{(c - a)(c - b)},$$
which extends continuously to coalescent triples via the polynomial divided-difference definition above.

### Normalization (`BoundedCubicResolventCoverHolds`)

`CubicSharpBanach.lean` reduces $C(3) \le 27/4$ (using root permutation, `ConjSpace` conjugation, boundary limits $\rho \to 0^+$ and $\rho \to 1^-$, `SecondPower.lean` for $k \le 2$, and `LargeU.lean` for $u \ge 28$) to the normalized domain:
- $k \in \mathbb{N}$ with $k \ge 3$,
- $\rho \in (0, 1)$ with $u := \frac{k(1 - \rho)}{\rho} \in (0, 28)$ (so $\rho = \frac{k}{k + u}$ and $\rho^k = \bigl(\frac{k}{k + u}\bigr)^k$),
- $a = \rho$, $|b| \le \rho$, $|c| \le \rho$, $\operatorname{Im} c \le 0$, and $|\rho - b| \le |\rho - c|$.

Introduce rescaled root displacements $w_b, w_c \in \mathbb{C}$ and rescaled probes $\zeta_i \in \mathbb{C}$ by:
$$b = \rho\Bigl(1 - \frac{w_b}{k}\Bigr), \qquad c = \rho\Bigl(1 - \frac{w_c}{k}\Bigr), \qquad z_i = \rho\Bigl(1 + \frac{\zeta_i}{k}\Bigr).$$
Then $|b| \le \rho \iff |1 - w_b/k| \le 1$, $\operatorname{Im} c \le 0 \iff \operatorname{Im} w_c \ge 0$, and $|\rho - b| \le |\rho - c| \iff d_b := |w_b| \le d_c := |w_c|$. Define the pairwise separation $d_{bc} := |w_b - w_c|$ and the radial damping coordinates
$$v_x := k\Bigl(1 - \frac{|x|}{\rho}\Bigr) = k\Bigl(1 - \bigl|1 - w_x/k\bigr|\Bigr) \in [0, k] \qquad (x \in \{b, c\}).$$
Since $1 - \rho = \rho u / k$, the probe boundary condition $|z_i| > 1$ is equivalent to $k(|1 + \zeta_i/k| - 1) > u$, with
$$|z_i| - 1 = \frac{\rho}{k}\Bigl(k\bigl(|1 + \zeta_i/k| - 1\bigr) - u\Bigr).$$
In particular, if $z_i = \rho(1 + (u + s_i)/k) e^{i\theta}$ with $s_i > 0$, then $|z_i| - 1 = \frac{\rho}{k} s_i$ exactly.

---

## 2. Exhaustive Domain Partition (`grid.json`)

The parameters in `grid.json` are exact rationals: $D_0 = 14$, $S_0 = 19/4 = 4.75$, $V_0 = 13/2 = 6.5$, $V_{\mathrm{cap}} = 8$, `target` $= 27/4$. Both `verify.cpp` and `verify_rational.py` verify that:
1. `u_bands` partitions $[0, 28]$ contiguously with zero gaps or overlaps (58 rational bands).
2. `compact_k_bands` partitions $[3, \infty)$ contiguously (49 bands, final band `[681, -1]` representing $k \ge 681$).
3. `exterior_k_bands` partitions $[7, \infty)$ contiguously (45 bands). For $k \in \{3, 4, 5, 6\}$, every $w \in D_k = \{|1 - w/k| \le 1\}$ has $|w| \le 2k \le 12 < 14 = D_0$, so the exterior regime $d_c \ge D_0$ is empty for $k \le 6$.

On $d_c \ge D_0 = 14$ ($k \ge 7$), the triangle inequality $d_b + d_{bc} \ge d_c \ge 14 > 2 S_0 = 19/2$ implies at most one of $d_b < S_0$ or $d_{bc} < S_0$ can hold, yielding an exhaustive partition into four subregimes:
1. **`DeepInterior`**: $\min(v_b, v_c) \ge V_0 = 13/2$, $d_c \ge 14$.
2. **`T3`**: $d_b \ge S_0$, $d_{bc} \ge S_0$, $d_c \ge 14$, and $\min(v_b, v_c) < V_0$.
3. **`T1`**: $0 \le d_b \le S_0$, $d_c \ge 14$.
4. **`T2`**: $0 \le d_{bc} \le S_0$, $d_c \ge 14$, and $\min(v_b, v_c) \le V_0$.

Every point in the normalized domain falls into either the **Compact Core** ($0 \le d_b \le d_c \le 14$) or one of `DeepInterior`, `T3`, `T1`, `T2`.

### Damping Truncation at $V_{\mathrm{cap}} = 8$
In `T3`, `T1`, and `T2`, any damping coordinate $v_x$ (for $x \in \{b, c\}$) that is not bounded by $V_0$ is compressed via $\tilde{v}_x = \min(v_x, V_{\mathrm{cap}}) \in [0, 8]$. Whenever a sub-box reaches $\tilde{v}_x = 8$, the box represents the unbounded ray $v_x \in [8, k]$; all upper bounds on $|x/\rho|^{k-m} = (1 - v_x/k)^{k-m}$ use only the lower endpoint $v_{x,0}$, while geometric inequalities that depend on an upper bound on $v_x$ either drop the upper cap (using $|x| \le \rho$ or $v_x \le k$) or split out the tail cleanly.

---

## 3. Hardware IEEE-754 `FE_UPWARD` Arithmetic and Elementary Bounds

`verify.cpp` compiles with `-std=c++20 -O3 -frounding-math -ffp-contract=off -Wall -Wextra -Werror`. Every worker thread sets `fesetround(FE_UPWARD)` and runs a runtime self-test (`verify_fpu_upward_mode`) verifying that `1.0 + 1e-30 > 1.0`, `(-1.0) + (-1e-30) < -1.0`, and `sqrt(2.0)^2 > 2.0`.

- **Directed rounding primitives**: Under `FE_UPWARD`, `up_add`, `up_sub`, `up_mul_nn`, `up_div_pos`, and `up_sqrt` round upward (guarded by `asm volatile` optimization barriers `op_barrier`). Lower bounds use sign negation: `dn_add(a, b) = -((-a) + (-b))`, `dn_sub(a, b) = -(b - a)`, `dn_mul_nn(a, b) = -((-a) * b)`, `dn_div_pos(a, b) = -((-a) / b)`, `dn_sqrt(x)` via `std::nextafter(up_sqrt(x), 0)` verified by `r * r <= x`, and `dn_abs_diff(a, b) = (a >= b) ? dn_sub(a, b) : dn_sub(b, a)` for outward-rounded lower bounds on $|a - b|$.
- **Zero `libm` transcendental calls**:
  - `exp_hi16(v)` bounds $e^{-v}$ from above for $v \ge 0$ via $(1 + x + x^2/2 + x^3/6)^{-16}$ with $x = v/16$, valid because $e^x \ge 1 + x + x^2/2 + x^3/6$ for $x \ge 0$.
  - `dec_band_hi(v_lo, k_lo, k_hi, m)` bounds $(1 - v/k)^{k - m}$ on $v \ge v_{\mathrm{lo}} \ge 0$, $k \in [k_{\mathrm{lo}}, k_{\mathrm{hi}}]$: using $1 - t \le e^{-t}$, $(1 - v/k)^{k-m} \le e^{-(1 - m/k)v} \le e^{-(1 - m/k_{\mathrm{lo}}) v_{\mathrm{lo}}}$ for $k \ge k_{\mathrm{lo}} > m$. When $m = 0$ and $k_{\mathrm{hi}} < \infty$, $(1 - v_{\mathrm{lo}}/k)^k$ is increasing in $k$, so $(1 - v_{\mathrm{lo}}/k_{\mathrm{hi}})^{k_{\mathrm{hi}}}$ also applies.
  - `ya_band_hi(k_lo, u0)` bounds $\rho^k = (1 + u/k)^{-k}$ on $k \ge k_{\mathrm{lo}}$, $u \ge u_0$: $(1 + u/k)^{-k}$ is decreasing in $u$ and decreasing in $k$, so $(1 + u/k)^{-k} \le (k_{\mathrm{lo}} / (k_{\mathrm{lo}} + u_0))^{k_{\mathrm{lo}}}$.

### Geometric Distance Identities

Let $p, q \in \mathbb{C}$ lie in the closed disk $|p|, |q| \le \rho$, with $r_p = |p|/\rho = 1 - v_p/k$, $r_q = |q|/\rho = 1 - v_q/k$, and rescaled separation $d_{pq} = (k/\rho)|p - q|$.

1. **Radial probe distance (`ray_dist_rho_hi`, T2, Compact metric)**:
   Place a radial probe along the ray of $p$: $z_p = \rho\bigl(1 + \frac{u + s_p}{k}\bigr)\frac{p}{|p|}$ (when $p \neq 0$, or along $a = \rho$ if $p = 0$), so $|z_p| - 1 = \frac{\rho}{k} s_p$ and $|z_p - p| = \frac{\rho}{k}(u + s_p + v_p)$. Set
   $$\beta_p := \frac{|z_p| - |p|}{|p|} = \frac{u + s_p + v_p}{k - v_p} \ge 0.$$
   Since $z_p = (1 + \beta_p) p$, expanding $|z_p - q|^2 = (1 + \beta_p)|p - q|^2 + \beta_p(|z_p|^2 - |q|^2 - \beta_p |p|^2)$ in terms of $|p|/\rho = 1 - v_p/k$, $|q|/\rho = 1 - v_q/k$, and $|z_p|/\rho = 1 + (u + s_p)/k$ gives the exact identity:
   $$\frac{k^2}{\rho^2}|z_p - q|^2 = (1 + \beta_p) d_{pq}^2 + \beta_p\Bigl(k(u + s_p + 2 v_q - v_p) - v_p(u + s_p) - v_q^2\Bigr).$$
   Since $v_p(u + s_p) + v_q^2 \ge 0$, this yields the exact upper bound used in `verify.cpp` (`check_T2_box` and `metric_compact_box_hi`):
   $$\frac{k^2}{\rho^2}|z_p - q|^2 \le (1 + \beta_p) d_{pq}^2 + k \beta_p \max\bigl(0,\, u + s_p + 2 v_q - v_p\bigr).$$
   For $p = a = \rho$ ($v_a = 0$, $\beta_a = (u + s_a)/k$), this specializes to `ray_dist_rho_hi`:
   $$\frac{k^2}{\rho^2}|z_a - q|^2 = \Bigl(1 + \frac{u + s_a}{k}\Bigr) d_q^2 + (u + s_a)(u + s_a + 2 v_q) - \frac{u + s_a}{k} v_q^2.$$

2. **Chord lower bound between two radial probes (`chord_lo_band`)**:
   For radial probes $z_p = \rho(1 + (u + s_p)/k) e^{i\theta_p}$ and $z_q = \rho(1 + (u + s_q)/k) e^{i\theta_q}$, writing $R_p = 1 + (u+s_p)/k \ge 1$ and $R_q = 1 + (u+s_q)/k \ge 1$:
   $$\frac{k^2}{\rho^2}|z_p - z_q|^2 = (s_p - s_q)^2 + \frac{R_p R_q}{r_p r_q}\bigl(d_{pq}^2 - (v_p - v_q)^2\bigr) \ge (s_p - s_q)^2 + \max\bigl(0,\, d_{pq}^2 - (v_p - v_q)^2\bigr),$$
   since $R_p R_q \ge 1 \ge r_p r_q > 0$.

3. **Ratio $|z_p - q| / |z_p - z_q|$ (`zx_y_ov_zx_zy_hi`)**:
   By the triangle inequality, $|z_p - q| \le |z_p - z_q| + |z_q - q|$, so $|z_p - q|/|z_p - z_q| \le 1 + |z_q - q|/|z_p - z_q|$. Simultaneously, using $|z_p - q|$ from (1) divided by $|z_p - z_q|$ from (2) gives a second bound; `verify.cpp` takes the minimum.

4. **Midpoint ray distances (`midpoint_ray_p_hi`, `midpoint_ray_prod_hi`)**:
   For a coalescent pair $(p, q)$ with midpoint $m = (p + q)/2$ and separation $d_{pq} = (k/\rho)|p - q|$, letting $W = u + s_m + v_m$, $H = d_{pq}/2$, and $\Delta v = |v_p - v_q|$, the parallelogram law gives $(k/\rho)^2|z_m - p|^2 \le W^2 + H^2 - W\Delta v$ (for the closer point) and $(k/\rho)^4 |z_m - p|^2|z_m - q|^2 \le (W^2 + H^2)^2 - W^2 (\Delta v)^2$. Both quadratics in $W$ are convex, so their maxima over $W \in [W_0, W_1]$ occur at the endpoints.

---

## 4. Exterior Regime ($d_c \ge D_0 = 14$, $k \ge 7$, $0 < u < 28$)

### 4A. `DeepInterior` ($\min(v_b, v_c) \ge V_0 = 13/2$, $d_c \ge 14$)
Let $D_1 = 4 V_0 = 26$. Since $|b| \le \rho(1 - V_0/k)$ and $|c| \le \rho(1 - V_0/k)$, we have $d_c \le 2k - V_0$, so $k \ge \lceil (D_0 + V_0)/2 \rceil$. For $m \in \{1, 2\}$, $d_c^m (1 - d_c/(4k))^{k-1}$ is strictly decreasing on $d_c \ge D_1 = 26$ (since $D_1/4 = V_0 = 6.5 > 2$). `deep_interior_cell_hi` (and identically `deep_interior_cell_hi_rat` in exact `Fraction` arithmetic in `verify_rational.py`) splits into four exhaustive subcases:
- **Case 1** ($\min(v_b, v_c) \ge \max(V_0, 0.25 d_c)$): Two symmetric conjugate probes $z_{1,2} = \rho(1 + (u + s \pm i\tau)/k)$ around $a = \rho$, tested over 3 `(s, tau)` pairs. The $a$-term uses $\rho^k$, while the $b, c$ terms are damped by $(1 - v/k)^{k-1}$ and bounded via the monotonicity cutoff at $D_1 = 26$.
- **Case 2a** ($d_{bc} \ge S_0$, $v_c \le 0.25 d_c$, $d_c \ge D_1$): Two radial probes on $(a, c)$ with $s_a = \max(0.8, 0.8 u_1)$ and $s_c = 1 + 0.25 v_c$. Then $w_c = u + 1 + 1.25 v_c$ satisfies $w_c / s_c < u_1 + 5$, the geometric chord factor satisfies $c_{13} \ge \sqrt{1 - (v_c/d_c)^2} \ge \sqrt{15}/4$, and $v_c \le v_b + d_{bc}$ gives $(1 + w_c/d_{bc}) e^{-v_b} \le (2.25 + (u_1 + 1 + 1.25 V_0)/S_0) e^{-V_0}$.
- **Case 2bi** ($d_{bc} \ge S_0$, $v_c > 0.25 d_c$, $v_b \le \min(0.25 d_c, 0.5 d_b)$): Two radial probes on $(a, b)$ with $s_b = 1 + 0.25 v_b$, $d_b \ge 2 v_b \ge 2 V_0$, $c_{12} \ge \sqrt{3}/2$, and $r_{2a} \le 1.625 + (u_1 + 1)/(2 V_0)$.
- **Case 2bii** ($d_{bc} \ge S_0$, $v_c > 0.25 d_c$, $0.5 d_b < v_b \le 0.25 d_c$): Since $d_b < 2 v_b \le 0.5 d_c$, the triangle inequality gives $d_{bc} \ge d_c - d_b > 0.5 d_c$; symmetric conjugate probes around $a = \rho$ close the cell.
- **Case 3** ($d_{bc} < S_0$, $d_c \ge D_1$, $\min(v_b, v_c) < 0.25 d_c$): Three-point probes $(z_0, z_1, z_2)$ with a radial probe $z_0$ on $a$ and symmetric transverse probes $z_{1,2}$ around $m = (b + c)/2$ with $s_m = 1.5 + 0.35 v_m \ge A_{\min} = 1.5 + 0.35 V_0$ and $\tau_m = 1.6 s_m$. Then $w_m = u + 1.5 + 1.35 v_m = \frac{27}{7} s_m + (u - \frac{30}{7})$ gives $w_m / s_m \le \frac{27}{7} + \max(0, u_1 - \frac{30}{7}) / A_{\min}$ and $w_m + \tau_m = u + 3.9 + 1.91 v_m$.

Across all $45 \times 58 = 2{,}610$ cells, the global maximum is `6.5199 <= 6.75`.

### 4B. `T3`, `T1`, and `T2`
- **`T3`** ($d_b \ge S_0$, $d_{bc} \ge S_0$, $d_c \ge D_0$, $\min(v_b, v_c) < V_0$): Adaptive 2D branch-and-bound on $(\tilde{v}_b, \tilde{v}_c) \in [0, V_{\mathrm{cap}}]^2 \setminus [V_0, V_{\mathrm{cap}}]^2$. Each leaf evaluates a 3-ray probe $(z_a, z_b, z_c)$ (and 2-ray fallbacks when $v_b$ or $v_c$ is large) using `chord_lo_band` and `zx_y_ov_zx_zy_hi` to upper-bound the Lagrange form of $E_3$.
- **`T1`** ($0 \le d_b \le S_0$, $d_c \ge D_0$): Reparametrized by $(v_b, e_b, \tilde{v}_c)$ where $e_b = d_b - v_b \ge 0$ (excess over radial separation). For small $d_b$ (coalescent $(a, b)$ pair), the $(a, b)$ contribution to $\Psi_k(z_p, z_q)$ is enclosed without $1/d_b$ blow-up via the Hermite-Genocchi integral (`hg_diff_hi`):
  $$D_k(a, b) = \int_0^1 k \bigl((1-t)a + t b\bigr)^{k-1}\,dt,$$
  expanding around the midpoint $m = (a + b)/2$ to 4th order in $d_b$, with the midpoint radius bounded by $|m|^2 = \frac{1}{2}(|a|^2 + |b|^2) - \frac{1}{4}|a - b|^2$.
- **`T2`** ($0 \le d_{bc} \le S_0$, $d_c \ge D_0$, $\min(v_b, v_c) \le V_0$): By symmetry of $(b, c)$ in $E_2$ and $E_3$, relabel the pair as $(x, y)$ with $v_x \le v_y$, $v_x \in [0, V_0]$, $\Delta v = v_y - v_x \in [0, d_{bc}]$, and $e_{bc} = d_{bc} - \Delta v \ge 0$. Adaptive 3D branch-and-bound on $(v_x, \Delta v, e_{bc})$ combines 3-ray probes (for separated $b, c$), 2-ray probes, and symmetric transverse probes around $m = (x + y)/2$ with Hermite-Genocchi pair enclosure (`hg_t2_pair_hi`) and the exact radial probe distance identity from Section 3.

---

## 5. Compact Core ($0 \le d_b \le d_c \le D_0 = 14$, $k \ge 3$, $0 < u < 28$)

In the compact core, $w_b = x_b + i y_b$ and $w_c = x_c + i y_c$ lie in the bounded region
$$x_b, x_c \in [0, D_0], \qquad y_b \in [-D_0, D_0], \qquad y_c \in [0, D_0],$$
subject to the disk constraints $|1 - w_x/k| \le 1$ (equivalently $x_x^2 + y_x^2 \le 2 k x_x$) and ordering $|w_b| \le |w_c| \le D_0$. A 4D box $B = [x_{b0}, x_{b1}] \times [y_{b0}, y_{b1}] \times [x_{c0}, x_{c1}] \times [y_{c0}, y_{c1}]$ is pruned whenever either disk constraint or the ordering constraint is provably infeasible on $B$ (verified via outward-rounded interval arithmetic).

### 5A. Metric Fast-Reject (`metric_compact_box_hi`)
Before running Taylor-model enclosures, each feasible compact box computes outward-rounded box bounds on $(v_b, v_c, d_b, d_c, d_{bc})$ and tests two fast metric bounds:
- **`M1`** (when $d_{bc}$ is small compared to $d_b, d_c$ and the midpoint $m = (b + c)/2$ is bounded away from $0$, guarded by `S.vr1 < kl - 0.15 && dmr_sq_lo > 0.01`): places a radial probe on $a$ and symmetric transverse probes around $m$, using `hg_t2_pair_hi` and the exact radial probe distance identity.
- **`MSYM`** (when $\min(v_b, v_c)$ is large): places symmetric conjugate probes around $a = \rho$.

### 5B. First-Order Complex Taylor Models (`TM1`)
For every remaining box $B$ with center $(w_{b,\mathrm{mid}}, w_{c,\mathrm{mid}})$ and half-widths $(\delta_b, \delta_c)$ (where $\delta_x = \sqrt{(r_{x,x})^2 + (r_{x,y})^2}$ bounds $|w_x - w_{x,\mathrm{mid}}|$):
- A first-order two-variable complex Taylor model represents an analytic function $f(w_b, w_c)$ as
  $$f(w_b, w_c) = c_0 + g_b (w_b - w_{b,\mathrm{mid}}) + g_c (w_c - w_{c,\mathrm{mid}}) + R, \qquad |R| \le r,$$
  with outward-rounded error radius $r$ propagated rigorously through addition, subtraction, multiplication, scalar scaling, and division.
- **Uniform $k$-band leaf enclosure**: On a $k$-band $[k_{\mathrm{lo}}, k_{\mathrm{hi}}]$ (including the infinite tail $[681, \infty)$), $(1 - w/k)^k$ and its derivatives in $w$ are enclosed uniformly across all $k \in [k_{\mathrm{lo}}, k_{\mathrm{hi}}]$ using the exact log-series / Bernstein bounds on $g_k(w) = (1 - w/k)^k$ for $|1 - w/k| \le 1$, so the resulting `TM1` enclosure of $\Phi_k$ and $\Psi_k$ holds simultaneously for **every** integer $k \in [k_{\mathrm{lo}}, k_{\mathrm{hi}}]$.
- **Three complementary `TM1` evaluation strategies** eliminate removable singularities at root coalescence:
  1. **Centered Lagrange**: used when $d_b, d_c, d_{bc}$ are all bounded away from $0$ on $B$.
  2. **2+1 Divided Difference**: used when one pair (e.g., $(a, b)$ or $(b, c)$) is close while the third root is separated; evaluates the close pair via an 18-term power series around their midpoint and combines with the third root without dividing by the small separation.
  3. **18-Term Centroid Hermite-Genocchi Series**: used when all three roots are mutually close; expands $D_k$ and $D^{(3)}_k$ around the centroid $\bar{w} = (0 + w_b + w_c)/3$ to degree 18 with an explicit outward-rounded geometric tail bound.
- **Probe selection (`try_compact_3pt`, `try_compact_2pt`)**: Given fixed candidate probes $z_i = \rho(1 + \zeta_i/k)$ chosen from the box center (with $|z_i| > 1$ verified rigorously via outward-rounded lower bounds on $k(|1 + \zeta_i/k| - 1) - u_1 > 0$ and pairwise probe separations bounded below via `dn_hypot(dn_abs_diff(...), dn_abs_diff(...))`), `verify.cpp` evaluates the `TM1` enclosure of $E_3$ or $E_2$ and accepts the box if the upper bound is $\le 27/4$. Otherwise, the box is bisected along its widest coordinate and pushed onto the work stack.

---

## 6. Verification Architecture (`verify.cpp` vs. `verify_rational.py`)

- **`verify.cpp`** is the exhaustive IEEE-754 `FE_UPWARD` interval verifier covering the entire domain of `BoundedCubicResolventCoverHolds`:
  - `tier = "standard"` runs `--part exterior` (`DeepInterior`, `T3`, `T1`, `T2` across all 45 `exterior_k_bands` and 58 `u_bands`) plus negative tamper checks.
  - `tier = "heavy"` runs `--part compact-a` through `--part compact-e` (all 49 `compact_k_bands` and 58 `u_bands`, covering $0 \le d_b \le d_c \le 14$) plus negative tamper checks.
  - **Both** `standard` and `heavy` claims are jointly required to discharge `BoundedCubicResolventCoverHolds`.
- **`verify_rational.py`** is a pure Python 3.12 standard-library exact `fractions.Fraction` + `math.isqrt` audit script (zero floating-point arithmetic, zero `assert` statements) that:
  1. Audits all `grid.json` schema and partition-exhaustiveness invariants.
  2. Independently certifies all $45 \times 58 = 2{,}610$ `DeepInterior` cells in exact rational arithmetic (matching `verify.cpp`'s `max_deep = 6.5199 <= 6.75`).
  3. Directly evaluates Lean's exact `cubicTwoPointEnvelope` and `cubicThreePointEnvelope` (`Defs.lean`) in $\mathbb{Q}(i)$ on 42 benchmark configurations (coalescent, 2+1 cluster, boundary-spread, and handoff points) and verifies $27/4 < 3e$ rationally.
  - Note: `verify_rational.py` does **not** independently verify `T1`, `T2`, `T3`, or `CompactCore`; those regimes are certified exclusively by `verify.cpp`.
