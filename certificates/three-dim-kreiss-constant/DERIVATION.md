# Mathematical Derivation of the `three-dim-kreiss-constant` Certificate

This document gives a self-contained derivation linking the Lean 4 reduction target `TruthMines.ArbitraryNormCubicKreiss.BoundedCubicResolventCoverHolds` (`TruthMines/ArbitraryNormCubicKreiss/CubicSharpBanach.lean`, `Defs.lean`) to every coordinate change, domain partition, analytical inequality, Hermite-Genocchi midpoint expansion, uniform $k$-band perturbation bound, and IEEE-754 interval / Taylor-model enclosure in `verify.cpp` and `verify_rational.py`.

---

## 1. Reduction Target and Rescaled Coordinates

In `Defs.lean`, for $a, b, c \in \mathbb{C}$ and $k \in \mathbb{N}$:
- The divided differences are $D_k(x, y) = \sum_{j=0}^{k-1} x^j y^{k-1-j}$ (`dividedDiff`) and $D^{(3)}_k(a, b, c) = \sum_{i+j+l=k-2} a^i b^j c^l$ (`dividedDiff3`).
- For probes $z_1, z_2, z_3 \in \mathbb{C}$ with $|z_i| > 1$, the probe numerators (`cubicPhi` and `cubicPsi`) are
  $$\Phi_k(a, b, c; z_w) = D_k(b, c) - D^{(3)}_k(a, b, c)(z_w - a) = \bigl[a, b, c;\, (\zeta - z_w)\zeta^k\bigr],$$
  $$\Psi_k(a, b, c; z_p, z_q) = \bigl(b^k + (c - a) D_k(b, c)\bigr) - D_k(b, c)\bigl((z_p - a) + (z_q - a)\bigr) + D^{(3)}_k(a, b, c)(z_p - a)(z_q - a) = \bigl[a, b, c;\, (\zeta - z_p)(\zeta - z_q)\zeta^k\bigr].$$
- By `cubic_resolvent_two_point` and `cubic_resolvent_three_point` (`Defs.lean`), using $\|1\| \le 1 \le K(A)$ and $\|(zI - A)^{-1}\| \le K(A)/(|z| - 1)$, the two-point and three-point resolvent envelopes (`cubicTwoPointEnvelope` and `cubicThreePointEnvelope`) are:
  $$E_2(a, b, c, k; z_1, z_2) = |\Psi_k(z_1, z_2)| + \frac{|\Phi_k(z_2)|\,|z_1 - a|\,|z_1 - b|\,|z_1 - c|}{|z_1 - z_2|\,(|z_1| - 1)} + \frac{|\Phi_k(z_1)|\,|z_2 - a|\,|z_2 - b|\,|z_2 - c|}{|z_2 - z_1|\,(|z_2| - 1)},$$
  $$E_3(a, b, c, k; z_1, z_2, z_3) = \sum_{\text{cyc}} \frac{|\Psi_k(z_2, z_3)|\,|z_1 - a|\,|z_1 - b|\,|z_1 - c|}{|z_1 - z_2|\,|z_1 - z_3|\,(|z_1| - 1)}.$$

When $a, b, c$ are distinct, $\Phi_k$ and $\Psi_k$ admit the exact Lagrange representations
$$\Phi_k(z_w) = -\frac{a^k (z_w - a)}{(a - b)(a - c)} - \frac{b^k (z_w - b)}{(b - a)(b - c)} - \frac{c^k (z_w - c)}{(c - a)(c - b)},$$
$$\Psi_k(z_p, z_q) = \frac{a^k (z_p - a)(z_q - a)}{(a - b)(a - c)} + \frac{b^k (z_p - b)(z_q - b)}{(b - a)(b - c)} + \frac{c^k (z_p - c)(z_q - c)}{(c - a)(c - b)},$$
which extend continuously to coalescent triples via the polynomial divided-difference definitions above.

### Normalization (`BoundedCubicResolventCoverHolds`)

`CubicSharpBanach.lean` reduces $C(3) \le 27/4$ (using root permutation, `ConjSpace` conjugation, boundary limits $\rho \to 0^+$ and $\rho \to 1^-$, `SecondPower.lean` for $k \le 2$, and `LargeU.lean` for $u \ge 28$) to the normalized domain:
- $k \in \mathbb{N}$ with $k \ge 3$,
- $\rho \in (0, 1)$ with $u := \frac{k(1 - \rho)}{\rho} \in (0, 28)$ (so $\rho = \frac{k}{k + u}$ and $\rho^k = \bigl(\frac{k}{k + u}\bigr)^k$),
- $a = \rho$, $|b| \le \rho$, $|c| \le \rho$, $\operatorname{Im} c \le 0$, and $|\rho - b| \le |\rho - c|$.

Introduce rescaled root displacements $w_b, w_c \in \mathbb{C}$ and rescaled probes $\zeta_i \in \mathbb{C}$ by:
$$b = \rho\Bigl(1 - \frac{w_b}{k}\Bigr), \qquad c = \rho\Bigl(1 - \frac{w_c}{k}\Bigr), \qquad z_i = \rho\Bigl(1 + \frac{\zeta_i}{k}\Bigr).$$
Then $|b| \le \rho \iff w_b \in D_k := \{w \in \mathbb{C} : |1 - w/k| \le 1\}$, $\operatorname{Im} c \le 0 \iff \operatorname{Im} w_c \ge 0$, and $|\rho - b| \le |\rho - c| \iff d_b := |w_b| \le d_c := |w_c|$. Define the pairwise separation $d_{bc} := |w_b - w_c|$ and the radial damping coordinates
$$v_x := k\Bigl(1 - \frac{|x|}{\rho}\Bigr) = k\Bigl(1 - \bigl|1 - w_x/k\bigr|\Bigr) \in [0, k] \qquad (x \in \{b, c\}).$$
For $w_x = x_x + i y_x \in D_k$ with $d_x = |w_x|$, the algebraic identity
$$\Bigl(1 - \frac{x_x}{k} + \frac{d_x^2}{2 k^2}\Bigr)^2 - \bigl|1 - w_x/k\bigr|^2 = \Bigl(\frac{x_x}{k} - \frac{d_x^2}{2 k^2}\Bigr)^2 \ge 0$$
together with $1 - \frac{x_x}{k} + \frac{d_x^2}{2 k^2} = \frac{1}{2}\bigl(1 + |1 - w_x/k|^2\bigr) \ge \frac{1}{2} > 0$ yields the exact lower bound $v_x \ge \max\bigl(0,\, x_x - \frac{d_x^2}{2k}\bigr)$ used on compact 4D boxes.

Since $1 - \rho = \rho u / k$, the probe condition $|z_i| > 1$ is equivalent to $g_k(\zeta_i) - u > 0$, where
$$g_k(\zeta) := \sqrt{(k + \operatorname{Re}\zeta)^2 + (\operatorname{Im}\zeta)^2} - k, \qquad |z_i| - 1 = \frac{\rho}{k}\bigl(g_k(\zeta_i) - u\bigr).$$
In particular, if $z_i = \rho(1 + (u + s_i)/k) e^{i\theta}$ with $s_i > 0$, then $|z_i| - 1 = \frac{\rho}{k} s_i$ exactly.

---

## 2. Exhaustive Domain Partition (`grid.json`)

The parameters in `grid.json` are exact rationals: $D_0 = 14$, $S_0 = 19/4 = 4.75$, $V_0 = 13/2 = 6.5$, $V_{\mathrm{cap}} = 8$, `target` $= 27/4$. Both `verify.cpp` and `verify_rational.py` verify that:
1. `u_bands` partitions $[0, 28]$ contiguously with zero gaps or overlaps (58 rational bands).
2. `compact_k_bands` partitions $[3, \infty)$ contiguously (49 bands, final band `[681, -1]` representing $k \ge 681$).
3. `exterior_k_bands` partitions $[7, \infty)$ contiguously (45 bands). For $k \in \{3, 4, 5, 6\}$, every $w \in D_k$ has $|w| \le 2k \le 12 < 14 = D_0$, so the exterior regime $d_c \ge D_0$ is empty for $k \le 6$.

On $d_c \ge D_0 = 14$ ($k \ge 7$), the triangle inequality $d_b + d_{bc} \ge d_c \ge 14 > 2 S_0 = 19/2$ implies at most one of $d_b < S_0$ or $d_{bc} < S_0$ can hold, yielding an exhaustive partition into four subregimes:
1. **`DeepInterior`**: $\min(v_b, v_c) \ge V_0 = 13/2$, $d_c \ge 14$.
2. **`T3`**: $d_b \ge S_0$, $d_{bc} \ge S_0$, $d_c \ge 14$, and $\min(v_b, v_c) < V_0$.
3. **`T1`**: $0 \le d_b \le S_0$, $d_c \ge 14$.
4. **`T2`**: $0 \le d_{bc} \le S_0$, $d_c \ge 14$, and $\min(v_b, v_c) \le V_0$.

Every point in the normalized domain falls into either the **Compact Core** ($0 \le d_b \le d_c \le 14$) or one of `DeepInterior`, `T3`, `T1`, `T2`.

### Damping Truncation at $V_{\mathrm{cap}} = 8$
In `T3` and `T1`, any damping coordinate $v_x$ (for $x \in \{b, c\}$) not bounded by $V_0$ is compressed via $\tilde{v}_x = \min(v_x, V_{\mathrm{cap}}) \in [0, 8]$. Whenever a sub-box reaches $\tilde{v}_{x,1} \ge V_{\mathrm{cap}}$, `x_valid` is set to `false` and the box represents the full ray $v_x \in [\tilde{v}_{x,0}, k]$: upper bounds on $|x/\rho|^{k-m} = (1 - v_x/k)^{k-m}$ depend only on the lower endpoint $\tilde{v}_{x,0}$, while geometric distance formulas that require an upper bound on $v_x$ are disabled when `!x_valid` in favor of universal triangle-inequality bounds (`1 + wa / D0`, `1 + wb / dbc_min`, etc.).

---

## 3. Hardware IEEE-754 `FE_UPWARD` Arithmetic, Geometric Identities, and Midpoint Expansions

`verify.cpp` compiles with `-std=c++20 -O3 -pthread -frounding-math -ffp-contract=off -Wall -Wextra -Werror`. The main thread and every worker thread call `verify_ieee754_rounding()`, which sets `fesetround(FE_UPWARD)` and verifies at runtime that `dn_div_pos(1.0, 3.0) < up_div_pos(1.0, 3.0)` and `dn_add(1.0, 1e-17) == 1.0 && up_add(1.0, 1e-17) > 1.0`.

- **Directed rounding primitives**: Under `FE_UPWARD`, `up_add`, `up_sub`, `up_mul_nn`, `up_div_pos`, and `up_sqrt` round upward (each operand guarded by an `asm volatile` optimization barrier `opaque`). Lower bounds use exact sign negation: `dn_add(a, b) = -((-a) + (-b))`, `dn_sub(a, b) = -(b - a)`, `dn_mul_nn(a, b) = -((-a) * b)`, `dn_div_pos(a, b) = -((-a) / b)`, `dn_sqrt(a)` returns `std::min(s, dn_div_pos(a, s))` for `s = up_sqrt(a)` (since $s \ge \sqrt{a} > 0 \implies a/s \le \sqrt{a}$, hence $\mathrm{dn\_div\_pos}(a, s) \le a/s \le \sqrt{a}$), and `dn_abs_diff(a, b) = (a >= b) ? dn_sub(a, b) : dn_sub(b, a)` for outward-rounded lower bounds on $|a - b|$. Soundness relies on the C++ compiler honoring IEEE-754 `FE_UPWARD` under `-O3 -frounding-math -ffp-contract=off` together with the `opaque` inline-assembly barriers (checked on every thread by `verify_ieee754_rounding()`). Plain `double` expressions used solely for heuristic candidate-probe selection (such as `sm_opt` or `make_ray_zeta`) do not affect soundness because acceptance always re-evaluates the chosen `double` probe coordinates through the outward-rounded envelope checks; exact half-integer / quarter-integer binary rationals used in empty-region pruning (`0.5`, `0.25`, `2.0 * k_hi`) represent exact dyadic operations.
- **Zero `libm` transcendental calls**:
  - `exp_hi16(v)` bounds $e^{-v}$ from above for $v \ge 0$ via $(1 + x + x^2/2 + x^3/6)^{-16}$ with $x = v/16$, valid because $e^x \ge 1 + x + x^2/2 + x^3/6$ for all $x \ge 0$.
  - `dec_band_hi(v_lo, k_lo, k_hi, m)` bounds $(1 - v/k)^{k - m}$ on $v \ge v_{\mathrm{lo}} \ge 0$, $k \in [k_{\mathrm{lo}}, k_{\mathrm{hi}}]$: for $k \ge k_{\mathrm{lo}} > m$, $1 - v/k \le e^{-v/k}$ gives $(1 - v/k)^{k-m} \le e^{-(1 - m/k_{\mathrm{lo}}) v_{\mathrm{lo}}}$. When $m = 0$ and $k_{\mathrm{hi}} < \infty$, $(1 - v_{\mathrm{lo}}/k)^k$ is increasing in $k$, so $(1 - v_{\mathrm{lo}}/k_{\mathrm{hi}})^{k_{\mathrm{hi}}}$ is also an exact upper bound.
  - `ya_band_hi(k_lo, u0)` bounds $\rho^k = (1 + u/k)^{-k}$ on $k \ge k_{\mathrm{lo}}$, $u \ge u_0$: $(1 + u/k)^{-k}$ is decreasing in both $u$ and $k$, so $(1 + u/k)^{-k} \le \bigl(k_{\mathrm{lo}} / (k_{\mathrm{lo}} + u_0)\bigr)^{k_{\mathrm{lo}}}$.

### Geometric Distance Identities

Let $p, q \in \mathbb{C}$ lie in the closed disk $|p|, |q| \le \rho$, with $r_p = |p|/\rho = 1 - v_p/k$, $r_q = |q|/\rho = 1 - v_q/k$, and rescaled separation $d_{pq} = (k/\rho)|p - q|$.

1. **Radial probe distance (`ray_dist_rho_hi`, `check_T2_box`, `metric_compact_box_hi`)**:
   Place a radial probe along the ray of $p$: $z_p = \rho\bigl(1 + \frac{u + s_p}{k}\bigr)\frac{p}{|p|}$ (for $|p| > 0$, i.e., $v_p < k$), so $|z_p| - 1 = \frac{\rho}{k} s_p$ and $|z_p - p| = \frac{\rho}{k}(u + s_p + v_p)$. Setting $\beta_p := \frac{|z_p| - |p|}{|p|} = \frac{u + s_p + v_p}{k - v_p} \ge 0$ gives $z_p = (1 + \beta_p) p$ and
   $$|z_p - q|^2 = (1 + \beta_p)|p - q|^2 + \beta_p\bigl((1 + \beta_p)|p|^2 - |q|^2\bigr),$$
   $$\frac{k^2}{\rho^2}|z_p - q|^2 = (1 + \beta_p) d_{pq}^2 + \beta_p\Bigl(k(u + s_p + 2 v_q - v_p) - v_p(u + s_p) - v_q^2\Bigr) \le (1 + \beta_p) d_{pq}^2 + k \beta_p \max\bigl(0,\, u + s_p + 2 v_q - v_p\bigr).$$
   Dividing by $d_{pq}^2 \ge D_{\min}^2$ yields `ray_dist_rho_hi` (combined via `std::min` with the universal triangle inequality $1 + w_p / D_{\min}$).

2. **Chord lower bound between two radial probes (`chord_lo_band`)**:
   For radial probes $z_p = \rho R_p e^{i\theta_p}$ and $z_q = \rho R_q e^{i\theta_q}$ with $R_x = 1 + (u + s_x)/k \ge 1$ and $r_x = 1 - v_x/k > 0$:
   $$\frac{k^2}{\rho^2}|z_p - z_q|^2 = (s_p - s_q)^2 + \frac{R_p R_q}{r_p r_q}\bigl(d_{pq}^2 - (v_p - v_q)^2\bigr).$$
   Since $R_p R_q / (r_p r_q) \ge 1$ (sharpened explicitly when $k_{\mathrm{hi}} < \infty$), `chord_lo_band` combines this with the triangle-inequality lower bound $1 - (w_p + w_q)/D_{\min}$.

3. **Ratio $|z_p - q| / |z_p - z_q|$ (`zx_y_ov_zx_zy_hi`)**:
   Writing $z_q = (1 + \gamma) q$ with $\gamma = \frac{u + v_q + s_q}{k - v_q} > 0$, expanding $|z_p - (1 + \gamma)q|^2$ yields the exact identity
   $$(1 + \gamma)|z_p - q|^2 = |z_p - z_q|^2 + \gamma\bigl(|z_p|^2 - (1 + \gamma)|q|^2\bigr),$$
   where $\bigl(|z_p|^2 - (1 + \gamma)|q|^2\bigr)/\rho^2 = \frac{u + 2 s_p - s_q + v_q}{k} + \frac{(u + s_p)^2 + (u + s_q) v_q}{k^2}$, avoiding overestimation when $s_p \approx s_q$ and $d_{pq}$ is moderate.

4. **Midpoint damping bounds across $k$-bands and midpoint ray distances (`vm_lo`, `vm_hi`, `midpoint_ray_p_hi`, `midpoint_ray_prod_hi`)**:
   Let $m = (p + q)/2$ ($|m| > 0$) and $h = (q - p)/2$ ($|h| = \frac{\rho}{2k} d_{pq}$). By Apollonius's theorem, $|m|^2 = \frac{1}{2}(|p|^2 + |q|^2) - |h|^2$ and $4\operatorname{Re}(m\bar{h}) = |q|^2 - |p|^2$. Writing $\bar{v} := \frac{v_p + v_q}{2}$ and $\Delta^2 := \frac{d_{pq}^2 - (v_p - v_q)^2}{4}$ (noting $\Delta^2 \ge 0$ for every geometric pair $(p, q)$ by the reverse triangle inequality $d_{pq} = \frac{k}{\rho}|p - q| \ge \frac{k}{\rho}\bigl||p| - |q|\bigr| = |v_p - v_q|$), the midpoint radial damping $v_m(k; p, q) := k(1 - |m|/\rho)$ satisfies
   $$v_m(k; p, q) = k - \sqrt{\frac{1}{2}\bigl((k - v_p)^2 + (k - v_q)^2\bigr) - \frac{d_{pq}^2}{4}} = \bar{v} + \frac{\Delta^2}{(k - \bar{v}) + \sqrt{(k - \bar{v})^2 - \Delta^2}}.$$
   Because $\Delta^2 \ge 0$ and $k - \bar{v} > 0$, $k \mapsto v_m(k; p, q)$ is **nonincreasing** in $k$ at every geometric configuration $(p, q)$, with $\lim_{k \to \infty} v_m(k; p, q) = \bar{v}$. For every $k \ge k_{\mathrm{lo}}$ (with $k_{\mathrm{lo}} = k_{\mathrm{eff}}$ in `check_T1_box`, `check_T2_box`, and `metric_compact_box_hi`), monotonicity in $k$ first gives $v_m(k; p, q) \le v_m(k_{\mathrm{lo}}; p, q)$, and monotonicity of $v_m(k_{\mathrm{lo}}; \cdot)$ at fixed $k_{\mathrm{lo}}$ in $(v_p, v_q, d_{pq}) \in [0, k_{\mathrm{lo}}]^2 \times \mathbb{R}_{\ge 0}$ then yields
   $$v_m(k; p, q) \le k_{\mathrm{lo}}\Bigl(1 - \sqrt{\frac{1}{2}(r_{p,\mathrm{lo}}^2 + r_{q,\mathrm{lo}}^2) - \frac{d_{pq,1}^2}{4 k_{\mathrm{lo}}^2}}\Bigr) =: v_{m,\mathrm{hi}}$$
   whenever the radicand `rm_lo_sq` is positive. Conversely, $v_m(k; p, q) \ge \bar{v} \ge \frac{1}{2}(v_{p,0} + v_{q,0})$ for all $k$ (including the infinite band $k_{\mathrm{hi}} = \infty$), and whenever $k_{\mathrm{hi}} < \infty$, $v_m(k; p, q) \ge v_m(k_{\mathrm{hi}}; p, q) \ge k_{\mathrm{hi}}\bigl(1 - \sqrt{\max(0, \mathrm{rm\_hi\_sq})}\bigr)$ evaluated at $(k_{\mathrm{hi}}, v_{p,0}, v_{q,0}, d_{pq,0})$, justifying `vm_lo` across `dpq_sinc_hi`, `check_T1_box`, `check_T2_box`, and `metric_compact_box_hi`.

   For a radial probe $z_m = m + \frac{\rho}{k} W \frac{m}{|m|}$ along $m$ (with $W = u + v_m + s_m$ and $H = d_{pq}/2$):
   $$\frac{k^2}{\rho^2}|z_m - p|^2 = \frac{k^2}{\rho^2}|(z_m - m) + h|^2 = W^2 + H^2 - \frac{k}{2\rho |m|} W \bigl(|p|^2 - |q|^2\bigr).$$
   When $v_p \le v_q$ (so $|p| \ge |q|$), $\frac{k}{2\rho |m|}(|p|^2 - |q|^2) = (v_q - v_p)\frac{|p| + |q|}{2|m|} \ge v_q - v_p \ge 0$ (since $|m| \le \frac{1}{2}(|p| + |q|)$), giving $\frac{k^2}{\rho^2}|z_m - p|^2 \le W^2 + H^2 - W\Delta v_0$ (`midpoint_ray_p_hi`, convex in $W$ so maximized at the endpoints of $[W_0, W_1]$). Whenever $v_{p,1} \le v_{q,0}$ is not guaranteed on a box (`metric_compact_box_hi`), `verify.cpp` falls back to the unconditional triangle inequality $\frac{k}{\rho}|z_m - p| \le W_{\mathrm{hi}} + \frac{1}{2} d_{pq,1}$. For the product $|z_m - p|\,|z_m - q|$, decomposing $h = (h_\parallel + i h_\perp)\frac{m}{|m|}$ along the midpoint direction (where $h_\parallel = \frac{\operatorname{Re}(m\bar{h})}{|m|} = \frac{|q|^2 - |p|^2}{4|m|}$ and $h_\parallel^2 + h_\perp^2 = |h|^2$) gives the exact identity
   $$\bigl|(z_m - p)(z_m - q)\bigr|^2 = \bigl|(z_m - m)^2 - h^2\bigr|^2 = \bigl(|z_m - m|^2 - h_\parallel^2 + h_\perp^2\bigr)^2 + 4 h_\parallel^2 h_\perp^2 = \bigl(|z_m - m|^2 + |h|^2\bigr)^2 - 4 |z_m - m|^2 \frac{(\operatorname{Re}(m\bar{h}))^2}{|m|^2},$$
   and therefore $\frac{k^4}{\rho^4}|z_m - p|^2 |z_m - q|^2 = (W^2 + H^2)^2 - W^2\Bigl(\frac{k(|p|^2 - |q|^2)}{2\rho |m|}\Bigr)^2 \le (W^2 + H^2)^2 - W^2 (\Delta v_0)^2$ (`midpoint_ray_prod_hi`, also convex in $W$).

### 4th-Order Midpoint Hermite-Genocchi Expansions (`dpq_sinc_hi`, `pq_cancel_pyth_hi`, `Cm_tay`, `Cj_tay`)

For any holomorphic function $g$ on the segment $[p, q]$ with midpoint $m = (p + q)/2$ and $\delta = q - p$ ($|\delta| = \frac{\rho}{k} d_{pq}$), set $\phi(u) = g(m + u\delta)$ for $u \in [-1/2, 1/2]$. Integrating by parts four times against the even Peano kernel $K_4(u) = \frac{(1/2 - |u|)^4}{24}$ gives:
$$[p, q; g] = \frac{\phi(1/2) - \phi(-1/2)}{\delta} = g'(m) + \frac{\delta^2}{24} g'''(m) + R_5, \qquad R_5 = \delta^4 \int_{-1/2}^{1/2} \frac{(1/2 - |u|)^4}{24} g^{(5)}(m + u\delta)\,du,$$
with $\int_{-1/2}^{1/2} K_4(u)\,du = \frac{1}{1920}$, $\int_{-1/2}^{1/2} u K_4(u)\,du = 0$, and $\int_{-1/2}^{1/2} |u| K_4(u)\,du = \frac{1}{12 \cdot 1920} = \frac{1}{23040}$.

1. **`dpq_sinc_hi`** ($g(\zeta) = \zeta^k$, $k \ge 5$, bounding $|[p, q; \zeta^k]| / (k\rho^{k-1})$):
   Here $g'(m) + \frac{\delta^2}{24} g'''(m) = k m^{k-3}\bigl(m^2 + \alpha k^2 (\delta/2)^2\bigr)$ with $\alpha = \frac{(k-1)(k-2)}{6 k^2} \in [\alpha_{\mathrm{lo}}, \alpha_{\mathrm{hi}}]$. Using $|m^2 + \tilde{c} h^2|^2 = (|m|^2 - \tilde{c}|h|^2)^2 + 4\tilde{c}(\operatorname{Re}(m\bar{h}))^2$ with $2|\operatorname{Re}(m\bar{h})| = \frac{1}{2}\bigl||p|^2 - |q|^2\bigr| \le \frac{\rho^2}{k}\Delta v_1$ bounds the degree-3 main part by $|m/\rho|^{k-3}\sqrt{d_1^2 + \alpha_{\mathrm{hi}}(\Delta v_1)^2}$, and $|R_5|/(k\rho^{k-1}) \le \frac{d_{pq,1}^4}{1920} \sup_{\zeta \in [p,q]} |\zeta/\rho|^{k-5}$.

2. **`Cm_tay` and `Cj_tay`** ($g(\zeta) = (\zeta - z)\zeta^k$ around $m = (p + q)/2$, $k \ge 5$, bounding $|[p, q; (\zeta - z)\zeta^k]|/\rho^k$):
   We have $g'(m) = m^k\bigl(1 - k\frac{z - m}{m}\bigr)$, $g'''(m) = 3k(k-1)m^{k-2}\bigl(1 - \frac{k-2}{3}\frac{z - m}{m}\bigr)$, and $g^{(5)}(\zeta) = 5k(k-1)(k-2)(k-3)\zeta^{k-4} + k(k-1)(k-2)(k-3)(k-4)(\zeta - z)\zeta^{k-5}$.
   - For a radial probe $z = z_m$ along $m$ (`Cm_tay`), $k\frac{z_m - m}{m} = \frac{k w_m}{k - v_m} \in [\mathrm{rat}_{\mathrm{lo}}, \mathrm{rat}_{\mathrm{hi}}]$ is real.
   - For conjugate/transverse probes $z_j = m + \frac{\rho}{k}(w_m \pm i\tau)\frac{m}{|m|}$ (`Cj_tay` in `MSYM`), $k\frac{z_j - m}{m} = f(w_m \pm i\tau)$ with $f = \frac{k}{k - v_m} \in [1, \frac{k_{\mathrm{eff}}}{k_{\mathrm{eff}} - v_{m,\mathrm{hi}}}]$, and $|1 - f(w_m \pm i\tau)|^2$ is convex in $f$, so its maximum occurs at the interval endpoints ($c_{\mathrm{lin}}$ and $l_{1,\mathrm{ms}}$).
   - Writing $|\zeta(u) - z| \le |m - z| + |u|\,|\delta| \le \frac{\rho}{k}(W_{\mathrm{hi}} + |u|\,d_{pq,1})$ and integrating against $K_4(u)$ yields:
     $$\frac{|[p, q; (\zeta - z)\zeta^k]|}{\rho^k} \le c_{\mathrm{lin}} |m/\rho|^k + \frac{d_{pq,1}^2}{8} l_1 |m/\rho|^{k-2} + \frac{d_{pq,1}^4}{384} M_4 + \frac{(W_{\mathrm{hi}} + \frac{1}{12} d_{pq,1})\,d_{pq,1}^4}{1920} M_5,$$
     where $M_r = \sup_{\zeta \in [p, q]} |\zeta/\rho|^{k-r} \le \mathrm{dec\_band\_hi}(\min(v_{p,0}, v_{q,0}), k_{\mathrm{eff}}, k_{\mathrm{hi}}, r)$.

3. **`pq_cancel_pyth_hi`** ($g(\zeta) = (\zeta - z_x)\zeta^k$ on $[a, b]$ with $z_x = (1 + \beta_x)x$, $x \in \{a, b\}$, $k \ge 5$):
   Substituting $m - z_x = -\beta_x m \pm (1 + \beta_x)\frac{\delta}{2}$ into $g'(m)$ and $\frac{\delta^2}{24} g'''(m)$ splits off an exact $\pm \frac{\delta^3}{48} k(k-1)(k-2)(1 + \beta_x) m^{k-3}$ term (bounded after dividing by $\rho^k$ by $\frac{(1 + \beta_{\mathrm{hi}}) d_{b,1}^3}{48}$). For $\zeta(u) = m + u\delta \in [a, b]$, $|\zeta(u) - z_x| \le |z_x - x| + (\frac{1}{2} \pm u)|\delta| \le \frac{\rho}{k}\bigl(w_{v,\mathrm{hi}} + (\frac{1}{2} \pm u) d_{b,1}\bigr)$, whose integral against $K_4(u)$ is $\frac{\rho}{k} \cdot \frac{w_{v,\mathrm{hi}} + \frac{1}{2} d_{b,1}}{1920}$ because $\int_{-1/2}^{1/2} u K_4(u)\,du = 0$.

---

## 4. Exterior Regime ($d_c \ge D_0 = 14$, $k \ge 7$, $0 < u < 28$)

### 4A. `DeepInterior` ($\min(v_b, v_c) \ge V_0 = 13/2$, $d_c \ge 14$)
Let $D_1 = 4 V_0 = 26$. Since $|b|, |c| \le \rho(1 - V_0/k)$, we have $d_c \le 2k - V_0$, so $k \ge \lceil (D_0 + V_0)/2 \rceil$. For $m \in \{1, 2\}$, $d_c^m (1 - d_c/(4k))^{k-1}$ is strictly decreasing on $d_c \ge D_1 = 26$ (since $D_1/4 = V_0 = 6.5 > 2$). `deep_interior_cell_hi` (and identically `deep_interior_cell_hi_rat` in exact `Fraction` arithmetic in `verify_rational.py`) splits into five exhaustive closed-form subcases (`val_1`, `val_2a`, `val_2bi`, `val_2bii`, `val_3`):
- **Case 1** ($\min(v_b, v_c) \ge \max(V_0, 0.25 d_c)$): Two symmetric conjugate probes $z_{1,2} = \rho(1 + (u + s \pm i\tau)/k)$ around $a = \rho$, tested over 3 `(s, tau)` pairs, bounding the damped $b, c$ terms via the monotonicity cutoff at $D_1 = 26$.
- **Case 2a** ($d_{bc} \ge S_0$, $v_c \le 0.25 d_c$, $d_c \ge D_1$): Two radial probes on $(a, c)$ with $s_a = \max(0.8, 0.8 u_1)$ and $s_c = 1 + 0.25 v_c$. Then $w_c = u + 1 + 1.25 v_c$ satisfies $w_c / s_c < u_1 + 5$, $c_{13} \ge \sqrt{1 - (v_c/d_c)^2} \ge \sqrt{15}/4$, and $v_c \le v_b + d_{bc}$ gives $(1 + w_c/d_{bc}) e^{-v_b} \le (2.25 + (u_1 + 1 + 1.25 V_0)/S_0) e^{-V_0}$.
- **Case 2bi** ($d_{bc} \ge S_0$, $v_c > 0.25 d_c$, $v_b \le \min(0.25 d_c, 0.5 d_b)$): Two radial probes on $(a, b)$ with $s_b = 1 + 0.25 v_b$, $d_b \ge 2 v_b \ge 2 V_0$, $c_{12} \ge \sqrt{3}/2$, and $r_{2a} \le 1.625 + (u_1 + 1)/(2 V_0)$.
- **Case 2bii** ($d_{bc} \ge S_0$, $v_c > 0.25 d_c$, $0.5 d_b < v_b \le 0.25 d_c$): Since $d_b < 2 v_b \le 0.5 d_c$, the triangle inequality gives $d_{bc} \ge d_c - d_b > 0.5 d_c$; symmetric conjugate probes around $a = \rho$ close the cell.
- **Case 3** ($d_{bc} < S_0$, $d_c \ge D_1$, $\min(v_b, v_c) < 0.25 d_c$): Three-point probes $(z_0, z_1, z_2)$ with a radial probe $z_0$ on $a$ and symmetric transverse probes $z_{1,2}$ around $m = (b + c)/2$ with $s_m = 1.5 + 0.35 v_m \ge A_{\min} = 1.5 + 0.35 V_0$ and $\tau_m = 1.6 s_m$, giving $w_m / s_m \le \frac{27}{7} + \max(0, u_1 - \frac{30}{7}) / A_{\min}$ and $w_m + \tau_m = u + 3.9 + 1.91 v_m$.

Across all $45 \times 58 = 2{,}610$ cells, the global maximum is `6.5199 <= 6.75`.

### 4B. `T3`, `T1`, and `T2`
- **`T3` (`check_T3_box`)** ($d_b \ge S_0$, $d_{bc} \ge S_0$, $d_c \ge D_0$, $\min(v_b, v_c) < V_0$): Adaptive 2D branch-and-bound on $(\tilde{v}_b, \tilde{v}_c) \in [0, V_{\mathrm{cap}}]^2 \setminus [V_0, V_{\mathrm{cap}}]^2$, splitting into four exhaustive metric subcases (`sub = 0`: $d_{bc} \ge 0.5 d_c, S_0 \le d_b \le 16$; `sub = 1`: $d_{bc} \ge 0.5 d_c, d_b \ge 16$; `sub = 2`: $S_0 \le d_{bc} \le 0.5 d_c, 7 \le d_b \le 16$; `sub = 3`: $S_0 \le d_{bc} \le 0.5 d_c, d_b \ge 16$). Each subcase tests `3-RAY` (when `b_valid && c_valid`), `2-RAY` on $(a, b)$ (when `b_valid`), `2-RAY` on $(a, c)$ (when `c_valid`), and 2-point conjugate probes around $a$ (when $d_b \le 16$).
- **`T1` (`check_T1_box`)** ($0 \le d_b \le S_0$, $d_c \ge D_0$): Reparametrized by $(v_b, e_b, \tilde{v}_c)$ where $e_b = d_b - v_b \ge 0$, so $d_{bc} \ge \mathrm{dbc\_min} := D_0 - d_{b,1} \ge 9.25$. Combines five acceptance branches using `dpq_sinc_hi` and `pq_cancel_pyth_hi` on the close pair $(a, b)$: (1) **`M1`** (radial probe $z_m$ along $m = (a + b)/2$ and radial probe $z_c$ along $c$, using `Cm_tay`, `midpoint_ray_p_hi`, and `midpoint_ray_prod_hi`), (2) **`2-RAY` on $(a, b)$** (valid even when `!c_valid`), (3) **`2-RAY` on $(a, c)$** (when `c_valid`), (4) **`3-RAY` on $(a, b, c)$**, and (5) **`MSYM`** (conjugate/transverse probes $z_{1,2}$ around $m = (a + b)/2$ using `Cj_tay`, valid for all $\tilde{v}_c$).
- **`T2` (`check_T2_box`)** ($0 \le d_{bc} \le S_0$, $d_c \ge D_0$, $\min(v_b, v_c) \le V_0$): By symmetry of $(b, c)$ in $E_2$ and $E_3$, relabel $\{b, c\}$ as $\{x, y\}$ with $v_x \le v_y$, $v_x \in [0, V_0]$, $\Delta v = v_y - v_x \in [0, d_{bc}]$, and $e_{bc} = d_{bc} - \Delta v \ge 0$. Because $\{x, y\}$ is ordered by radial damping rather than distance from $a$, individual distances from $a$ satisfy $d_x = \frac{k}{\rho}|x - a| \ge \mathrm{db\_min} := D_0 - d_{bc,1} \ge 9.25$ and $d_y = \frac{k}{\rho}|y - a| \ge \mathrm{db\_min}$ (`d_xa_dd` and `d_ya_dd`), their ratio satisfies $\max(d_x/d_y, d_y/d_x) \le 1 + d_{bc,1}/\mathrm{db\_min} =: \mathrm{ratio\_xy}$, and their symmetric product satisfies $d_x d_y = d_b d_c \ge \mathrm{db\_min} \cdot D_0$. Combines five branches: (1) **`M1`** on $m = (b + c)/2$ and $a$, (2) **`2-RAY` on $(a, x)$**, (3) **`3-RAY` on $(a, x, y)$** (bounding $\Psi_k(z_2, z_3)$ by the minimum of `psi23_dd` and `psi23_lag` $= y_a r_{2a} r_{3a} + y_x \frac{w_b}{\mathrm{db\_min}} \frac{z_{3b}}{d_{bc,0}} + y_y \frac{w_c}{\mathrm{db\_min}} \frac{z_{2c}}{d_{bc,0}}$), (4) **`2-RAY` on $(x, y)$** (placing radial probes $z_2$ on $x$ and $z_3$ on $y$, bounding $|\Psi_k(z_2, z_3)|$ by $\min(\mathrm{psi23\_a}, \mathrm{psi23\_lag})$ with $\mathrm{psi23\_lag} = y_a r_{2a} r_{3a} + y_x \frac{w_x}{d_{bc,0}} \frac{z_{3x}}{\mathrm{db\_min}} + y_y \frac{z_{2y}}{d_{bc,0}} \frac{w_y}{\mathrm{db\_min}}$, and bounding $|\Phi_k(z_3)|\,|z_2 - a|/\rho^{k-1}$ via both node orderings $\frac{1}{|x - a|}\bigl((x - z_3)D_k(x, y) - (a - z_3)D_k(a, y)\bigr)|z_2 - a| \le \bigl(z_{3x}\,\mathrm{dbc\_dd} + r_{3a}(y_a + y_y)\bigr) r_{2a}$ and $\frac{1}{|y - a|}\bigl((y - z_3)D_k(x, y) - (a - z_3)D_k(a, x)\bigr)|z_2 - a| \le \bigl(w_y\,\mathrm{ratio\_xy}\,\mathrm{dbc\_dd} + r_{3a}(y_a + y_x)\bigr) r_{2a}$, symmetrically for $|\Phi_k(z_2)|\,|z_3 - a|$), and (5) **`MSYM`** around $m = (b + c)/2$.

---

## 5. Compact Core ($0 \le d_b \le d_c \le D_0 = 14$, $k \ge 3$, $0 < u < 28$)

In the compact core, $w_b = x_b + i y_b$ and $w_c = x_c + i y_c$ lie in the bounded region
$$x_b, x_c \in [0, D_0], \qquad y_b \in [-D_0, D_0], \qquad y_c \in [0, D_0],$$
subject to the disk constraints $w_x \in D_k \iff x_x^2 + y_x^2 \le 2 k x_x$ and ordering $|w_b| \le |w_c| \le D_0$. A 4D box $B = [x_{b0}, x_{b1}] \times [y_{b0}, y_{b1}] \times [x_{c0}, x_{c1}] \times [y_{c0}, y_{c1}]$ is pruned whenever either disk constraint or $|w_b| \le |w_c| \le D_0$ is provably empty on $B$; on surviving boxes, $|w_b| \le |w_c|$ tightens $d_{b,1} \leftarrow \min(d_{b,1}, d_{c,1})$ and $d_{c,0} \leftarrow \max(d_{c,0}, d_{b,0})$.

- **Per-box exponent lift $k_{\mathrm{eff}}$ and upper damping bounds `vb1`, `vc1`**:
  Since $w_x \in D_k \iff |w_x|^2 \le 2 k x_x$, any box with $x_{x,1} > 0$ requires $k \ge d_{x,0}^2 / (2 x_{x,1})$ for $x \in \{b, c\}$. `verify_compact_range` therefore lifts $k_{\mathrm{lo}}$ on $B$ to $k_{\mathrm{eff}} = \max\bigl(k_{\mathrm{lo}},\, \lceil d_{b,0}^2 / (2 x_{b,1}) \rceil,\, \lceil d_{c,0}^2 / (2 x_{c,1}) \rceil\bigr)$ (pruning $B$ if $k_{\mathrm{hi}} < \infty$ and $k_{\mathrm{eff}} > k_{\mathrm{hi}}$). For the upper damping bounds on $v_x = k - \sqrt{(k - x_x)^2 + y_x^2}$, note that $\partial v_x / \partial x_x = (k - x_x) / \sqrt{(k - x_x)^2 + y_x^2}$ changes sign at $x_x = k$: if $x_{x,1} \le k$ then $v_x \le k - (k - x_{x,1}) = x_{x,1}$, whereas for any $x_x$ we have $v_x \le k - |y_x| \le k - |y_x|_{\mathrm{lo}}$. In `grid.json` (and enforced at runtime in `verify_compact_range` by `if (kh != kl && kl <= D0) fail(...)`), every non-singleton `compact_k_bands` entry satisfies $k_{\mathrm{eff}} \ge k_{\mathrm{lo}} \ge 37 > D_0 = 14 \ge x_{x,1}$ (so $x_{x,1} \le k_{\mathrm{eff}} \le k$ holds for all $k$ in the band and $v_x \le x_{x,1}$), while every band with $k_{\mathrm{lo}} \le D_0$ is a singleton $k = k_{\mathrm{lo}} = k_{\mathrm{hi}} = k_{\mathrm{eff}}$, where `(x_{x,1} <= k_eff) ? x_{x,1} : k_eff - |y_x|_{lo}` is an exact upper bound on $v_x$.

### 5A. Outward-Rounded Scalar Pre-Filters (`verify_compact_range` and `metric_compact_box_hi`)

Before constructing complex Taylor models, each surviving `(B, u_band)` pair runs two direct outward-rounded scalar acceptance checks (a `true` return certifies $E_2 \le 27/4$ or $E_3 \le 27/4$ on the entire box):
1. **Large-$u$ Hermite-Genocchi conjugate-probe filter ($u_0 \ge 2$)**: Places $z_{1,2} = a + \frac{\rho}{k}(w \pm i\tau)$ with $w = u_1 + s$. Representing $\Phi_k(z_j) = \iint_{\Delta_2} \frac{d^2}{d\zeta^2}\bigl((\zeta - z_j)\zeta^k\bigr)\,d\sigma$ and $\Psi_k(z_1, z_2) = \iint_{\Delta_2} \frac{d^2}{d\zeta^2}\bigl((\zeta - z_1)(\zeta - z_2)\zeta^k\bigr)\,d\sigma$ over the 2-simplex $\Delta_2$ of area $1/2$ on $\mathrm{conv}(a, b, c) \subset \{|\zeta| \le \rho\}$ (where $|\zeta - a| \le \frac{\rho}{k} d_{c,1}$ and $|\zeta - z_j| \le \frac{\rho}{k}(r_{za} + d_{c,1}) =: \frac{\rho}{k} r_{zc}$) gives $|\Phi_k(z_j)| \le \frac{k}{\rho}\rho^k(1 + \frac{1}{2} r_{zc})$ and $|\Psi_k(z_1, z_2)| \le \rho^k\bigl(1 + 2(w + d_{c,1}) + \frac{1}{2} r_{zc}^2\bigr)$.
2. **Four-branch scalar metric verifier (`metric_compact_box_hi`)**: Computes outward-rounded box bounds on $(v_b, v_c, d_b, d_c, d_{bc})$ and divided differences (`dab_dd`, `dac_dd`, `dbc_dd` via `dpq_sinc_hi`), then tests:
   - **Branch 1 (`3-RAY` on $(a, b, c)$)**: When $d_{b,0}, d_{c,0}, d_{bc,0} > 0.25$ and $v_{b,1}, v_{c,1} < k_{\mathrm{eff}} - 0.15$, evaluates $E_3$ on three radial probes $(z_a, z_b, z_c)$ combining exact Lagrange bounds ($\Psi_k(z_2, z_3)$ dividing by $d_{b,0} d_{c,0}$, $d_{b,0} d_{bc,0}$, and $d_{bc,0} d_{c,0}$; symmetrically for $\Psi_k(z_1, z_3)$ and $\Psi_k(z_1, z_2)$) with Newton divided-difference bounds using `pq_cancel_pyth_hi`.
   - **Branch 2A (`2-RAY` across all 3 pairings $(p, q; r)$)**: Orders the $(b, c; a)$ pairing so $v_{p,1} < v_{q,0}$ whenever strictly separated, and evaluates $E_2(z_p, z_q)$ for radial probes along $p$ and $q$, combining Lagrange (`psi_lag` using $|z_1 - p|/d_{pq,0} \cdot |z_2 - p|/d_{pr,0}$ on the $p$-term, $|z_1 - q|/d_{pq,0} \cdot |z_2 - q|/d_{qr,0}$ on the $q$-term, and $r_{1r} r_{2r}$ on the $r$-term) with two Newton decompositions (`psi_pq`, `psi_r`, `phi2_z1r`, `phi1_z2r`).
   - **Branch 2B-i (`M1` across all 3 pairings $(p, q; r)$)**: When $k_{\mathrm{eff}} \ge 5$, $d_{pr,0}, d_{qr,0} > 0.35$, $|m/\rho|^2 > 0.01$, $v_{m,\mathrm{hi}} < k_{\mathrm{eff}} - 0.15$, $v_{r,1} < k_{\mathrm{eff}} - 0.15$, and $|m - r|^2 > 0.01$, places radial probes $z_m$ along $m = (p + q)/2$ and $z_r$ along $r$, bounding $|[p, q; (\zeta - z_m)\zeta^k]|/\rho^k$ via `Cm_tay` and $|z_m - p|$ via `midpoint_ray_p_hi` when $v_{p,1} \le v_{q,0}$ (or the unconditional triangle bound $w_{m,\mathrm{hi}} + \frac{1}{2} d_{pq,1}$ otherwise).
   - **Branch 2B-ii (`MSYM` across all 3 pairings $(p, q; r)$)**: Under the same midpoint conditions (without requiring $v_{r,1} < k_{\mathrm{eff}} - 0.15$ or $|m - r|^2 > 0.01$), places conjugate/transverse probes $z_{1,2}$ around $m = (p + q)/2$ and bounds $E_2(z_1, z_2)$ via `Cj_tay` and the midpoint quadratic expansion around $m$.

### 5B. Uniform $k$-Band Perturbation Bounds (`EBandBounds::m012`)

For $t = 1/k \in (0, t_{\mathrm{hi}}]$ ($t_{\mathrm{hi}} = 1/k_{\mathrm{lo}}$) and $\xi \in D_k = \{|1 - t\xi| \le 1\}$, define $E_{t'}(\xi) := (1 - t'\xi)^{1/t'}$ (principal branch on $|t'\xi| < 1$). `EBandBounds::make(k_lo, k_hi)` selects a reference integer exponent $k_{\mathrm{ref}}$ and an outward-rounded bound $\mathrm{dt\_hi} \ge \sup_{k \in [k_{\mathrm{lo}}, k_{\mathrm{hi}}]} |1/k - 1/k_{\mathrm{ref}}|$:
- Singleton band ($k_{\mathrm{lo}} = k_{\mathrm{hi}}$): $k_{\mathrm{ref}} = k_{\mathrm{lo}}$, $\mathrm{dt\_hi} = 0$.
- Finite band ($k_{\mathrm{lo}} < k_{\mathrm{hi}} < \infty$): $k_{\mathrm{ref}} = \lfloor(k_{\mathrm{lo}} + k_{\mathrm{hi}})/2\rfloor$, $\mathrm{dt\_hi} = \max(1/k_{\mathrm{lo}} - 1/k_{\mathrm{ref}},\, 1/k_{\mathrm{ref}} - 1/k_{\mathrm{hi}})$.
- Infinite tail ($k \ge k_{\mathrm{lo}} = 681$, `k_hi = -1`): $k_{\mathrm{ref}} = 2 k_{\mathrm{lo}} = 1362$, so for every $k \ge k_{\mathrm{lo}}$, $1/k \in (0, 1/k_{\mathrm{lo}}]$ lies within $\mathrm{dt\_hi} = \frac{1}{2 k_{\mathrm{lo}}}$ of $1/k_{\mathrm{ref}} = \frac{1}{2 k_{\mathrm{lo}}}$.

Note that in every case $k_{\mathrm{ref}} \ge k_{\mathrm{lo}}$, so the closed segment $I(k)$ between $t = 1/k$ and $t_{\mathrm{ref}} = 1/k_{\mathrm{ref}}$ lies inside $(0, t_{\mathrm{hi}}]$. Moreover, $D_k$ is convex, so whenever the endpoints $0, w_b, w_c \in D_k$, every $\xi$ on $[w_p, w_q]$ or $\mathrm{conv}(0, w_b, w_c)$ satisfies $\xi \in D_k$ (hence $2\operatorname{Re}\xi \ge t|\xi|^2$) and $|\xi| \le W_{\mathrm{hi}}$. When $\mathrm{tw\_hi} := t_{\mathrm{hi}} W_{\mathrm{hi}} < 0.9$ (enforced by `om = 1 - tw_hi > 0.1`), every $t' \in I(k)$ satisfies $|t'\xi| \le \mathrm{tw\_hi} < 0.9$:

1. **Logarithmic $t'$-derivative bound (`g0`)**:
   $$\frac{\partial}{\partial t'} \log E_{t'}(\xi) = -\frac{1}{{t'}^2}\Bigl(\log(1 - t'\xi) + \frac{t'\xi}{1 - t'\xi}\Bigr) = -\xi^2 \sum_{n=2}^\infty \frac{n - 1}{n} (t'\xi)^{n-2}.$$
   Splitting $\frac{n - 1}{n} \le \frac{1}{2}$ for $n = 2$ and $\frac{n - 1}{n} < 1$ for $n \ge 3$ gives, for $|t'\xi| \le \tau := \mathrm{tw\_hi}$,
   $$\Bigl|\frac{\partial}{\partial t'} \log E_{t'}(\xi)\Bigr| \le |\xi|^2 \Bigl(\frac{1}{2} + \frac{\tau}{1 - \tau}\Bigr) = \frac{|\xi|^2 (1 + \tau)}{2(1 - \tau)} \le \frac{W_{\mathrm{hi}}^2 (1 + \mathrm{tw\_hi})}{2(1 - \mathrm{tw\_hi})} =: g_0.$$

2. **Uniform modulus bound $\sup_{t' \in I(k)} |E_{t'}(\xi)| \le \mathrm{Es\_hi}$**:
   - *First bound*: Since $\xi \in D_k \implies 2\operatorname{Re}\xi \ge t|\xi|^2$, for any $t' \in I(k)$ we have $2\operatorname{Re}\xi - t'|\xi|^2 \ge (t - t')|\xi|^2 \ge -\mathrm{dt\_hi}\,W_{\mathrm{hi}}^2$. Hence $|1 - t'\xi|^2 = 1 - t'(2\operatorname{Re}\xi - t'|\xi|^2) \le 1 + t'\,\mathrm{dt\_hi}\,W_{\mathrm{hi}}^2$, and $(1 + x) \le e^x$ gives
     $$|E_{t'}(\xi)| = \bigl(|1 - t'\xi|^2\bigr)^{1/(2 t')} \le e^{\frac{1}{2}\mathrm{dt\_hi}\,W_{\mathrm{hi}}^2} \le \frac{1}{1 - \eta}, \qquad \eta := \frac{1}{2}\mathrm{dt\_hi}\,W_{\mathrm{hi}}^2 < 0.9.$$
   - *Second (damped) bound*: If all $\xi$ in the set also have radial damping $v_\xi \ge v_{\min,\mathrm{lo}} \ge 0$, then at $s = t = 1/k$ we have $|E_t(\xi)| \le \mathrm{dec}_0 := \mathrm{dec\_band\_hi}(v_{\min,\mathrm{lo}}, k_{\mathrm{lo}}, k_{\mathrm{hi}}, 0)$. Integrating $|\partial_s \log E_s(\xi)| \le g_0$ from $t$ to $t'$ gives $|E_{t'}(\xi)| \le \mathrm{dec}_0\,e^{\mathrm{dt\_hi}\,g_0} \le \frac{\mathrm{dec}_0}{1 - \mathrm{dt\_hi}\,g_0}$ whenever $\mathrm{dt\_hi}\,g_0 < 0.9$.

3. **Mixed partial bounds `m0`, `m1`, `m2` on $|\partial_{t'} \partial_\xi^m E_{t'}(\xi)|$**:
   Using $\partial_\xi E_{t'}(\xi) = -\frac{E_{t'}(\xi)}{1 - t'\xi}$ and $\partial_\xi^2 E_{t'}(\xi) = \frac{(1 - t') E_{t'}(\xi)}{(1 - t'\xi)^2}$, differentiating with respect to $t'$ gives:
   - $|\partial_{t'} E_{t'}(\xi)| = |E_{t'}(\xi)|\,|\partial_{t'} \log E_{t'}(\xi)| \le \mathrm{Es\_hi}\cdot g_0 =: m_0$;
   - $\partial_{t'} \partial_\xi E_{t'}(\xi) = -\frac{E_{t'}(\xi)}{1 - t'\xi}\bigl(\partial_{t'} \log E_{t'}(\xi) + \frac{\xi}{1 - t'\xi}\bigr)$, bounded by $\frac{\mathrm{Es\_hi}}{1 - \tau}\bigl(g_0 + \frac{W_{\mathrm{hi}}}{1 - \tau}\bigr) =: m_1$;
   - $\partial_{t'} \partial_\xi^2 E_{t'}(\xi) = \frac{E_{t'}(\xi)}{(1 - t'\xi)^2}\bigl(-1 + (1 - t')\partial_{t'}\log E_{t'}(\xi) + \frac{2(1 - t')\xi}{1 - t'\xi}\bigr)$, bounded (since $0 < 1 - t' < 1$) by $\frac{\mathrm{Es\_hi}}{(1 - \tau)^2}\bigl(1 + g_0 + \frac{2 W_{\mathrm{hi}}}{1 - \tau}\bigr) =: m_2$.

### 5C. First-Order Complex Taylor Models (`TM1`) and the Three Evaluation Strategies

On a box $B$ with center $(w_{b,0}, w_{c,0})$ and complex disk radii $(r_b, r_c)$ ($|w_b - w_{b,0}| \le r_b$, $|w_c - w_{c,0}| \le r_c$), `TM1` represents $f(w_b, w_c) = c_0 + c_b (w_b - w_{b,0}) + c_c (w_c - w_{c,0}) + \rho(w_b, w_c)$ with complex interval coefficients `c0`, `cb`, `cc` (`CIv`) and outward-rounded remainder $|\rho| \le \mathrm{rem}$. Multiplication (`tm1_mul`) and reciprocal (`tm1_inv`, using $\frac{1}{d_0 + \delta} = \frac{1}{d_0} - \frac{\delta}{d_0^2} + \frac{\delta^2}{d_0^2(d_0 + \delta)}$ with $|d_0 + \delta| \ge d_{\min,\mathrm{lo}} > 0$) propagate $O(r_b^2 + r_c^2)$ remainders rigorously.

- **Single-node exponential `TM1` (`tm1_ek_single`)**: At $k_{\mathrm{ref}}$, $E_{1/k_{\mathrm{ref}}}(w_0 + \delta) = (u_0 - \delta/k_{\mathrm{ref}})^{k_{\mathrm{ref}}}$ with $u_0 = 1 - w_0/k_{\mathrm{ref}}$ and $|\delta| \le r$ has exact linear Taylor expansion $u_0^{k_{\mathrm{ref}}} - u_0^{k_{\mathrm{ref}}-1}\delta + R_2$, where by Taylor's theorem $|R_2| \le \frac{k_{\mathrm{ref}}(k_{\mathrm{ref}} - 1)}{2 k_{\mathrm{ref}}^2} r^2 (|u_0| + r/k_{\mathrm{ref}})^{k_{\mathrm{ref}} - 2} = \frac{k_{\mathrm{ref}} - 1}{2 k_{\mathrm{ref}}} r^2 (|u_0| + r/k_{\mathrm{ref}})^{k_{\mathrm{ref}} - 2}$. Adding $\mathrm{dt\_hi}\cdot m_0$ (`Eb_tm`, `Ec_tm`) encloses $(1 - w/k)^k$ uniformly for all $k \in [k_{\mathrm{lo}}, k_{\mathrm{hi}}]$.

To eliminate removable $0/0$ singularities near root coalescence, `precompute_compact_box` precomputes up to three rigorous `TM1` representations of $\Psi_k / a^k$ and $\Phi_k / (k a^{k-1})$:

1. **Centered Lagrange (`P.has_lag`, when $d_{b,0}, d_{c,0}, d_{bc,0} > 0.22$)**:
   Directly forms `inv_Da` $= 1/(w_b w_c)$, `Eb_ov_Db` $= E_t(w_b) / (-w_b(w_c - w_b))$, and `Ec_ov_Dc` $= E_t(w_c) / (-w_c(w_b - w_c))$ via `tm1_inv`.

2. **2+1 Divided Difference (`P.p21[0..2]`, when one pair $(w_p, w_q)$ has $|\delta| \le 2.6$ for $\delta := \frac{1}{2}(w_q - w_p)$ and the third root $w_r$ satisfies $d_{pr,0}, d_{qr,0} > 0.25$)**:
   Centered at $w_m = \frac{1}{2}(w_p + w_q)$ (so $w_p = w_m - \delta$, $w_q = w_m + \delta$, and $w_q - w_p = 2\delta$) with $r_m = 1 - w_m/k_{\mathrm{ref}}$ ($|r_m| \le 1.05$), expanding $E_{1/k_{\mathrm{ref}}}(w_m \mp \delta) = \bigl(r_m \pm \frac{\delta}{k_{\mathrm{ref}}}\bigr)^{k_{\mathrm{ref}}} = \sum_{n=0}^{k_{\mathrm{ref}}} c_{k_{\mathrm{ref}}, n} r_m^{k_{\mathrm{ref}}-n} (\pm\delta)^n$ where $c_{k_{\mathrm{ref}}, n} = \frac{1}{n!}\prod_{i=0}^{n-1}\frac{k_{\mathrm{ref}} - i}{k_{\mathrm{ref}}} \le \frac{1}{n!}$ yields parity-filtered power series in $\delta$ ($N_{\mathrm{DD}} = 16$) for the three pair combinations:
   $$\mathrm{dd}[0] = [w_p, w_q; E_t] = \frac{E_t(w_q) - E_t(w_p)}{2\delta} \Big|_{t=1/k_{\mathrm{ref}}} = -\sum_{\substack{1 \le n \le k_{\mathrm{ref}} \\ n\text{ odd}}} c_{k_{\mathrm{ref}}, n} r_m^{k_{\mathrm{ref}}-n} \delta^{n-1},$$
   $$\mathrm{dd}[1] = \frac{E_t(w_p) + E_t(w_q)}{2} \Big|_{t=1/k_{\mathrm{ref}}} = \sum_{\substack{0 \le n \le k_{\mathrm{ref}} \\ n\text{ even}}} c_{k_{\mathrm{ref}}, n} r_m^{k_{\mathrm{ref}}-n} \delta^n, \qquad \mathrm{dd}[2] = \delta^2 [w_p, w_q; E_t] = \delta^2\,\mathrm{dd}[0].$$
   - *Exact reconstruction of $\Psi_k/a^k$ and $-\Phi_k/(k a^{k-1})$*: Under $\xi_x = a(1 - w_x/k)$ and $z_i = a(1 + \zeta_i/k)$, we have $\xi_x - \xi_y = -\frac{a}{k}(w_x - w_y)$ and $\xi_x - z_i = -\frac{a}{k}(\zeta_i + w_x)$, so $[\xi_a, \xi_b, \xi_c; \cdot] = \frac{k^2}{a^2}[w_p, w_q, w_r; \cdot]$. Hence $\Psi_k(z_1, z_2)/a^k = [w_p, w_q, w_r; F_2]$ with $F_2(w) := (\zeta_1 + w)(\zeta_2 + w) E_t(w)$, and $-\Phi_k(z_w)/(k a^{k-1}) = [w_p, w_q, w_r; G_1]$ with $G_1(w) := (\zeta_w + w) E_t(w)$ (whose modulus equals $|\Phi_k(z_w)|/(k a^{k-1})$). For any function $H(w)$, the linear interpolant at $w_p, w_q$ is $L_{pq}(w) = \frac{1}{2}(H(w_p) + H(w_q)) + (w - w_m)[w_p, w_q; H]$, so evaluating $H(w) - L_{pq}(w)$ at $w_r$ with $B := w_r - w_m$ and $D := (w_r - w_p)(w_r - w_q)$ gives $[w_p, w_q, w_r; H] = \bigl(H(w_r) - (B\,[w_p, w_q; H] + \frac{1}{2}(H(w_p) + H(w_q)))\bigr) D^{-1}$. Writing $\zeta_i + (w_m \pm \delta) = A_i \pm \delta$ ($A_i := \zeta_i + w_m$) yields
     $$[w_p, w_q; F_2] = A_1 A_2\,\mathrm{dd}[0] + (A_1 + A_2)\,\mathrm{dd}[1] + \mathrm{dd}[2] =: \mathrm{dd\_F2}, \qquad [w_p, w_q; G_1] = A_w\,\mathrm{dd}[0] + \mathrm{dd}[1] =: \mathrm{dd\_G1},$$
     matching `compact_psi_zbc_hi`, `compact_psi_only_hi`, and `compact_phi_zbc_hi`.
   - *Truncation tail ($n \ge 17$)*: Since $c_{k_{\mathrm{ref}}, n} \le 1/n!$, $|r_m|^{k_{\mathrm{ref}}-n} \le \max(1, |r_m|_{\sup})^{k_{\mathrm{ref}}-17} =: R_{\mathrm{tail}}$ for $17 \le n \le k_{\mathrm{ref}}$, and $|\delta| \le \delta_{\mathrm{hi}} \le 2.6 < 18$, the tail of `dd[j]` is bounded by $R_{\mathrm{tail}} \sum_{n \ge 17} \frac{\delta_{\mathrm{hi}}^{n + j - 1}}{n!} \le R_{\mathrm{tail}} \frac{\delta_{\mathrm{hi}}^{16 + j}}{17!\,(1 - \delta_{\mathrm{hi}}/18)}$.
   - *$k$-band perturbation*: By the mean-value theorem on $[w_p, w_q]$, $|\partial_{t'} [w_p, w_q; E_{t'}]| \le \sup_{\xi \in [w_p, w_q]} |\partial_{t'}\partial_\xi E_{t'}(\xi)| \le m_1$, $|\partial_{t'}\frac{E_{t'}(w_p) + E_{t'}(w_q)}{2}| \le \frac{1}{2}(m_0 + m_0) = m_0$, and $|\partial_{t'}(\delta^2 [w_p, w_q; E_{t'}])| \le \delta_{\mathrm{hi}}^2 m_1$, contributing $\mathrm{dt\_hi}\cdot m_1$, $\mathrm{dt\_hi}\cdot m_0$, and $\mathrm{dt\_hi}\cdot \delta_{\mathrm{hi}}^2 m_1$ to `dd[0..2].rem`.

3. **18-Term Centroid Hermite-Genocchi Series (`P.has_cent`, when $\Delta_{\mathrm{hi}} := \max(|d_a|, |d_b|, |d_c|) \le 4.6$ and $|r_\mu| \le 1.04$)**:
   Let $w_\mu = \frac{1}{3}(0 + w_b + w_c)$, $d_a = w_\mu - 0$, $d_b = w_\mu - w_b$, $d_c = w_\mu - w_c$ (so $d_a + d_b + d_c = 0$). Writing $w_x = w_\mu - d_x$ and $r_\mu = 1 - w_\mu/k_{\mathrm{ref}}$, we expand the three divided differences $s_j(t) := (-1)^j [0, w_b, w_c; (\xi - w_\mu)^j E_t(\xi)]$ ($j \in \{0, 1, 2\}$, so $\Psi_k(z_1, z_2)/a^k = (\zeta_1 + w_\mu)(\zeta_2 + w_\mu) s_0 - (\zeta_1 + \zeta_2 + 2 w_\mu) s_1 + s_2$ and $\Phi_k(z_w)/(k a^{k-1}) = s_1 - (\zeta_w + w_\mu) s_0$) in complete homogeneous symmetric polynomials $M_m := [d_a, d_b, d_c; \zeta^m]$:
   - Since $(X - d_a)(X - d_b)(X - d_c) = X^3 + e_2 X - e_3$ ($e_1 = 0$), $M_m$ satisfies $M_0 = M_1 = 0$, $M_2 = 1$, $M_3 = 0$, and $M_m = -e_2 M_{m-2} + e_3 M_{m-3}$ for $m \ge 4$. At $t_{\mathrm{ref}} = 1/k_{\mathrm{ref}}$, $s_j(t_{\mathrm{ref}}) = \sum_{n=\max(0, 2-j)}^{k_{\mathrm{ref}}} c_{k_{\mathrm{ref}}, n} r_\mu^{k_{\mathrm{ref}}-n} M_{n+j}$.
   - *Truncation tails ($N_{\mathrm{HG}} = 18$, factoring out $r_\mu^{k_{\mathrm{ref}} - 18}$)*: By the Hermite-Genocchi 2-simplex integral on $\mathrm{conv}(d_a, d_b, d_c)$ (area $1/2$, $|\zeta| \le \Delta := \Delta_{\mathrm{hi}} \le 4.6$), $|M_m| = \bigl|\iint_{\Delta_2} m(m-1)\zeta^{m-2}\,d\sigma\bigr| \le \frac{m(m-1)}{2}\Delta^{m-2}$. With $R_\mu := \max(1, |r_\mu|_{\sup})^{k_{\mathrm{ref}} - 17}$ and $c_{k_{\mathrm{ref}}, n} \le 1/n!$:
     - For `s0` (summed through $n = 18$; tail $n \ge 19$): $\frac{|M_n|}{n!} \Delta^0 \le \frac{n(n-1)}{2\,n!}\Delta^{n-2} = \frac{\Delta^m}{2\,m!}$ ($m = n - 2 \ge 17$), so $\sum_{m \ge 17} \frac{\Delta^m}{2\,m!} \le \frac{\Delta^{17}}{2 \cdot 17!\,(1 - \Delta/18)}$.
     - For `s1` (summed through $n = 17$; tail $n \ge 18$, $m = n - 1 \ge 17$): $\frac{|M_{n+1}|}{n!} \le \frac{(n+1)n}{2\,n!}\Delta^{n-1} = \frac{m + 2}{2\,m!}\Delta^m$. At $m = 17$ the coefficient is $\frac{19}{2 \cdot 17!} = \frac{9.5}{17!}$, and the consecutive term ratio for $m \ge 17$ is $\frac{m + 3}{(m + 2)(m + 1)}\Delta \le \frac{20}{19 \cdot 18}\Delta = \frac{10}{171}\Delta < 1$, giving $\frac{9.5\,\Delta^{17}}{17!\,(1 - \frac{10}{171}\Delta)}$.
     - For `s2` (summed through $n = 16$; tail $n \ge 17$): $\frac{|M_{n+2}|}{n!} \le \frac{(n+2)(n+1)}{2\,n!}\Delta^n$. At $n = 17$ the coefficient is $\frac{19 \cdot 18}{2 \cdot 17!} = \frac{171}{17!}$, and the consecutive term ratio for $n \ge 17$ is $\frac{n + 3}{(n + 1)^2}\Delta \le \frac{20}{18^2}\Delta = \frac{5}{81}\Delta < 1$, giving $\frac{171\,\Delta^{17}}{17!\,(1 - \frac{5}{81}\Delta)}$.
   - *$k$-band perturbation*: Applying the 2-simplex Hermite-Genocchi integral (area $1/2$, $\mathrm{hdt} := \frac{1}{2}\mathrm{dt\_hi}$) and Leibniz's rule $\partial_\xi^2\bigl((\xi - w_\mu)^j \partial_{t'} E_{t'}(\xi)\bigr) = (\xi - w_\mu)^j \partial_{t'}\partial_\xi^2 E_{t'} + 2 j (\xi - w_\mu)^{j-1} \partial_{t'}\partial_\xi E_{t'} + j(j-1)(\xi - w_\mu)^{j-2} \partial_{t'} E_{t'}$ on $\mathrm{conv}(0, w_b, w_c)$ (where $|\xi - w_\mu| \le \Delta$) bounds $|s_j(1/k) - s_j(1/k_{\mathrm{ref}})|$ by $\mathrm{hdt}\cdot m_2$ ($j = 0$), $\mathrm{hdt}\cdot(\Delta m_2 + 2 m_1)$ ($j = 1$), and $\mathrm{hdt}\cdot(\Delta^2 m_2 + 4\Delta m_1 + 2 m_0)$ ($j = 2$).

- **Uniform probe-gap lower bound (`min_gap_lo`) and product cancellation (`try_compact_3pt`, `try_compact_2pt`)**:
  For any fixed rescaled probe $\zeta = x + i y$, $\frac{\partial}{\partial k}\bigl(\sqrt{(k + x)^2 + y^2} - k\bigr) = \frac{k + x}{\sqrt{(k + x)^2 + y^2}} - 1 \le 0$ for all $(x, y) \in \mathbb{R}^2$, so the infimum of $g_k(\zeta) - u$ over $k \in [k_{\mathrm{lo}}, k_{\mathrm{hi}}]$ and $u \le u_1$ is achieved at $k = k_{\mathrm{hi}}$ (with rationalized form $x - u_1 + \frac{y^2}{\sqrt{(k_{\mathrm{hi}} + x)^2 + y^2} + (k_{\mathrm{hi}} + x)}$ when $k_{\mathrm{hi}} + x \ge 0$), or $x - u_1$ as $k \to \infty$ when `k_hi <= 0`. Candidate probes are selected heuristically at the box center, then verified rigorously using `min_gap_lo > 0.02`, `dn_hypot(dn_abs_diff(...), dn_abs_diff(...)) > 1e-4`, and first-order `TM1` product cancellation (`compact_psi_zbc_hi`, `compact_phi_zbc_hi`, multiplying $\Psi_k$ or $\Phi_k$ by $(\zeta_j + w_b)(\zeta_j + w_c)$ in `TM1` arithmetic before taking `tm1_abs_hi`).

---

## 6. Verification Architecture (`verify.cpp` vs. `verify_rational.py`)

- **`verify.cpp`** is the exhaustive IEEE-754 `FE_UPWARD` interval and Taylor-model verifier covering the entire domain of `BoundedCubicResolventCoverHolds`:
  - `tier = "standard"` runs `--part exterior` (`DeepInterior`, `T3`, `T1`, `T2` across all 45 `exterior_k_bands` and 58 `u_bands`) plus negative tamper checks.
  - `tier = "heavy"` runs `--part compact-a` through `--part compact-e` (all 49 `compact_k_bands` and 58 `u_bands`, covering $0 \le d_b \le d_c \le 14$) plus negative tamper checks.
  - **Both** `standard` and `heavy` claims in `manifest.toml` are jointly required to discharge `BoundedCubicResolventCoverHolds`.
- **`verify_rational.py`** is a pure Python 3.12 standard-library exact `fractions.Fraction` + `math.isqrt` audit script (zero floating-point arithmetic, zero `assert` statements) that:
  1. Audits all `grid.json` schema and partition-exhaustiveness invariants.
  2. Independently certifies all $45 \times 58 = 2{,}610$ `DeepInterior` cells in exact rational arithmetic (matching `verify.cpp`'s `max_deep = 6.5199 <= 6.75`).
  3. Directly evaluates Lean's exact `cubicTwoPointEnvelope` and `cubicThreePointEnvelope` (`Defs.lean`) in $\mathbb{Q}(i)$ on 42 benchmark configurations and verifies $27/4 < 3e$ and $(3/2 - 1)/(3/2)^3 = 4/27$ rationally.
  - Note: `verify_rational.py` does **not** independently verify `T1`, `T2`, `T3`, or `CompactCore`; those regimes are certified exclusively by `verify.cpp`.
