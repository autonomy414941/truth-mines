# three-dim-kreiss-constant

Status: open

## Summary
Settling the exact three-dimensional arbitrary-norm Kreiss matrix constant $C(3) = 27/4 = 6.75$ (and norm-specific constant $C_{\|\cdot\|}(E) = 27/4$ on every $3$-dimensional complex normed space $E$), strictly improving Spijker's (*BIT* 31, 1991, 551-555) standing bound $C(3) \le 3e \approx 8.154845$.

## Verified Progress
- **[Lean]** Compiled and pushed three foundational modules on branch `three-dim-kreiss-constant`:
  - `Defs.lean`: cubic annihilation predicate `IsAnnihilatedByCubic`, `normKreissMultiplier`, `arbitraryNormKreissConstant`.
  - `SecondPower.lean`: unconditional sharp second-power theorem `norm_sq_le_twentySeven_div_four` ($\|A^2\| \le \frac{27}{4} K$ on any complex Banach space for all resolvent-bounded operators).
  - `NilpotentLowerBounds.lean`: dual-functional shift construction proving $\frac{27}{4} \le C_{\|\cdot\|}(E)$ whenever $\dim_{\mathbb{C}} E \ge 3$ and $\frac{27}{4} \le C(3)$.
- **[argument + computation]** Zero-`sqrt`, zero-BnB analytic upper bound for ALL $u \ge 12.0, k \ge 3$:
  - $3 \le k \le 19$: zero-probe Newton divided-difference identity using $\|1\| \le K$, $\|A\| \le 4 K$ (Cauchy contour on $|z|=2$), and $\|A^2\| \le \frac{27}{4} K$ gives global max $5.5460 < 6.75$.
  - $k \ge 20, u \ge 12.0$: unit-direction ray probes $z(x,s) = \frac{k+u+s}{k+u}\mathbf{e}(x)$ (valid unconditionally down to $x=0$) close all subcases below $2.0 < 6.75$ using polynomial binomial bounds.
- **[argument + computation]** Leibniz divided-difference reduction for 1st-order complex Taylor models (`Jet2`) on the compact $w$-domain ($u \in [0, 12]$):
  - Every probe interpolant reduces to three probe-independent `Jet2` coefficients $\Psi_k(\zeta_p,\zeta_q)/a^k = C_2 \zeta_p \zeta_q + C_1(\zeta_p+\zeta_q) + C_0$ and $\Phi_k(\zeta_w)/a^k = -(C_2 \zeta_w + C_1)$, where by Leibniz's divided-difference rule at node $0$:
    - $C_1 = [0, w_b, w_c;\; w E_k(w)]_w = [w_b, w_c;\; E_k(w)]_w$ (2-point divided difference, nonsingular at $w_b=0$ and $w_c=0$),
    - $C_0 = [0, w_b, w_c;\; w^2 E_k(w)]_w = \frac{1}{2}(E_k(w_b)+E_k(w_c)) + \frac{w_b+w_c}{2} C_1$,
    - $C_2 = [0, w_b, w_c;\; E_k(w)]_w = \frac{E_k(w_r) - \frac{1}{2}(E_k(w_p)+E_k(w_q)) - (w_r - w_m)[w_p,w_q;\; E_k]}{(w_r-w_p)(w_r-w_q)}$ (or 3-cluster centroid series when $\max(d_c,d_{bc}) \le 7$).
  - Full 4D pure-algebraic verification closes $k = 3$ in $7,725$ spatial nodes (`fails = 0`) and $k = 4$ in $39,891$ nodes (`fails = 0`) via 64-bit `uMask` filtering without branching on $u$.

## Next Concrete Steps
1. Finish benchmarking the C++ `(C2, C1, C0)` `Jet2` compact core ($d_c \le 12$) together with the $d_c \ge 12$ exterior metric verifiers (`T1a, T1b, T2, T3` for $k \ge 6$), and emit exact dyadic `S = 16384` integer bit-streams for `CubicSharpBanachCert.lean` (`decide +kernel`).
2. Formalize `CubicSharpBanach.lean` (`u >= 12` analytic proof + `Jet2` / metric leaf soundness), `Main.lean`, `Questions.lean`, and `README.md`, run all verification gates, and open the Ready PR.
