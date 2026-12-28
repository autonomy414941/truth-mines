# Certificate: Planar Payne–Pólya–Weinberger Eigenvalue Sum Conjecture (`ppw-eigenvalue-sum-conjecture`)

This certificate family discharges `PlanarPPWBartaCoverHolds` in
[`TruthMines/Results/PPWEigenvalueSumConjecture/CertificateData.lean`](../../TruthMines/Results/PPWEigenvalueSumConjecture/CertificateData.lean),
completing the proof in [`TruthMines/Results/PPWEigenvalueSumConjecture/Main.lean`](../../TruthMines/Results/PPWEigenvalueSumConjecture/Main.lean)
that every bounded open planar set $\Omega \subset \mathbb{R}^2$ equipped with a weak Dirichlet
spectrum `S : DirichletFirst3Spectrum Ω` satisfies

$$\frac{\lambda_2(\Omega) + \lambda_3(\Omega)}{\lambda_1(\Omega)} \le 2 K_2 = 2\,\frac{j_{1,1}^2}{j_{0,1}^2} \approx 5.077467934178.$$

## Contents

- `certificate_data.json` — Exact dyadic rational coefficients (`denom = 2^30`, `h_den = 200`) for
  9 contiguous anisotropy slabs partitioning $h \in [0, 1]$:
  - **Slab 0 (`regime1_oh2_disk`, $h \in [0, 36/200]$)**: exact $O(h^2)$-divided concave lower bound
    on the unit disk $\{|y| \le 1\}$, resolving the $h \to 0^+$ isotropic degeneracy where the
    $O(h^0)$ Song–Zhang Barta deficit and $O(h^1)$ first variation vanish identically.
  - **Slabs 1–5 (`regime2_disk`, $h \in [36/200, 170/200]$)**: piecewise-$C^2$ disk-supported
    weights and endpoint vector fields with perspective concavity across each $h$-slab.
  - **Slabs 6–8 (`regime2_ellipse`, $h \in [170/200, 200/200]$)**: piecewise-$C^2$ weights and
    vector fields supported on elongated ellipses $\{(y_1 / R_1)^2 + (y_2 / R_2)^2 \le 1\}$
    ($R_2 = 28/25$, $R_1 \in \{11/4, 149/50, 159/50\}$), resolving the $h \to 1^-$ strip degeneration.
- `verify.cpp` — Standalone C++20 verifier using IEEE-754 hardware `FE_UPWARD` directed-rounding
  interval arithmetic (`__float128` 113-bit startup Bessel-quotient enclosures projected outward to
  `binary64` intervals with 2nd-order Taylor `Jet2` adaptive 2D branch-and-bound). Zero external
  dependencies and zero `assert()` calls.
- `verify_arb.py` — Independent Python verifier using 128-bit `python-flint` Arb ball arithmetic and
  2nd-order Taylor `Jet2` adaptive 2D branch-and-bound, runnable under `python3 -E -B -O` with zero
  `assert` statements.
- `manifest.toml` — `tier = "standard"` manifest executing both independent full-cover verifiers over
  all 9 slabs ($h \in [0, 1]$) together with 9 tampered negative checks (overclaimed $\Delta$,
  dropped $h$-slab, zeroed Slab-0 vector field, zeroed disk Slab-4 vector field, and zeroed
  elongated-ellipse Slab-8 vector field across both verifiers).

## Self-Verifying Power-Series & Quotient Truncation Remainders

Neither verifier uses hardcoded truncation pads. Both `verify.cpp` (`TruncSeries128` / `EvalSeries64`)
and `verify_arb.py` (`TruncSeriesArb` / `EvalSeriesArb`) enclose every entire Bessel series and
$(1 - t)$-divided quotient in an $R$-weighted $\ell^1$ Banach algebra ($R \ge 2$):

$$f(t) = \sum_{k=0}^{N-1} p_k t^k + \sum_{k=N}^\infty e_k t^k, \qquad p_k \in P_k, \quad \sum_{k=N}^\infty |e_k| R^k \le \tau,$$

with all hypotheses verified in interval/ball arithmetic at runtime:

1. **Alternating Bessel zeros & base series ($N_0 = 44, R_0 = 8$):** `verify.cpp` certifies
   termwise Leibniz monotonicity for $J_0, J_1$ when bracketing $j_{0,1}, j_{1,1}$, and both
   verifiers check $\frac{(j_{0,1}/2)^2 R_0}{(N_0+1)^2} \le \frac{1}{2}$ and
   $\frac{(j_{1,1}/2)^2 R_0}{(N_0+1)(N_0+2)} \le \frac{1}{2}$, deriving $\tau \le 2 |c_{N_0}| R_0^{N_0}$.
2. **Exact $(1 - t)$-division ($f(1) = 0$):** Checks $0 \in \sum_{k<N} P_k + [-R^{-N}\tau, R^{-N}\tau]$,
   sets $G_j = -\sum_{k=j+1}^{N-1} P_k + [-R^{-N}\tau, R^{-N}\tau]$ ($0 \le j < N$), and propagates
   $\sum_{j \ge N} |g_j| R^j \le \sum_{k \ge N+1} |e_k| \frac{R^k - R^N}{R - 1} \le \frac{\tau}{R - 1}$.
   Applied once for $q_{\mathrm{den}}, q_{\mathrm{num}}$, twice sequentially for $r_w = N_w / (1 - t)^2$,
   and once at $(N_{\mathrm{NB}}, R_{\mathrm{NB}}) = (41, 2)$ for Slab 0's numerator quotient $q_{\mathrm{nb}} = N_B / (1 - t)$.
3. **Banach-algebra products, radius projections, and differentiation:** Degree-$< N$ convolutions
   fold degree $[N, 2N-2]$ terms plus $\|P_1\|_{1,R}\tau_2 + \tau_1\|P_2\|_{1,R} + \tau_1\tau_2$ into
   $\tau$; differentiation $R \to R'$ ($2 \le R' < R$, checking $N(R - R') \ge R'$) propagates
   $\tau' = \frac{N(R')^{N-1}}{R^N}\tau$ along $8 \to 6 \to 4 \to 2$ when forming $N_B$.
4. **Uniform $m$-th derivative remainders:** For $0 \le m \le m_{\max}$ ($m_{\max} = 5$ for
   $q_{\mathrm{den}}, q_{\mathrm{num}}$, $4$ for $r_w$, and $2$ for $q_{\mathrm{nb}}$), verifies
   $(R - \rho)(N + 1) \ge R m$ ($\rho = 1$ on $t \in [0, 1]$ in `verify.cpp`; $\rho = 9/8$ on
   $|t| \le 9/8$ in `verify_arb.py` to cover 30-bit `mag` ball outward rounding past $\{0, 1\}$) and
   adds $\pm \frac{N!}{(N - m)!} \frac{\rho^{N - m}}{R^N} \tau$ ($\le 6 \times 10^{-95}$ for
   $q_{\mathrm{den}}, q_{\mathrm{num}}$, $\le 9 \times 10^{-59}$ for $r_w$, and $\le 10^{-35}$ for $q_{\mathrm{nb}}$).
