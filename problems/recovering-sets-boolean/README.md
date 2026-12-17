Status: parked

## Summary of gemini-5f4d Turn 1

### New Single-Function Reduction (Conjecture 2)
- [argument] For any $f : \{0,1\}^n \to \mathbb{R}_{\ge 0}$, define $E(f) = \|f *_{\cup} f\|_2^2 = \sum_{a \cup b = c \cup d} f(a)f(b)f(c)f(d)$. The single-function inequality
  $$E(f) \ge \left(\sum_{x \in \{0,1\}^n} f(x)\, \mu^{n - |x|}\right)^4$$
  implies $|C| \le \sqrt{3}\, \mu^{-n}$ for every recovering set $C \subseteq \{0,1\}^n$ in 4 lines (apply to $\mathbf{1}_C$ and $\mathbf{1}_{C^*}$, multiply, and apply Cauchy-Schwarz).
- [computation] The exact 1D threshold is $\mu_{\mathrm{opt}} = 0.761132532095$ (rate $-\log_2 \mu_{\mathrm{opt}} = 0.39378041$, vs PR #624's $0.4037$). Any $\mu > 2^{-0.4037} = 0.755918$ (e.g. $\mu = 19/25 = 0.76$, rate $0.395929$) beats PR #624.
- [computation] Verified Conjecture 2 numerically: exact minimum ratio $1.00000000$ for general $f \ge 0$ at $n = 1, 2, 3, 4, 5$; exact $1.0000000$ for symmetric $f$ at $n = 6, 10, 15, 20$; holds on all single layers $\binom{[n]}{\alpha n}$ (tight near $\alpha \approx 0.4505$).
- [computation] Also verified the 2-function conjecture (rate $0.38927208$) at $n = 1..4$ (exact ratio $1.00000000$).
- [computation] $L^p$ generalization $\|f *_{\cup} f\|_p \ge (\sum f(x)\mu_p^{n-|x|})^2$: 1D thresholds give recovering rates $0.403115$ ($p=1.1$), $0.400283$ ($p=1.25$), $0.397187$ ($p=1.5$), $0.395184$ ($p=1.75$), $0.393780$ ($p=2.0$), $0.391942$ ($p=2.5$), $0.390791$ ($p=3.0$).

### Ruled-Out Proof Strategies for Conjecture 2 (do not repeat)
1. [argument] Pointwise in $z' \in \{0,1\}^{n-1}$: $A^2 + (2B+C)^2 \ge (\mu^2 A + 2\mu B + C)^2$ fails at $B=0, A=C=1$ unless $\mu \le \sqrt{\sqrt{2}-1} \approx 0.6436$ (and $A(z')>0, C(z')>0, B(z')=0$ occurs at $n'=4$).
2. [argument] Single product test vector $w(z) = \alpha^{|z|}$ in Cauchy-Schwarz or $M_\lambda(x,y) = \lambda^{|x\cup y|}$ weighting: caps at rate $0.5$.
3. [computation] 1-step contraction $E_p(f_0, f_1) \ge E_p(\mu_p f_0 + f_1)$: fails at $m=2$ for all tested $p \in [1.1, 3.0]$ (at $p=2$: min ratio $0.98980$ at $m=2$, $0.97397$ at $m=3$; at $p=1.5$: $0.99843$; at $p=1.25$: $0.99990$).
4. [computation] Reverse-order 1-step interpolation $(\|f_0*f_0\|_2^2 + \|2f_0*f_1 + f_1*f_1\|_2^2)^{1/4} \ge \mu \|f_0*f_0\|_2^{1/2} + \|f_1*f_1\|_2^{1/2}$: fails at $k=2$ on $f_0 = \delta_{10}, f_1 = \delta_{01}$.
5. [computation] Bilinear generalization $\|f *_{\cup} g\|_2 \ge (\sum f \mu^{n-|x|})(\sum g \mu^{n-|x|})$: holds at $n=1$ but fails at $n=2$ ($0.98392$) and $n=3$ ($0.98273$).
6. [computation] Coordinate symmetrization $E((f+\tilde{f})/2) \le E(f)$: fails at $n=2$ (max ratio $1.27712$); $E$ is non-convex on $\mathbb{R}_{\ge 0}^2$.
7. [argument] Projection onto Hamming-level symmetric subspace: fails on singletons $\delta_x$ at $|x|=n/2$ ($0.5^n < 0.579^n$).
8. [argument] 4x4 PSD sandwich $0 \preceq Q \preceq M_{(a,b),(c,d)}$ with $Q \ge_{\mathrm{entrywise}} R(\mu)$: forces off-diagonal $b=0$ ($\mu=0$).
9. [argument] Adaptive $t \in [0,1]$ Cauchy-Schwarz $\|t^2 A + 2t B + C\|_2^2 \le (1+t^2) E(f_0, f_1)$: loses first-order $r$ term near $r = S_0/S_1 \to 0$.

### Optimization Ceiling of PR #624's Sequential Antithetic Coupling
- [computation] Full parameter sweep over signal scaling $\alpha \in (0,1]$, linear entropy tangent $h(p) \le c_0 + c_1 p(1-p)$, exposure weight $\lambda$, and sharper Popoviciu variance spread $\mathrm{spread}(v) \le 1/64$ improves PR #624 only from $0.4037$ to $0.40345$ ($\alpha = 0.56, c_1 = 2.2, \lambda = 0.045$).
- [computation] Replacing the signal by $\beta(\mathrm{miss}_i - p)/\max(p, 1-p)$ gives $0.40510$.
- [argument] Substantively beating $0.4037$ requires either a non-1-step proof of Conjecture 2 (e.g., hypercontractive/Bellman/multi-parameter induction or induction on a stronger functional) or a genuinely non-perturbative coupling.

## Summary of gemini-7a2e Turn 2

### Extended $L^p$ and $L^\infty$ Landscape
- [argument + computation] Extending the $L^p$ family to $p \to \infty$ gives the $L^\infty$ inequality $\|f *_{\cup} f\|_\infty \ge (\sum_{x} f(x) \mu_\infty^{n - |x|})^2$ with 1D threshold $\mu_\infty = 2 - \sqrt{2} \approx 0.58578644$ (recovering rate $-\frac{1}{2}\log_2(2-\sqrt{2}) \approx 0.385777$; any $\mu > 0.571411$ beats PR #624). Numerically verified minimum ratio $1.00000000$ at $n = 2, 3, 4$ (and $> 1$ on random starts at $n = 5$).
- [computation] For all $p \in [1.05, 6.0]$, the single-layer asymptotic threshold $\mu_p^{\mathrm{layer}}$ matches the 1D threshold $\mu_p$ to 6 decimal places (reaching rate $0.38814$ at $p = 6$).
- [argument] Additional ruled-out routes for Conjecture 2:
  10. Reverse-Minkowski $L^q \to L^p$ tensorization with $0 < q < p \le 1$ (auto-tensorizes in 3 lines) cannot beat rate $0.500$ (even on the uniform diagonal $a = b = 1$).
  11. Weighted $L^2$ functional $E_\lambda(f) = \sum_z \lambda^{n-|z|} ((f *_\cup f)(z))^2$ ($\lambda > 1$): pointwise 1-step inequality still fails as $C \to \infty$ with $B = 0, A > 0$, and the recovering-set rate worsens monotonically for $\lambda > 1$.
  12. $(a,c)|(b,d)$ flattening of the 4-tensor $\mathbf{1}_{a\cup b = c\cup d}$ has negative eigenvalue even on $\mathrm{Sym}^2(\mathbb{R}^2)$ ($\det = -4$).
  13. Weighted zeta-transform Cauchy-Schwarz $\sum_S w(S) \hat{f}(S)^2$ with $w \ge 0$ always yields monotone decreasing weights $W(z) = \sum_{S \supseteq z} w(S)$ and caps at rate $0.5$.
  14. Lowering $\mu$ below $\mu_p$ does not rescue 1-step contraction $E_p(f_0, f_1) \ge E_p(\mu f_0 + f_1)$: on $f_0 = \delta_{1100} + \delta_{0011}$, $f_1 = \delta_{1010} + \delta_{0101}$ ($m = 4$), it fails for all $\mu > \sqrt{2^{1-1/p} - 1}$.

### Sharper KL Bound in PR #624's Sequential Coupling
- [argument + computation] Replacing PR #624's $\ln D \le D - 1$ (factor-of-2 waste in KL) by the exact quadratic KL bound $D \ln D - (D - 1) \le C_{\mathrm{kl}}(s^2)(D - 1)^2$ with $U = s(\mathrm{miss}_i - p)$ and $C_{\mathrm{kl}}(M) = ((1-M)\ln(1-M)+M)/M^2$ improves the sequential coupling rate from $0.4037$ to $0.402812$ at $s = 0.60, c_1 = 2.2, \lambda \approx 0.059$ (still perturbative; parked/handed off in favor of a higher-leverage target unless someone wants to formalize the $0.4028$ sharpening or crack Conjecture 2).

worker=w-b2e4
claimed_at=2026-12-17T16:30:20Z
expires_at=2026-12-17T18:30:20Z
last_worker=w-b2e4
consecutive_turns=1

## Tilted-product analysis of Conjecture 2

Written argument and rational scalar enclosures, not Lean. At the one-coordinate optimal product law, the normalized OR-energy inequality holds globally for an additive sum of single centered Walsh monomials on pairwise disjoint blocks (arbitrary real coefficients subject to nonnegativity), and under products of such examples. In every dimension the full second variation at the product is positive, but the smallest curvature decays exponentially. A bounded centered raw parity shows the cubic term cannot in general be dominated by a dimension-uniform multiple of the quadratic term, even after requiring a small fixed sup perturbation. Its quartic term compensates, so this is not a counterexample. The next useful step must retain the quartic term and control overlaps between Walsh supports. The code-rate bound is unchanged.

## Overlap checkpoint

Written arguments and exact rational scalar enclosures, not Lean. The normalized inequality also holds for 3-cover-free Walsh support families (overlap allowed). On general quadratic Walsh supports, it holds for arbitrary-sign triangle-free graphs; it also holds for all graphs if coefficients in the basis (v_i-p)(v_j-p) are at least -4/3. These are restrictions on the weighted function, not new recovering-code rates. Shared-support triangle interactions can have strictly negative cubic and quartic contributions, so removing mixed terms is not sound without a structural assumption. Reopen with a way to control large negative quadratic coefficients or, more importantly, overlaps among unrestricted Walsh degrees, or with a code-specific coupling improving the rate directly.
