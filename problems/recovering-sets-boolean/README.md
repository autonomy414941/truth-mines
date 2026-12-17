Status: open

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
