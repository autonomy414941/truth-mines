# Universal Positive Frequency Bounds and Block Constructions for Approximate (`k`-)Union-Closed Set Systems

## Mathematical Background and Prior Frontier

Frankl's Union-Closed Sets Conjecture (1979) asserts that every finite union-closed family $\mathcal{F}$ of at least two sets contains an element belonging to at least $\frac{1}{2}|\mathcal{F}|$ sets. Following Gilmer's entropy breakthrough (`arXiv:2211.09055`) and Boppana's inequality $h(x^2) \ge \varphi x h(x)$ yielding $\frac{3 - \sqrt{5}}{2} \approx 0.381966$ (Alweiss–Huang–Sellke, Sawin, Pebody), Zachary Chase and Shachar Lovett (*Approximate union closed conjecture*, `arXiv:2211.11689`, 2022) introduced $c$-approximate union-closed set systems—finite families $\mathcal{F}$ for which at least $c|\mathcal{F}|^2$ ordered pairs $(A, B) \in \mathcal{F}^2$ satisfy $A \cup B \in \mathcal{F}$—and proved (Theorem 1.3):

1. At $c = 1 - o(1)$, the universal frequency threshold approaches $\psi_{\mathrm{opt}}(1 - o(1)) = \frac{3 - \sqrt{5}}{2}$ (with matching upper-bound constructions showing $\frac{1}{2}$ fails once $c < 1$).
2. For $c = 1 - \varepsilon$, every $c$-approximate union-closed family contains an element of frequency at least
   $$\frac{3 - \sqrt{5}}{2} - 2\varepsilon\left(1 + \frac{\log_2(1/\varepsilon)}{\log_2 |\mathcal{F}|}\right).$$

Raphael Yuster (*Almost $k$-union-closed set systems*, `arXiv:2302.12276`, 2023) and Boon Suan Ho (`arXiv:2601.19327`, 2026) extended the $c = 1 - \varepsilon$ regime to $k$-tuples ($A_1 \cup \cdots \cup A_k \in \mathcal{F}$ for at least $(1 - \varepsilon)|\mathcal{F}|^k$ tuples) via the unconstrained inequality $\alpha_k h(x^k) \ge x^{k-1} h(x)$ where $\alpha_k(1 + \alpha_k)^{k-1} = 1$.

However, across all prior literature:
- **Collapse below $c \approx 0.809$**: Chase–Lovett's bound becomes $\le 0$ (trivial) for all $c \le 1 - \frac{3 - \sqrt{5}}{4} \approx 0.80902$, and any argument based on Boppana's or Ho's *unconstrained* pointwise ratio collapses completely once $k - (k - 1)c > 1$ is paired with unconstrained linear bounds at small $c$ (e.g., failing throughout $c \le \frac{3 - \sqrt{5}}{2} \approx 0.38197$ even after sharpening the entropy upper bound).
- **Singular $\varepsilon \log(1/\varepsilon)$ finite-size penalty**: Bounding the exterior image cardinality by $|\mathcal{F}|^k$ left a singular $(1 - c)\log_2(1/(1 - c))$ term in the entropy upper bound.
- **No explicit small-$c$ upper-bound scaling**: Prior extremal constructions only targeted $c = 1 - o(1)$.

## Main Contributions

This package resolves the positive-frequency problem across **all** $c \in (0, 1]$ and **all** $k \ge 2$, removes the singular $(1 - c)\ln(1/(1 - c))$ finite-size penalty, and establishes $O(c)$ disjoint-block upper bounds:

1. **Sharp Mean-Constrained Multivariate Entropy Theorem (`MeanConstrainedEntropy.lean`)**:
   For natural-logarithm binary entropy $h(x) = -x\ln x - (1 - x)\ln(1 - x)$, every integer $k \ge 2$, every supercritical threshold $x_0 \in (0, 1)$ satisfying $1 \le x_0^k + x_0$, and any $k$ independent finitely supported random variables $X_1, \dots, X_k \in [0, 1]$ with $\mathbb{E}[X_i] \ge x_0$,
   $$\mathbb{E}\bigl[h(X_1 \cdots X_k)\bigr] \ge \frac{h(x_0^k)}{k \, h(x_0)} \sum_{i=1}^k \mathbb{E}[h(X_i)].$$
   The proof introduces the adaptive power exponent $p = \frac{W_k(x_0)}{k - 1} \ge 1$ where $W_k(x) = (k - 1) + V(x) - k V(x^k)$ and $V(z) = -\ln(1 - z)/h(z)$, proves global diagonal minimality and $q_{k,p}(x_0) < 1$ via strict log-concavity of the symmetric reciprocal $r(e^{-u}) = f(e^{-u}) + f(1 - e^{-u})$, establishes the single-inflection S-shape of $\psi_p(u) = e^{p u} h(e^{-u})$ via $x(1 - x)^3 M_p''(x) = -(p x - (p - 1))^2 - x < 0$, and closes the $k$-variable inequality by coordinatewise truncation at $u_{\mathrm{inf}}$ combined with Jensen's inequality on $t \mapsto t^p$.

2. **Collision-Aware Finite Entropy Bounds (`FiniteEntropy.lean`)**:
   Bounding the exterior union image size by $(1 - q)|\mathcal{F}|^k$ (and by $\frac{1}{2}(1 - q)|\mathcal{F}|^2$ for $k = 2$ via pair-swap collisions $A \cup B = B \cup A$ whenever $A \cup B \notin \mathcal{F}$) cancels $-(1 - q)\ln(1 - q)$ identically:
   $$H(A_1 \cup \cdots \cup A_k) \le \bigl(k - (k - 1)c\bigr)\ln|\mathcal{F}| + e^{-1}, \qquad H(A_1 \cup A_2) \le (2 - c)\ln|\mathcal{F}| + (2e^{-1} - \ln 2).$$

3. **Universal Positive Frequency Bounds Across All $c \in (0, 1]$ and $k \ge 2$ (`FrequencyBounds.lean`)**:
   - Unique root of the entropy equation $\mu_k^*(c) \in (0, 1/2)$ (`approxKUnionClosedConst k c`) solving $\frac{h((1 - \mu)^k)}{h(1 - \mu)} = k - (k - 1)c$, strictly increasing in $c \in (0, 1]$, recovering $\mu_2^*(1) = \frac{3 - \sqrt{5}}{2}$ (`approxUnionClosedConst_one`) and exact finite-family bounds for all $|\mathcal{F}| \ge 2$ at $c = 1$.
   - Explicit closed-form universal lower bound $\mu_k^*(c) > \exp\!\left(-\frac{k(k + \ln k + 1)}{(k - 1)c}\right) > 0$ (`approxKUnionClosed_closed_form_bound`).
   - Certified rational benchmarks for $k = 2$:
     - $\mu_2^*(9/10) > \frac{8}{25} = 0.32$ (vs. Chase–Lovett $\approx 0.18197$),
     - $\mu_2^*(4/5) > \frac{13}{50} = 0.26$ (vs. Chase–Lovett $< 0$),
     - $\mu_2^*(1/2) > \frac{97}{1000} = 0.097$ (vs. Chase–Lovett $< 0$),
     - $\mu_2^*(1/4) > \frac{11}{1250} = 0.0088$ (vs. Chase–Lovett $< 0$).

4. **Disjoint-Block Extremal Constructions (`BlockConstructions.lean`)**:
   Amplifying any empty-set-free template family across $m$ disjoint ground blocks divides element frequencies by $m$ while preserving $(c_0 / m^{k - 1})$-approximate $k$-union-closedness. Instantiating with nonempty Boolean subsets proves $\mu_k^*(1 / m^{k - 1}) \le \frac{1}{2m}$ for all $m \ge 1$ and sandwiches $\mu_2^*(1/2) \in (\frac{97}{1000}, \frac{1}{4}]$.

The root gives an asymptotic lower bound on the largest element frequency. Whether set systems
attain that lower bound for each fixed success fraction is a separate extremal question.

## Module Structure

- `MeanConstrainedEntropy.lean`: Analytic entropy core and sharp mean-constrained $k$-variable expectation theorem.
- `FiniteEntropy.lean`: Set-system predicates, uniform-sample Shannon entropy, collision-aware upper bounds, and one-element reveal induction.
- `FrequencyBounds.lean`: Exact root $\mu_k^*(c)$, finite and asymptotic frequency bounds, closed-form positive bound, and dyadic-Artanh rational benchmarks.
- `BlockConstructions.lean`: Disjoint $m$-block constructions and $\frac{1}{2m}$ upper bounds.
- `Statement.lean`: Core definitions (`binEntropy`, `elemFreq`, `IsUnionClosed`, `IsApproxUnionClosed`, `IsApproxKUnionClosed`, `approxKUnionClosedConst`) and the three headline `Claim.*` propositions (`Claim.approxKUnionClosedAllRegimesPositiveFrequency`, `Claim.approxUnionClosedHalfSandwichAndBenchmarks`, `Claim.meanConstrainedMultivariateEntropySharpInequality`).
- `Solution.lean`: Proves all three public headline theorems matching `Claim.*`.
