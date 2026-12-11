---
status: active
related: [wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x]
summary: Lindelöf gives the half-exponent criterion for the Piltz error. The conjectured pointwise exponent is smaller for every fixed order.
---

# Piltz error exponents and the Lindelöf criterion

Write $\Delta_k(x)=\sum_{n\le x}d_k(n)-\operatorname{Res}_{s=1}(\zeta(s)^k x^s/s)$ and let $\alpha_k$ be the infimum of admissible pointwise exponents. [Titchmarsh, Theorem 13.4](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf#page=170) gives Lindelöf if and only if $\alpha_k\le 1/2$ for every $k\ge2$. The sharp pointwise conjecture $\alpha_k=(k-1)/(2k)$ therefore implies Lindelöf. A converse yielding $O_{k,\varepsilon}(x^{1/2+\varepsilon})$ still leaves a gap of $1/(2k)$ at each fixed order. [Baluyot and Castillo, §1](https://arxiv.org/pdf/2302.08003#page=2) distinguish these statements.

## Verified obstructions

- The coefficient moment $\sum_{n\le x}d_k(n)^2$ already has order $x(\log x)^{k^2-1}$ for fixed $k\ge2$. Apply [Rodgers and Soundararajan, Proposition 5](https://arxiv.org/pdf/1610.06900#page=11) with $q=1$ and a smooth weight supported inside $(1/2,1)$ for the lower bound. A weight positive throughout $[1/2,1]$ and dyadic summation give the upper bound. The mean square of $\Delta_k$ involves the error after subtracting the residue term and requires a separate argument.
- Minimizing $\frac12\sum_i\prod_{j\ne i}A_j$ under $\prod_i A_i\ge x$ by AM–GM only constrains this particular estimate. A method obstruction needs a link from the permitted decompositions to a necessary cost. For example, [Titchmarsh, §12.1, equation (12.1.4)](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf#page=161) derives the classical exponent $1-1/k$ using recursive lower-order errors and weighted floor sums. A lower bound for a chosen upper estimate alone does not constrain every such decomposition.
