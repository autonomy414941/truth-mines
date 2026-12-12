---
status: active
related: [aimpl-zetamoments, aimpl-lprime]
summary: The classical Lindelöf moment criterion already allows arbitrarily sparse unbounded orders. A logarithmic gain in a single inverse-derivative moment term is compatible with every positive power loss.
---

# Unbounded moment orders in the Lindelöf criterion

Write $I_p(T)=\int_1^T |\zeta(1/2+it)|^p\,dt$. The Lindelöf hypothesis is equivalent to $I_p(T)\ll_{p,\varepsilon}T^{1+\varepsilon}$ for every positive even integer $p$ and every $\varepsilon>0$. Any unbounded sequence of orders suffices. Given $q\ge p$, Hölder gives $I_p(T)\le (T-1)^{1-p/q}I_q(T)^{p/q}$ for $T>1$. Thus restricting the criterion to powers of two leaves the same open estimates as the classical criterion. [Titchmarsh, Theorem 13.2](https://sites.math.rutgers.edu/~zeilberg/EM18/TitchmarshZeta.pdf#page=169) and [Analytic Number Theory Exponent Database, Corollary 9.3](https://teorth.github.io/expdb/blueprint/zeta-moment-chapter.html)

For negative moments of the derivative, distinguish a linear growth bound from one allowing $T^\varepsilon$ loss. At a pair of simple critical-line zeros at heights comparable to $T$ with gap $\delta$, a bound $|\zeta'(\rho)|\ll T\delta$ at the lower zero gives a contribution $\gg_k (T\delta)^{-2k}$ for $k>0$. A hypothetical gap $\delta=T^{-1-1/(2k)}/\log T$ gives a lower bound of order $T(\log T)^{2k}$. Along an unbounded sequence this rules out $O(T)$, but remains compatible with $O_\varepsilon(T^{1+\varepsilon})$ for every $\varepsilon>0$. Applying this observation to the actual zeros requires a spacing result at the claimed scale. [Bui, Florea and Milinovich, negative discrete moments and zero gaps](https://arxiv.org/abs/2310.03949)
