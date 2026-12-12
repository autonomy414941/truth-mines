---
status: obstructed
summary: A uniform Mellin density estimate covers bounded-window localization, and the endpoint angle estimate fails for multiple finite primes.
---

# Semilocal Weil negative-tail localization

## Verified obstructions

For the localization part of [Andrews, Connes and La Gatta, §8.8, question 1](https://arxiv.org/pdf/2611.13129v1#page=52), compare [A lower bound for the Weil form on the conditioned space of Andrews, Connes and La Gatta](https://hexagonmath.org/pdf/2612.00505v1), Theorem 1.3 and Corollary 1.4. At fixed finite $S$ and $t>0$, integrating the uniform negative-tail density estimate over $[-R,R]$ gives a bound of $2R B(S,t)d(1+\log(1/d))$ with $d=\kappa_{n_0+1}(t)>0$. This covers the bounded-frequency estimate in (66). The identification of near-self-dual directions is a separate question.

The discussion after the proof of Corollary 1.4 in §4 flags a problem with the rate in Lemma 8.6 of the original paper. At scale one with $m\ge 2$ finite primes, the first $n$ squared singular values have sum of order $(\log n)^m$. A bound $\kappa_j\le C_S/\sqrt{j+1}$ would give only $O_S(\log n)$. Corollary 1.4 supplies a replacement with exponent $1/q$ for each $q>2$.

For [Suzuki, Corollary 1.6, equation (1.12)](https://arxiv.org/pdf/2606.09096v4#page=6), a pole below the real axis only prevents continuation of the target as a finite holomorphic function through that pole. Entire approximants can converge locally uniformly on the upper half-plane without converging at the pole. This leaves the proposed varying gauge untouched.
