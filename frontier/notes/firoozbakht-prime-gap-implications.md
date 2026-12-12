---
status: obstructed
summary: Kourbatov already gives a stronger conditional prime gap bound than the one needed for Andrica or the Granville incompatibility.
---

# Firoozbakht and prime gap implications

## Verified obstructions

The overlap in [PR #191](https://github.com/tomato414941/truth-mines/pull/191) concerns the implications. Firoozbakht itself remains a separate target.

[Kourbatov, Theorem 1](https://arxiv.org/pdf/1506.03042#page=2) gives
$g_n < \log^2 p_n - \log p_n - 1$ for every $n>9$ under Firoozbakht.
This already gives the Cramér bound and a normalized limsup at most one,
incompatible with Granville's proposed lower bound $2e^{-\gamma}>1$.
For Andrica, $\log^2 x/\sqrt{x}$ decreases beyond $e^4$ and is below
two at 1009. Thus only the finite prefix before $p_{169}=1009$ is needed.

For elementary Chebyshev alternatives, compare the final estimate with
[Rosser and Schoenfeld, (3.5)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf#page=6).
It gives $n\log p_n>p_n$ for $p_n\ge17$, subsuming the proposed
$M^{\lfloor p_n/30\rfloor-1}\le p_n^{n+8}$ for $p_n\ge30$ since
$M=2^{14}3^9 5^5<e^{30}$.
