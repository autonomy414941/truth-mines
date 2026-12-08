---
status: obstructed
---

# Marcus–de Oliveira determinantal conjecture (order $n = 5$)

Checked on 2026-12-05 (GATE HOLD after remote feasibility campaign and 10-venue prior-art check). For arbitrary complex normal matrices $A, B \in M_n(\mathbb{C})$ with eigenvalues $a_1, \ldots, a_n$ and $b_1, \ldots, b_n$ (counted with algebraic multiplicity), the Marcus–de Oliveira conjecture (M. Marcus, *Indiana Univ. Math. J.* 22, 1973, `doi:10.1512/iumj.1973.22.22094`; G. N. de Oliveira, *Linear Multilinear Algebra* 12, 1982, `doi:10.1080/03081087.1982.11882087`) asks whether
$$\det(A + B) \in \operatorname{conv}\left\{\prod_{j=1}^n (a_j + b_{\sigma(j)}) : \sigma \in S_n\right\} \subset \mathbb{C}.$$

## Current frontier

- **$n \le 3$:** proved classically (N. Bebiano, 1986; S. W. Drury, 2008; surveyed in N. Bebiano and J. P. da Providência, *Mathematics*, 2025).
- **$n = 4$:** D. Zheng (Oct 2026 preprint, `doi:10.13140/RG.2.2.36790.25923`, Theorem 1.1) reports a proof for general complex normal $4 \times 4$ matrices using $n = 4$-specific Gale duality and elliptic curves on the quadric $\operatorname{Gr}(2, 4)$.
- **Structured classes in higher dimension:** Y. Shitov (2025) proved sufficient conditions via real/non-real eigenvalue distributions (for $A$ Hermitian and $B$ normal, allowing at most 3 non-real eigenvalues of $B$); J. I. Mulero-Martínez (*Linear Algebra Appl.* 740, 2026, `doi:10.1016/j.laa.2026.03.019`) proved Hermitian and special Toeplitz cases.
- **Open frontier:** general complex normal matrices at $n = 5$ (and even $A$ Hermitian with $B$ arbitrary normal having $\ge 4$ non-real eigenvalues at $n = 5$) and all $n \ge 5$ remain open.

## Verified obstructions for first-pass approaches (GATE HOLD, 2026-12-05)

1. **Counterexample search negative across $> 6{,}000$ normalized Riemannian ascent runs.** Scale-normalized Riemannian optimization across $n \in \{4, 5, 6\}$ (generic, Hermitian+normal, unitary+normal, roots-of-unity, zero-pattern, real-normal, small-distinct, and $O(5)$ families), LP-hyperplane-guided attacks aligned with worst $O(5)$ ($B_5^{(1,2)}$ gap $0.490$) and $U(5)$ (gap $0.209$) matrices, 34 tied 5-cycle and 39 tied 4-cycle degenerate-Hessian perturbations, and 600 alternating $(a, b, \theta) \leftrightarrow U$ non-commuting push starts produced max normalized violation $\le 8.5 \times 10^{-15}$ (all initially irreducible alternating starts collapsed to block-reducible/commuting configurations).
2. **Compound-matrix Birkhoff convexity fails overwhelmingly at $n = 5$.** The inclusion $O_5^{(1,2)} \subset B_5^{(1,2)}$ (which underlies eigenvalue-independent convex-combination arguments) fails on 24/25 random $O(5)$ matrices, with gap up to $0.509$.
3. **Variational unimodality fails at $n = 5$.** Across 300 generic runs, 27 converged to non-commuting strict interior local maxima inside the polygon $P(a, b)$ (consistent with Mulero-Martínez 2026), ruling out naive global gradient-flow proofs that expect all critical points to be commuting permutations.
4. **Dimension-$4$ algebraic geometry does not transfer directly to $n = 5$.** Zheng's Oct 2026 proof at $n = 4$ relies on $\operatorname{Gr}(2, 4)$ being a single quadric (codimension 1) yielding elliptic-curve fibers; at $n = 5$, $\operatorname{Gr}(2, 5)$ has codimension 3 and the corresponding spectral curves have genus $\ge 2$.
