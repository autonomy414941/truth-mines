# Alon-Jaeger-Tarsi conjecture

Checked on 2026-12-03. For a finite prime field $\mathbb{F}_p$ ($p \ge 5$) and an
invertible $n \times n$ matrix $M \in \mathrm{GL}_n(\mathbb{F}_p)$, the
Alon-Jaeger-Tarsi conjecture asks whether there exists $x \in \mathbb{F}_p^n$
such that both $x$ and $Mx$ have no zero coordinates.

Nagy and Pach proved the conjecture for every prime $p > 61$ except $p = 79$
([JEMS / arXiv:2107.03956](https://arxiv.org/abs/2107.03956)). An earlier claim
covering $p = 79$ was withdrawn ([arXiv:2205.03389](https://arxiv.org/abs/2205.03389)).
In April 2026, Nagy and Pach formulated group-ring identities (including
Conjecture 2) whose validity would settle the 17 remaining prime fields
$p \in \{5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 79\}$
([arXiv:2604.26320](https://arxiv.org/abs/2604.26320)).

Prior-art checks on 2026-12-03 across `tools/check_prior_art.py` (all 8 venues
`ok`) and the primary preprints surfaced no subsequent proof settling $p = 79$
or the remaining prime fields.

## Verified obstructions for first-pass approaches

- **Fourier expansion at $p = 79$ requires controlling low-weight cancellation.**
  If every nonzero $z \in \mathbb{F}_{79}^n$ satisfies
  $\mathrm{wt}(z) + \mathrm{wt}(M^{\mathsf{T}} z) \ge n / 14$, the standard
  Fourier expansion over $\mathbb{F}_{79}^n$ already guarantees a nowhere-zero
  pair $(x, Mx)$. Without a lower bound on low-weight pairs, however, a triangle
  inequality against the constant term $1$ fails: even for an invertible matrix
  admitting the all-ones solution (an arrowhead matrix), the negative terms of
  weight $3$ alone already have absolute sum $79/78 > 1$.
- **Uniform independent scalar averaging vanishes on Conjecture 2.**
  Averaging the group-ring product in Nagy and Pach's Conjecture 2 uniformly
  over independent nonzero scalar rescalings of each factor vanishes identically
  modulo $p$ for every matrix, including the identity matrix, so naive scalar
  averaging cannot extract a nonzero coefficient.
