# Survival for two-dimensional oriented site percolation

At site probability $p = 577 / 800 = 0.72125$, conditional on an open origin,
the survival probability on the oriented square lattice is at least $1 / 2$,
yielding $p_c \le 577 / 800$.

The formalization separates the specification in [Statement.lean](Statement.lean)
from the reduction proof in [Solution.lean](Solution.lean):

- `Claim.oriented_site_survival` / `oriented_site_survival`: given any table `d`
  satisfying the finite boundary, cone, and local-window drift conditions
  `d.Tests (577 / 800)`, `1 / 2 ≤ survival (577 / 800) ∧ critical ≤ 577 / 800`.

The finite hypotheses `d.Tests (577 / 800)` are discharged independently by the
integer replay certificate in
[`certificates/oriented-site-survival/`](../../../certificates/oriented-site-survival/README.md).
