# Exact bounds for square-lattice site percolation

For independent site percolation with nearest-neighbour adjacency on the
infinite square lattice, the certificates give

$$
0.558551 \le p_c^{\mathrm{site}}(\mathbb Z^2) \le 0.63330001.
$$

Both are parameter improvements in the constructions of
[Su Xu, *Two-sided bounds for site percolation on the square lattice*](https://hexagonmath.org/2611.01212v1),
which prove the interval `[0.55855, 0.63345]`. The two block substitutions
used for the upper bound originate in
[Niedbala Giraudin's preprint](https://hexagonmath.org/2611.00065v1).
The finite inequalities here use exact rational or integer arithmetic.
The proofs on the infinite lattice use Sections 2 and 3 of Xu's preprint.

## Upper bound

Start with the graph $J$ obtained by adding both diagonals to the
even–even and odd–odd squares of the square lattice $S$. The graph $H$
retains the odd–odd diagonals. Use the tiling by translates of
$\{0,1,2,3\}^2$ by $4\mathbb Z^2$ for $J\to H$, and the same tiling
shifted by $(1,1)$ for $H\to S$. The diagonals removed at each step lie
within tiles of that step, leaving the cross-tile edges identical.

The checker reconstructs the graph and all ports from vertex coordinates.
A port is one endpoint of a cross-tile edge, viewed in its own tile.
Within each tile, the open components partition the open ports, and each
closed port is its own singleton. The certificate lists transports
supported on pairs for which each source class lies in a single target
class. Partition masses are recomputed by enumerating all $2^{16}$
occupation masks per tile. For each positive flow between orbits, choose
one comparable pair and average over the identity and simultaneous
coordinate exchange. This lifts orbit flows to a transport of the
labelled partitions.

Both transports use the same occupation field on $H$. Its independent
factors live on intersections of the tilings and have sizes $9,3,3,1$.
The certificate lists the nine-site orbit masses in least-mask order, the
common three-site law in mask order, and the corner law. Each tile in
either tiling contains four whole factors. This allows the independent
tile couplings in the two steps to have the same global $H$ marginal.

The graph $J$ is the line graph of a rotated square lattice. Independent
sites on $J$ at density $500000001/10^9$ therefore percolate by the
square-lattice bond threshold $1/2$. The partition comparison transfers
an infinite connected component at each step. In the auxiliary graph of
port classes, distinct ports on a path through a tile lie in the same
class. Internal vertices on an infinite simple path in that graph have
degree at least two, so they cannot be closed-port singletons. The
within-tile connections and the common cross-tile edges then give an
infinite open cluster in the target.

## Lower bound

The lower certificate substitutes the following exact decimals into the
posterior invariants and finite comparison of Xu's two-layer exploration.

| Parameter | Value |
| --- | ---: |
| $q$ | 0.558551 |
| $\gamma$ | 0.58371625 |
| Thinning probability | 0.06743856 |
| $T$ | 0.33519756 |
| $Z$ | 0.38894255 |
| $M$ | 0.41013354 |
| $N$ | 0.4734 |

For each type of expansion, the checker enumerates every nontrivial
upward event on the published child bits and compares its probability
with independent Bernoulli($q$) bits. Layer exchange handles the other
type of expansion. The posterior comparison is affine after
multiplication by the positive denominator $1+qv$, so the endpoints of
each allowed interval for $v$ suffice. The exact minimum over the 56
finite comparisons is positive.

This gives the exploration comparison at every depth. If independent
sites at $q$ percolate on $S$, the comparison makes density $1-q$
percolate on a spanning subgraph of its matching lattice $S^*$.
Russo's identity $p_c(S)+p_c(S^*)=1$ then gives $p_c(S)\ge q$. If the
comparison process on $S$ at density $q$ has zero percolation probability,
monotonicity gives the same bound.

## Reproduction

From the repository root, with Python 3.10 or later and no extra packages.

```sh
python3 -B experiments/square-lattice-site-percolation/verify.py
python3 -B experiments/square-lattice-site-percolation/verify_lower.py
```

`certificate.json.gz` contains only data. The upper checker reads the
two sets of orbit representatives and positive flows and verifies
comparability and every row and column sum. The lower checker builds the
local probability laws directly.
