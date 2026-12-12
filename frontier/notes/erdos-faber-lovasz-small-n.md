---
status: active
related: [erdos-faber-lovasz-small-n]
summary: Varadarajan's long-line reduction covers complements of at most three points and reports computations through order 14.
---

# Erdős–Faber–Lovász for small orders

## Verified obstructions

[Varadarajan, *Long lines in the Erdős–Faber–Lovász conjecture*, v2](https://zenodo.org/records/24989186)
gives a sufficient condition for a line of size $k$ with $m=n-k$ points
outside it. Assuming EFL on $m$ points, $k \ge 2m-2$ suffices. This applies
to linear hypergraphs with edges of size at least two. Add each uncovered
pair as a line, then restrict the resulting coloring to the original edges.

In particular, for $n \ge 7$ and $1 \le m \le 3$ we have $k \ge 4 \ge 2m-2$
and EFL on the complement is immediate. A spanning edge is alone.
[Kirchweger, Peitl and Szeider](https://doi.org/10.4230/LIPIcs.SAT.2023.13)
cover the smaller orders. Excluding lines of size at least $n-3$ therefore
does not shrink the known remainder.

## Surviving leads

Varadarajan reports exhaustive computations for orders 13 and 14 and an
eight-point line bound at order 15. These are external claims. This note
does not certify the computations. For a stronger general reduction,
compare against both the unconditional line threshold
$\max(n-14,\lceil(2n-2)/3\rceil)$ reported there and the paper's local
conditions for $k \ge m$.
