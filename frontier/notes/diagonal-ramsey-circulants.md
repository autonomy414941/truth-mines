---
status: settled
---

# Circulant Ramsey (5,5) graphs on 42 and 43 vertices

[Ivanov’s exhaustive search](https://github.com/vladi160/ramsey) rules out
both orders. For either order, an undirected circulant has 21 independent
distance choices. Swapping colors pairs each choice of distances with its
complement. The search checks 1,048,575 representatives, and the remaining
pair consists of the empty and complete graphs.

At order 43 this also rules out any graph with an automorphism of order 43.
Such a permutation on 43 vertices must be a single cycle. Labeling vertices
along the cycle makes adjacency translation invariant. This argument
leaves graphs without that symmetry open. It gives no general bound for
larger orders, since deleting a vertex can destroy cyclic symmetry.
