# All half-integral thirteen- and fifteen-slot blocks

In the README's three-port model, all feasible half-integral local
vectors with 13 or 15 slots have a robust three-state four-thirds
certificate. This extends the [eleven-slot half-integral result](eleven-half-proof.md),
not any full-real theorem beyond nine slots. A residual unit link
contracts two slots exactly as there; this preserves half-integrality,
so the smaller result applies recursively. Under this contraction the
nonoverlap proof for the new prescribed edge is the same four-slot
cut argument, independent of the total size.

## Geometric orbit enumeration

A unit-free residual half-integral vector has a two-factor of half
edges. For every nondecreasing partition of n into cycle lengths at
least three, fix those disjoint cycles on abstract positions. Place
the three ports at any three positions, and enumerate every perfect
matching of the remaining positions, rejecting pairs that are edges
of the two-factor. These are exactly the possible prescribed pairs.
The descriptors assign to each position either its partner or a port
marker. Recursively choosing the least unmatched position and each
allowed partner generates all matchings.

Two descriptors are equivalent exactly when an automorphism of the
fixed abstract two-factor carries one to the other. Such an
automorphism permutes same-length cycles and chooses independently
a rotation and orientation for each cycle. This decides equivalence
up to port permutation and pair flips and permutation after
relabeling. The enumerator marks the full orbit of each new
descriptor before testing it. This replaces factorial permutation
of slot labels by, before symmetry and adjacency, at most
binomial(n,3) times (n-4) double factorial descriptors per partition.
As a cross-check, at eleven slots its six accept/reject counts
match the independent earlier labeled-cycle sweep exactly.

Use the union-of-pairs cut reduction in
[nine-full-proof.md](nine-full-proof.md): it holds for arbitrary
numbers of prescribed pairs. For a union of pairs the matching
contributes zero and half edges contribute one-half each, so test
that at least four cycle edges leave every nonempty union.
The robust-state search and exact check are those in the
[eleven-slot proof](eleven-half-proof.md): enumerate odd-edge
assignments from chord bits and solve the remaining, disjoint
doubled augmentations recursively. No MILP solver is used.

## Exact counts

At 13 slots:

| Cycle lengths | Rejected by cuts | Certified |
| --- | ---: | ---: |
| 3,3,3,4 | 16 | 27 |
| 3,3,7 | 48 | 136 |
| 3,4,6 | 101 | 274 |
| 3,5,5 | 34 | 111 |
| 3,10 | 212 | 905 |
| 4,4,5 | 59 | 137 |
| 4,9 | 229 | 833 |
| 5,8 | 139 | 673 |
| 6,7 | 136 | 657 |
| 13 | 640 | 3,812 |
| **Total** | **1,614** | **7,565** |

At 15 slots:

| Cycle lengths | Rejected by cuts | Certified |
| --- | ---: | ---: |
| 3,3,3,3,3 | 7 | 8 |
| 3,3,3,6 | 85 | 191 |
| 3,3,4,5 | 204 | 506 |
| 3,3,9 | 442 | 1,576 |
| 3,4,4,4 | 117 | 226 |
| 3,4,8 | 838 | 2,940 |
| 3,5,7 | 503 | 2,276 |
| 3,6,6 | 301 | 1,232 |
| 3,12 | 2,390 | 12,481 |
| 4,4,7 | 463 | 1,400 |
| 4,5,6 | 637 | 2,317 |
| 4,11 | 2,452 | 11,216 |
| 5,5,5 | 82 | 339 |
| 5,10 | 1,481 | 8,812 |
| 6,9 | 1,346 | 8,368 |
| 7,8 | 1,196 | 7,954 |
| 15 | 8,021 | 57,034 |
| **Total** | **20,565** | **118,876** |

The C++ enumerator gates every per-partition count and independently
checks its returned parity, connectivity, and multiplicity budgets.
The separate Python replay checks the cut constraints and reconstructs
and verifies every printed witness, reclassifies each cycle partition,
and checks independent orbit uniqueness for 13 slots. These are local
statements; the cubic-quotient reduction is unchanged, and no assertion
is made about arbitrary half-integral subtour points.
