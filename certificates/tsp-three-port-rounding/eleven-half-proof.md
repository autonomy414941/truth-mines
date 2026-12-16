# All half-integral eleven-slot three-port blocks

In the README's local model take three ports and eight internal slots
covered by four prescribed unit edges. Every feasible half-integral
point has a uniformly weighted three-state local integer law meeting
the four-thirds coordinate bounds, robust under arbitrary subdivision
of the prescribed unit edges.

A residual unit edge contracts to the full real nine-slot theorem as in
[nine-extra-proof.md](nine-extra-proof.md): a residual link between
internal pairs forms a three-unit chain, while a residual link to a
port simply relocates the port over a two-unit chain. The compression
works for this conclusion with no chosen subdivision length. The
particular **three-state** conclusion for contracted points requires
care: the nine-slot theorem may use more than three states at a
non-half-integral residual point. Here the residual point is
half-integral and contraction preserves half-integrality, so the
three-state half-integral nine-slot result suffices.

Otherwise all positive residual edges have weight one half, and the
residual support is a disjoint union of ordinary cycles. Their possible
size partitions are 11; 3+8; 4+7; 5+6; 3+3+5; and 3+4+4. The exact
enumeration labels these cycles with their smallest slot first, one
orientation, and equal-length cycles in increasing order of their
smallest slots. It rejects any half-edge coinciding with a prescribed
edge. The symmetry group is all permutations of the ports and all
permutations and flips of the four unit pairs.

| Cycle sizes | Rejected by cut | Certified |
| --- | ---: | ---: |
| 11 | 62 | 308 |
| 3,8 | 25 | 86 |
| 4,7 | 28 | 81 |
| 5,6 | 19 | 70 |
| 3,3,5 | 6 | 17 |
| 3,4,4 | 12 | 23 |
| Total | 152 | 585 |

## Exact robust-state criterion at any size

For a half-integral block with no residual unit edge, let H be its
half edges, U its prescribed unit edges, P its three ports. A state z designates even port z.
First select an odd-edge subset O_z with odd set P minus {z}.
Each edge of U must be odd in at least two states, and each edge of H
can be odd in at most two. Include all unit edges in every state,
once if odd and twice otherwise. Let B_z be the underlying graph
on O_z union U, and let F be the half edges odd in none of the three
states. Each half edge in F can be doubled in at most one state.
Any half edge odd somewhere has insufficient remaining budget to
be doubled elsewhere. Thus the remaining question is exactly to
partition a subset of F into three augmentations, one to connect each
B_z. For each subset S of F write k_z(S) for the component count of
B_z union S. Equivalently, for every S contained in F require

    sum_z (k_z(S)-1) <= |F minus S|.

Indeed contract each B_z and use its graphic matroid on F. For state
z the rank of S is k_z(empty)-k_z(S) and a spanning set needs
k_z(empty)-1 independent edges. The
[matroid union rank formula](https://sites.math.washington.edu/~thomas/teaching/m514_web/50YearsIP.pdf#page=224)
gives precisely the displayed requirement for disjoint full-rank sets,
including when some edges become loops or parallel after contraction.
The enumerator uses a simpler exhaustive assignment of useful doubled
edges. A branch that skips an edge already useless for all states is
safe because adding further edges only merges components.

This criterion is also necessary for three equally weighted states
on the graph after sufficiently subdividing unit edges. If each
prescribed path has length L>=5, parity is constant along it in each
state; connectivity permits at most one segment omitted. If only one
state is odd, aggregate path load is at least 5L-4>4L; if none is odd,
it is at least 6L-6>4L. Hence any such three-state certificate has at
least two odd states on every prescribed path. Compress it, putting
the corresponding unit edges into each baseline graph (adding edges
can only help connectivity). Normalize odd edges to one copy and
positive even half edges to two, without changing parity or losing a
support edge. The remaining choices are exactly the criterion above.

For the finite proof, a fixed spanning tree lets the enumerator
generate every odd-edge choice: choose its bits on the chords, then
the desired vertex parities force tree bits from leaves to the root.
Test all triples, and find disjoint doubled augmentations recursively
with an exact budget. The verifier independently checks every emitted
certificate for half degrees, cut feasibility, distinct orbit,
connectivity, odd sets, and total usage including restored prescribed
paths. All 585 admitted orbits pass. This does not decide the full
real eleven-slot local region.
