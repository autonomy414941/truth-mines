# Square-ring 4/3 with arbitrary port order, skew, and arc subdivisions

Every block is a cycle of four ports with arbitrarily subdivided
arcs. It has two distinct incoming and two distinct outgoing
ports, either adjacent or alternating in their cycle order.
The blocks form a ring, where each seam is an arbitrary 2-by-2
matrix of mass one. Let x be a Held--Karp vector on this support.
Suppressed long arcs have weight one.

Every such x admits a connected spanning Eulerian cover whose expected
edge incidence is at most 4x/3, with all edges in the positive
support. Internal subdivisions have x=1 along the subdivided arc
by their degree-two equations and the edge upper bound.

## Shared layer decomposition

For an adjacent-port block let p_i be its common marginal on the normalised
incoming and outgoing bits, m_i=min(p_i,1-p_i), and temporarily
reverse both labels at a block if needed to make label zero the
majority. Choose one shared threshold U uniform on [0,1).
A port side is active when U<2m_i (fair bits) and fixed otherwise
(its bit fixed as the majority). A seam between two active
sides is a balanced mixture of the two permutations. If only
one side is active, the seam selects its active label fairly
and the other label is fixed; if neither is active, select
the unique deterministic edge.

Here p_i and m_i are indexed by individual port sides; adjacent-port
blocks have equal marginals on both sides after reversal of the outgoing
bit, so they are either fully active or fully fixed. These level
matrices average exactly to each original seam
matrix. For example when p_i>=p_j>=1/2, subtract the symmetric
part (pair each diagonal with its opposite diagonal and each
off-diagonal with its transpose). This has mass 2(1-p_i);
the residual entries lie in row zero and are p_i+p_j-1
and p_i-p_j. The interval with one active block supplies each
of these two positions equally with mass p_i-p_j; both fixed
supply the residual 2p_j-1 at position 00. Other cases follow
by transpose and relabelling.

At an active adjacent-port block set a'=1-(1-a)/(2m_i); at a fixed block use
the unique compatible Hamiltonian path. This decomposes the
original internal x: the suppressed active block uses horizontal
a' and vertical 3/2-a', and the fixed part is a path incidence
vector. Since a>=1-m_i and a<=1, a' belongs to [1/2,1].
Every original unit vertical path is unit in each positive
weight component because the decomposition is convex and every
component has edge values <=1. A fixed block includes all such
paths on its chosen Hamiltonian path. If an active block has a
long vertical path then a'=1/2; its two vertical sides both have
conditional weight one, even if one is a single edge.

At an alternating-port block, the internal complement matrix
T_{ij}=1-x_{ij} has row and column sums equal to the incoming and
outgoing port incidences. Apply
the seam matrix threshold rule to T, with internal layer values
equal to one minus the layer table T. This preserves x exactly
and all layer values lie in [0,1]. Thus any original unit arc
has weight one at every positive-weight layer, and the
remaining arcs can be treated as single edges. Whenever both
ends of a local table T are active, refine its balanced matrix
into the two pure permutation tables. Do the same for the
seams between active sides.

## Odd and even local modes

Use the odd mode with probability 2/3 and the even mode with
probability 1/3. A fixed adjacent block uses its deterministic
Hamiltonian path in odd mode and doubles it in even mode.
An active adjacent block uses the local path from the
[twisted-square repair](twisted-square-ring.md) in odd mode:
a nondefect uses the 3-edge path and a defect uses a 2-edge
path plus a doubled attachment, horizontal with probability
q=max(0,3a'-2). When there is a long vertical arc, a'=1/2 and
q=0. An omitted long arc is replaced by doubled excursions
from both ends, leaving one physical link absent (chosen
uniformly); this visits its interior and preserves degrees
and connectivity. In even mode use both vertical tracks as
the default. When a horizontal arc is long, a'=1, there
cannot be any long vertical arc in that layer and the odd
repair always uses both horizontal arcs (q=1). In even mode
instead use both horizontal arcs once and double one of the
two vertical edges uniformly. This gives a connected local
piece with odd parity at all four ports.

For an alternating-port block use the following rules:
* Both sides fixed: choose the Hamiltonian path excluding the
  selected pair edge (which is the zero layer weight); use
  the doubled path in even mode. All unit arcs are included.
* One side active: the two half edges touch the selected port
  of the fixed side; the two unit arcs touch its unselected
  port. In odd mode the Hamiltonian path omits just the
  selected half edge, preserving both unit arcs. In even mode
  use the two unit arcs as a path between the active ports
  and double one half edge with equal probability, connecting
  that path to the selected fixed port. It is a connector.
  Mixed load is one on unit arcs, and 2/3 on each half edge.
* Both sides active: the two layer unit arcs, the complement
  of the selected T permutation, form longitudinal tracks.
  Define nondefect by choosing the local endpoint pair from
  the T permutation. For either endpoint relation use the
  Hamiltonian path omitting the chosen pair edge. At a defect
  this can omit a unit arc; cover any such long arc's interior
  by doubling the two excursions leaving one uniformly chosen
  link absent. With lane symmetry and defect probability 2/3,
  the odd loads are at most 3/2 on each unit physical edge
  and 5/6 on each half edge. In even mode use both unit
  tracks once, initially with no half edge.

## Sewing and edge accounting

In each active segment (view the alternating port sides as
separate nodes of the bit cycle), choose the starting lane
fair and propagate across selected seam permutations and
chosen defect bits. Each block edge of this active segment
can have defect probability 2/3 independently. Fixed
boundaries impose no lane constraint because the corresponding
one-sided table is fair on the active side. In a fully active
cycle, choose defect sets with parity consistent with the
chosen block and seam permutations, and give every block
defect probability 2/3 by mixing uniform cardinalities; this
is possible for k>=4. Once again fair complementing of the
starting lane keeps all active side marginals and all seam
pair probabilities of the sampled layer.

In even mode, use both edges of each realised balanced seam
or double a deterministic seam edge. The connector blocks
(fixed, adjacent with horizontal-long arcs, or alternating
with one active side) join the longitudinal tracks so if at
least one occurs the result is connected. If no connector
occurs, at every block there are exactly two inbound-to-
outbound tracks. The even construction can have at most two
components and they have one track each at every block.
Pick uniformly one of the 2k short cross links (adjacent
horizontal edges or alternating half edges) and double it
if a join is needed. The conditional load on each such edge
is at most 1/k, and no long arc is used for this purpose.
For the
alternating blocks the final half-edge bound is
(2/3)(5/6)+1/(3k)<=2/3. Unit tracks remain at most 4/3.
For an active adjacent block with no long horizontal arc, its mixed
horizontal load is at most
(2/3)(1-d/2+dq)+1/(3k) <= (4/3)a', where d=2/3.
For its short vertical arcs it is at most
2/3+(2/3)d(1-q) <= (4/3)(3/2-a'). For long vertical arcs the
odd expected physical load is at most 3/2 (including the
excursions) and the even load one, giving 4/3. In the
horizontal-long case the mixed horizontal load is 11/9 and
the vertical load 2/3. Fixed-block edges and all seams
meet the cap from the 2:1 mixture of single and doubled uses.
Taking expectations across the layers gives the claimed
coordinatewise bound.

## Independent replay and prior work

The exact checker reconstructs a 28-vertex mixed port-order
instance with both horizontal and vertical subdivisions and
skew weights. It checks all suppressed cuts and constructs 216
spanning Eulerian multigraphs with rational probabilities and
maximum edge ratio 4/3. That fixture is a check, not a
replacement for the all-ring proof.

The uniform untwisted equal-length long-vertical ring is the
Boyd--Sebo k-donut graph after moving block boundaries from
unit paths to half-squares
([original paper](https://pagesperso.g-scop.grenoble-inp.fr/~seboa/sebo_files/papers/lncs17ipcofund.pdf),
Section 4 and Figure 2). [Jin, Klein, and Williamson](https://arxiv.org/abs/2211.04639)
already obtain 4/3 for the half-integral cycle-cut class
including k-donuts. The present scope is not all of that
class; it includes non-half-integral seam and internal weights
and arbitrary admissible mixtures of port orders and arc
subdivisions on the specified ring. There is no reduction here
from arbitrary supports to this ring family.
