# Factor quotients with arbitrary four-regular topology

Consider cycle factors and a connected quotient whose vertices are hubs and
whose edges are pure factor chains, allowing parallel edges and loops
(counted at their two ends). At a hub the four port groups are individually
contiguous in its marked-edge order. All marks are distinct, all arms
have the same uniform winding k >= 3, and each arm is long enough for
arbitrary singleton permutations and their induced pair transport.
Then the subtour vector admits a coordinatewise four-thirds tour distribution.

At each hub choose one of the two cyclically adjacent perfect matchings.
Any choices give a transition decomposition into circuits. If there is
more than one circuit, connectedness gives a hub used by two distinct
circuits, and switching the matching joins them: each pair was on one
circuit, so replacing both pairs cross-connects the two cut-open paths.
Iteration gives a transition system M1 with one Euler circuit, the usual
four-regular forbidden-transition argument (Kotzig). Let M0 be the other
adjacent matching at each hub. Replace each hub by its two M0 intervals
closed by virtual edges; its removed original connectors are the M1 pairs.
This gives artificial rings. The existing grouped law on identical local
profiles applies at all artificial intervals; pure chains permit using
one common canonical sample at all intervals of any one artificial ring,
with its own orientation for each interval fixed by forward cyclic order
on the physical hub. Every ring uses the same singleton/pair mode and
virtual multiplicity. This comes from sharing their common outer law.
Conditional on singleton mode and virtual multiplicity two, let p be the
grouped law's probability of a detached fragment. The established bound
gives p <= (3k-2)/(k(2k-1)) <= 1/2.

Make an auxiliary graph on artificial rings, with an edge whenever the
two intervals of a hub lie on distinct rings. It is connected, since
contracting the chains and then contracting back the original hubs gives
a connected graph. Choose a spanning tree and a tree bipartition. In the
doubled singleton mode select one side of that bipartition by a fair coin,
and independently retain each ring on the selected side with probability
2p. Draw one sample of the grouped law conditional on damage and give it
to all retained rings; each other ring receives a no-damage conditional
sample. Empty or zero-probability classes need not be sampled. Every
ring has its prescribed marginal. All detached fragments face the same
physical side of their oriented intervals. Since each real connector
joins a last endpoint to a first endpoint, there are no isolated
fragment-fragment attachments; each fragment attaches to a core.
Cores within each artificial ring connect through their arms. At a hub
on the spanning tree at least one of its two rings is undamaged. Its two
connectors face opposite ways between the two rings, so at least one
joins their cores. Hence all cores are joined. Rings may both be damaged
at hubs off the chosen tree.

In the once-used singleton case each possible split has a seam endpoint
on each side with the corresponding group, so the M1 Euler circuit
connects the result even if everything splits. In pair mode each
possible split has a three-seam piece incident to both arms, and a
one-seam piece attaching to its own arm. Thus each artificial ring
remains connected and inserting real connectors joins them. The
deleted and restored endpoint multiplicities agree in every mode,
preserving degree parity and every marginal. This proof uses no
planarity or cactus assumption.

In higher degree the same proof applies if the M1 transition is
Eulerian and the directed connector graph, oriented last-to-first
after contracting the artificial rings, contains a spanning tree
of bidirectional pairs. A limitation is sharp for the double-use
core/fragment template on a directed n-cycle of distinct rings, one
interval per ring at the junction (n >= 3). Each damaged interval
has one fragment, with exactly one incident connector. Any
fragment-fragment connector isolates those two fragments; consequently
a successful realization loses at least one distinct connector per
damaged interval from its core graph, irrespective of how fragment
orientations are coupled. Connecting n cores around a cycle loses at
most one connector. Thus the total damage probability budget is
at most one, and equal p requires np <= 1. This is not a lower bound
on tours, nor a proof that alternative local laws force nonzero p.
It identifies the failure of changing only the joint state coupling
when using a fixed local law with np > 1.
