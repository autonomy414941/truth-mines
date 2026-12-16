# Full half-integral nine-slot local rounding (exact finite proof)

For three ports, six internal slots arranged in three prescribed unit
pairs, and a half-integral residual degree-one vector y, impose the
local cut thresholds 1 for cuts separating ports and 2 for all other
nontrivial cuts. All such blocks have uniform three-port local
integer distributions dominated by (4/3)x, where x adds the prescribed
unit edges to y. The distributions are robust under arbitrarily
subdividing the prescribed unit edges. They glue on a bridgeless cubic
quotient as in three-port-five-slot-gadget.md; no optimality of
arbitrary nominal costs is inferred automatically.

When y has a unit edge, use the unit-contraction argument in
three-port-nine-slot.md and the seven-slot full theorem. Otherwise the
half-edge support has degree two at every slot, and is a disjoint
union of ordinary cycles. Its component length multiset can only be
{9}, {3,6}, {4,5}, or {3,3,3}. This last list includes the even-cycle
cases: they are needed for the claim about all half-integral points,
not just the original degree-only extreme points.

The verifier verify_three_port_nine_half.py enumerates undirected
labeled cycles (start at least vertex, choose one orientation), or
partitions into three unlabeled triangles (each chosen block contains
the least remaining vertex). It excludes half-support that intersects
a prescribed unit pair, and quotients by the group of all permutations
of three ports and all permutations and reversals of the three unit
pairs. There are 73 orbits. Exactly 57 pass the full local cut rule:

    half cycle sizes   pass   reject
    9                    32        7
    3,6                  12        4
    4,5                  11        4
    3,3,3                 2        1

For each passing orbit exactly enumerate every assignment of 0,1,2
copies by choosing the odd support, inspecting its odd vertex set,
then choosing the doubled edges on its complement. Filter for
connectedness by repeated bit-reachability. Choose one state per even
port, bounding aggregate half-edge usage by 2; a prescribed unit edge
must be odd twice, which bounds its usage by four even after a formerly
unused edge is turned into a broken doubled path. Such a triple
exists in all 57 orbits. The implementation checks the certificate
again by direct integer sums for each returned triple and gates the
full orbit counts. Mix local laws to cover any real convex combination
of these half-integral blocks, and optionally the individually
certified denominator-six example. The claim does not cover the
entire nine-slot local cut polytope.
