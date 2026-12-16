# Arbitrarily many noncrossing prescribed chords by port insertion

## Insertion closure

Take any locally feasible certified block in the README's three-port
model, with a robust local law and uniform even-port designation.
Suppose a port p has exactly two positive incident residual edges, ap
and pb, both of weight one half. Replace a-p-b by a-u-p-v-b, again
with half weights, and add the prescribed unit edge uv. All other
weights are unchanged. The resulting block is feasible and has a
robust local law, preserving the designated even port state by state.
This applies to real local laws, not only three deterministic states.

For feasibility use the union-of-pairs characterization in
[nine-full-proof.md](nine-full-proof.md), which holds for any number
of prescribed pairs. Such a set does not contain p. If it excludes the
new pair, the two replaced edges contribute the same cut weight as
before. If it includes the new pair, let q be the number of old
neighbors a,b in the set; the old cut gets q half-edges from the old
fragment and the new cut gets 4-q half-edges. This does not decrease
the cut. If the new pair is the whole set it has four outgoing half
edges by itself. All slot degrees satisfy the required equations.

Normalize old law mass to three. The state whose designation is p
has mass 1 and must contribute port degree at least 2 by connectivity
and parity; the other states have total mass 2 and degree at least 1.
The two old incident budgets each equal 2, so both are saturated;
port degree is exactly 2 or 1 as indicated. Write a0,b0,c0 for the
even-port masses of (1,1),(2,0),(0,2) on the two incident edges.
They sum to 1; the odd-port masses of (1,0),(0,1) are respectively
a0+2c0 and a0+2b0 by saturation.

Use the following local fragment replacement, in the edge order
(au,up,pv,vb,uv), where x,y are the old loads on ap,pb:

    untoggled : (x, x, y, y, 2)
    toggled   : (x, 1-x mod 2, 1-y mod 2, y, 1)

In the second row, the inner entries mean 1-(x mod 2) and 1-(y mod 2).
Toggle all mass of even pairs (2,0),(0,2), no even pair (1,1),
a0+c0 of the odd-left mass and a0+b0 of the odd-right mass.
The available masses are sufficient, and one may split any old
state probabilistically without changing its designation or the
rest of the multigraph. Each replacement remains connected on p,
u,v and exactly the old attached outside endpoints. The parities
at all old vertices are preserved; u,v are even.
The new half-edge loads are 2 each: for the left inner edge they
are a0 from the untoggled even pair, b0+c0 from the toggled even
pairs, c0 from untoggled odd-left, and a0+b0 from toggled odd-right;
the other side is symmetric. Total toggle mass is 2, so the new unit
edge's load is 2+(1 times 2)=4. Previously prescribed edges were
unchanged; the new unit edge is odd in toggle states and doubled
otherwise, and can be subdivided arbitrarily. This proves closure.

## The arbitrary-size noncrossing cycle family

Let the residual support be one simple cycle of half-edges containing
the three ports. Draw the prescribed matching of the other vertices
as chords. Suppose their endpoints do not interleave in cyclic order.
Every feasible such block is obtained from the triangle on the
three ports by the insertion operation above.

Partition the circle into the three open arcs between ports. No
prescribed chord can have two endpoints in the same arc: the interval
between those endpoints has no port, and noninterleaving implies
that all vertices in that interval, including the endpoints, form a
union of pairs. Its cut has only two residual half-edges and violates
the required capacity 2. Thus every chord joins two distinct port
arcs. In any given arc, all endpoints joined to the preceding arc
come before those joined to the following arc; otherwise one chord
of each type interleaves. Between each adjacent pair of arcs, the
matching order must reverse (otherwise two chords interleave).
Consequently the chords form three nested groups, one around each
port, with each group completely determined by its size. Repeated
insertion at the three ports creates exactly those groups; one may
insert groups in any order. The triangle starts with the three
two-edge paths, one through each designated even port, which
have exact aggregate load two on each half-edge. By insertion closure
all noncrossing feasible blocks have the four-thirds law with no
size bound. The same classification shows all described nested
groups are feasible.

The closure also enlarges *any already certified block* at any port
with exactly two positive residual entries equal to one half, even
if the core has crossing chords, several residual cycles, or real
weights elsewhere. These results do not classify arbitrary large
crossing blocks or establish the general metric four-thirds bound.
