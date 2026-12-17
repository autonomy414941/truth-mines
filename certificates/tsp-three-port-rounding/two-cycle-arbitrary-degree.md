# Unbounded-degree two-cycle transfer with a single three-coloring

For a prime p>=7 set n=2p. Take the cubic bipartite circulant with
vertices L_i,R_j, indices modulo n, and edges j-i in {0,2,5}.
Use the shift-5 matching as color zero. The two shift-0/2 factor
cycles are exactly the even-index and odd-index components, each
of length n. Every zero-colored edge connects them. Cap edges may
be any mutually nonadjacent subset of the zero matching. Their
conflict graph has degree at most four: each zero edge has two
endpoints with two nonzero incident edges each, and each of those
four encounters at most one other zero edge. Hence at least n/5
caps can be reserved in a single torso, unbounded as p grows.

Flip the two nonzero colors independently on either parity factor
cycle. The color-zero matching is unchanged, each cap remains
neutral, and flipping just one cycle reverses every zero-cap's
profile type. With no relative flip, each other complementary
factor has a Hamilton cycle by gcd(n,5)=gcd(n,3)=1. With a relative
flip that factor alternates shift-5 matching edges with shifts
0 on one parity and 2 on the other. On the L vertices its
one-step walk changes parity, and its two-step walk advances
2*5-2=8 (or its negative if the traversal is reversed).
As gcd(p,4)=1, this also traverses all L vertices, so the factor
is Hamiltonian for either nonzero color.

The torso is cyclically 5-edge-connected. A cut of size <=4 that
splits just one parity factor cycle has at least two factor
crossings; the other cycle may be assumed wholly outside, and
then every chosen vertex has its shift-5 matching edge crossing.
There are thus at most two vertices on that side, acyclic. If
neither cycle splits, the whole nontrivial cut has n crossings.
If both split, each contributes two factor crossings and no
matching edge crosses. Thus the chosen vertices must be an interval
in each parity-factor cycle, corresponding under the shift-5
matching. Parameterize even cycle positions 2i as L_(2i) and 2i+1
as R_(2i+2), and odd cycle positions 2i as L_(2i+1), 2i+1 as R_(2i+3).
The matching from even to odd maps positions t by t+3 for even t,
t-5 for odd t (mod n). If an interval has length between 2 and n-2,
both parity subsequences are nonempty proper circular intervals of
the p indices and have unique first elements. In its image, odd
start minus even start equals 3 when t starts even and 4 when t
starts odd, in these p-index coordinates. For an actual interval
on the odd cycle, the difference would have to be 0 or -1. This
is impossible for p>=7. Singleton and co-singleton intervals
produce a cut whose one side consists of just two matching
endpoints, acyclic. Every cut has size >=3 by these same counts.
Thus girth is >=6 as well.

Root any assembly tree of such torsos, choosing any allowed
distinct caps and every fixed bipartite-compatible seam wiring.
Use color zero as the center at every cap. At a child incoming
cap, flipping precisely one parity cycle chooses its profile type;
swapping both then makes the ordering of the two nonzero colors
match the prescribed parent pattern. Choose colorings down the
tree. In global color zero the local two parity cycles are joined
separately across each empty seam (same-color/neutral pairings),
so remain exactly two global cycles: the association is a
permutation of two labels at each tree edge, with no inconsistent
label around a loop. Every surviving original zero matching edge
joins these two global cycles. No new seam edge is zero. Thus the
quotient has exactly two vertices and sum n_i-2(k-1) parallel edges
for k torsos, >=6. In either nonzero global color, every local
factor is Hamiltonian and opens on the two unselected stubs of
each seam. Gluing along the assembly tree joins these factors to
one Hamilton cycle. Uniform global color yields a uniform matching
law with Q6-or-trivial quotients in all three states. This is
stronger than merely preserving averaged 8/9 and works with no
uniform bound on the assembly tree degrees.

The assembled object is itself a universally transferable fresh
torso at any surviving color-zero edge: its center-selected state
is neutral; flipping colors on one of the two global zero-factor
cycles reverses the cap type, while restricting on each local
torso to a parity cycle flip, so nonzero factors remain Hamiltonian.
Thus mix the two proper colorings as needed to match any incoming
mask table. All Q6 quotient states pack three trees avoiding the
at most two deleted selected cap edges. Nonempty masks use the
one-sided replacement, and empties cannot double split a neutral
side. This attachment uses no extra parent budget. Arbitrarily
many internal cyclic four-cuts in the fresh object are harmless
for this particular cap law; no unconditional closure or claim
on arbitrary cap edges is made.
