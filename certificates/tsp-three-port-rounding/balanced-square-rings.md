# Balanced-port square rings

Consider q>=2 factors that are squares on two incoming and two
outgoing vertices, arranged as an oriented ring. Every seam has
total x-mass b in [1,2], every port has seam mass b/2, and x is
subtour feasible. Then a coordinatewise Eulerian tour law has
ratio 5/4 for q=2 and q/(q-1) for q>=3. In particular the
statement includes small and zero internal weights.

Number the 2q layers cyclically, with two ports in each layer.
At both internal and seam joins there are two possible perfect
matchings (preserve/swap the port index). For each seam the
normalized block is b/2 times the doubly stochastic matrix
M(t), parametrized by the swap probability t. For each internal
join x is 1-(b/2)(1-M(t)) entrywise, by degree two and the fact
that a 2x2 doubly stochastic complement interchanges the
matchings. Thus x(b,t) is affine in b and b*t. For b=1 this is
an oriented unit-bundle point and the unit-ring law applies for
every t in the cube, not just for those produced by original x.

For every even bit vector v, start at either port and follow
the deterministic switches v around the ring. This selects
exactly one port in each layer and closes. The selected side
has cut value 2q-q*b+b*D(t,v): each seam contributes b times
its mismatch probability; each internal join contributes
2-b plus b times its mismatch probability. Consequently
D(t,v)>=q-(2q-2)/b. At b=2 the odd bit vectors yield Hamilton
cycles, as one lap exchanges the two ports.

Let a=2-2/q. For b in [1,a], with fixed t use the affine
mixture at 1 and a (for q=2 this interval is just {1}). At
a, the entire cube reduces to its bit vertices. An odd bit
vertex at a similarly mixes 1 and 2. The even bit vertices at
a are all gauge-equivalent to the all-preserve template,
by relabeling the two ports successively; consistency of the
last relabeling uses even parity. This template is handled
below.

If b>a, put p=(b-a)/(2-a) and beta=2p/b. The cut bounds give
D(t,v)>=beta for each even v. Thus there is a decomposition of
t as (1-beta)t0+beta t1 with t0 in the cube and t1 in the odd
parity polytope. To see this, if t is in the parity polytope
take t0=t1=t. Otherwise, it has distance d<1 to a unique
even v (two distinct even vertices are at distance at least
2). Write t=(1-d)v+d u with u a convex mixture of the odd
neighbors of v: neighbor i gets weight |t_i-v_i|/d. If d=0
then beta=0, already handled. Since d>=beta, extract beta u
and leave the remaining mass within the cube. The parity
polytope characterization used here follows by cutting the
cube by D(t,v)>=1 for every even v. A point with one
fractional coordinate fails one cut. At a point with >=2
fractional coordinates two distinct active cuts must have
their even vertices at distance exactly two, and all other
coordinates fixed equal to their common bits. The gradients
restricted to the fractional coordinates of two such cuts
are opposite. Thus at a fractional feasible point the active
cut gradients over the fractional coordinates have rank at
most one, so the point is not a vertex. The integral vertices
remaining are precisely the odd ones.

Because x is affine in (b,bt), its decomposition is exactly
(1-p)x(a,t0)+p*x(2,t1). At p=1 the unused t0 is immaterial.
There is no need to assume that an arbitrary prescribed
mixture of labels can satisfy independently imposed seams.

## Even critical template

With v=0 and b=a, each internal preserve edge has weight
1/q, each internal swap edge has weight 1, and each seam
preserve edge has weight (q-1)/q (the other seams are zero).
For odd q>=5 use all internal swaps and all seam preserves:
one lap has odd parity, so this is Hamilton. For even q>=4
replace the swap matching by the preserve matching on one
uniformly sampled internal join, and use the same seams.
The low edges then have use 1/q; every internal swap has use
at most 1, and every available seam use equals 1. In both
cases the cap q/(q-1) holds. At q=3 three explicit Hamilton
cycles average to x itself. At q=2 the critical point is a
unit ring. Combined with the unit bounds (1+1/q for q>=3)
this proves the ratios claimed above. No optimality is claimed.

## Quantified departure from balanced ports

For an arbitrary feasible point on this support, simultaneous
interchange of the two ports in every layer is a support
automorphism F. The point (x+Fx)/2 is feasible, with balanced
ports and unchanged seam total b. If x and Fx are bounded by
R times each other coordinatewise (paired zeros allowed), a
law of ratio rho for the average uses <=rho*(1+R)*x/2 on the
original point. Thus q=2 with R<=17/15, and q>=5 with
R<=(5q-8)/(3q), give 4/3 guarantees without exact port balance.
This does not yet allow arbitrarily imbalanced seams or cover
general quotient topology.

## Exact obstruction to an unrestricted two-mode carve

For q=2 and b in (1,2), fix p=b-1. Extracting p times a balanced
b=2 Hamilton mixture, while keeping the remaining normalized
point in the unit-ring feasible face, is equivalent to an
interval-box test. For each join its swap probability s is
constrained by all residual edge lower bounds and internal edge
upper bounds (seam upper bounds follow from the nonnegative
unit bundle sum). This gives four closed intervals contained
in [0,1]. The b=2 part is a Hamilton mixture in precisely the
odd parity polytope. A nonempty box intersects this polytope
iff its maximum L1 distance to each even corner is at least
one: if the box missed the polytope, the disjoint relatively
open sets D(s,v)<1 would cover a connected box, so one of them
would contain the whole box. The residual has degree two by
linearity, and the unit-ring cut argument applies.

An eight-vertex feasible point at b=5/4 and port masses at
most 1 has four nonempty intervals, but together they force
(1,1,0,0), an even pattern. Thus it refutes this Hamilton
carve method even without a local interval infeasibility.
An exact nine-state Eulerian law for the same point has
coordinate ratio at most 20/19, so the example is not a
counterexample to any 4/3 rounding guarantee.
