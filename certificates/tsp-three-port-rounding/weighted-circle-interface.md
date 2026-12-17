# Capacity of a connected cycle parity interface

Let a simple cycle C have prescribed odd incidence set T (even
cardinality) supplied by external edges at its vertices, and require
the internal multiset to connect all its vertices. Give its edges
arbitrary nonnegative coordinate caps u_e. The set of odd internal
edges has exactly two possibilities A and C\A, since the kernel of
the cycle incidence matrix over F2 is spanned by the whole cycle.
Every positive multiplicity may be reduced to one or two according
to its parity; this preserves connectivity and improves usage.
Consequently a state consists of its odd set and either omits one
edge on the complementary even side, or omits none. Two omissions
disconnect the cycle. This normal form is exact for internal
connectivity, not for arbitrary globally connected completions.

For a fixed boundary T, choose probability lambda of odd set A.
The expected pre-omission multiplicity equals 2-lambda on A and
1+lambda on its complement B. The two sides of omission capacity
are independent. The caps are feasible iff
  sum_{e in A} max(0,2-lambda-u_e) <= 2(1-lambda),
  sum_{e in B} max(0,1+lambda-u_e) <= 2 lambda
for some lambda in [0,1]. Necessity counts expected omitted edges;
sufficiency allocates each minimum omission to its corresponding
mode (with residual capacity as the no-omission outcome). This
includes empty sides without imposing a phantom representative.

More generally, let a distribution of boundary states be fixed,
and choose a probability split between the complementary parity
orientations in each boundary state. Index the resulting modes by
s, of masses w_s and candidate omission sets D_s. Put
  d_e = max(0, 1 + sum_{s:e in D_s} w_s - u_e)/2.
Such a split realizes all caps iff, for every set F of cycle edges,
  sum_{e in F} d_e <= sum_{s : D_s intersects F} w_s.
Indeed send the demand d_e from its edge node to candidate modes,
each mode of capacity w_s, and apply the max-flow/min-cut theorem.
Unused mode mass omits nothing. This exact criterion concerns one
cycle's caps for a prescribed boundary law; selecting and matching
the boundary laws and retaining quotient connectivity is a separate
global issue.

At u_e=4/3 for every edge, and a=|A|, b=|B| at least 3, the
inequalities reduce to lambda bounds with nonempty intersection iff
  (a-4)(b-4) <= 4.
Equivalently use a uniformly omitted edge in each doubled side and
choose lambda with (1-lambda)(1-2/a)<=1/3,
lambda(1-2/b)<=1/3. If one class contains at most two edges, make that
class the even side and omit uniformly there if nonempty. Hence k<=12
works for every boundary parity, while k=13 and classes 6,7 fails.
This is an obstruction to an internally connected fixed-boundary
cycle rule, not to global Eulerian rounding. In particular it neither
assumes a Held--Karp point with unit internal weights and nonzero
seams exists, nor asserts a metric gap counterexample.
