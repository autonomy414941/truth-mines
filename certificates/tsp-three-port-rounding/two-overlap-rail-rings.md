# Up to two shared-edge seams in binary three-rail rings

The four-thirds conclusion of [binary-three-rail-rings.md](binary-three-rail-rings.md)
also holds with two (not just one) binary seams whose choices share an edge.
The following length reduction is valid even with more such seams; the
finite conclusion here does not extend beyond two.

At a vertex of the seam-probability polytope, temporarily fix all probabilities
of overlapping seams. For each binary word w at disjoint seams, all traces
with that word require d_w >= f_w, where d_w is its L1 distance and f_w is
the largest required residual after subtracting the overlapping-seam losses
(or zero if no positive requirement). Thus 0<=f_w<=1. Let w0 be a nearest
word, y_i its coordinate deviations in [0,1/2], and Y their sum. If Y>1,
every trace is strict, so the vertex would have to be a cube vertex, which
would contradict Y>1. For 0<Y<=1, keep Y and the overlapping probabilities
fixed and vary the y_i in that same half-cube. Only nearest-word and
neighbor constraints can matter; the remaining distances are at least one.
The nearest constraint depends only on Y and each neighbor gives
y_i<=min(1/2,(Y+1-f_neighbor)/2), an upper bound at least Y/2. If more
than two y_i are positive, at most one can be at such an upper bound:
two would exhaust Y. Therefore two positive coordinates could move
oppositely while staying inside bounds, a contradiction. Y=0 is immediate.
There are at most two nonpure disjoint seams at any vertex.

A vertex with both overlapping seams nonpure would, after fixing all
pure coordinates and absorbing their matchings, give an all-nonpure
vertex of one of the following cyclic orders:
OO, OOD, OODD, ODOD, where O is overlap and D is disjoint. Gauge the
labels consistently along the base matchings: the first choice is the
identity at every seam except that the final one has a closing permutation
G. Relative to the first choice the second is a transposition at O, either
3-cycle at D. The verifier enumerates each such sequence and all six G.
For each it constructs the full trace inequalities by enumerating all
layer-label sequences, plus box constraints, then enumerates every
full-rank active system. All determinants are integer valued (the largest
order is four and entries are -1, 0, 1), and Cramer's rule suffices to check
exact feasibility and deduplicate half-coordinate vertices. Under these
definitions there are 594 configurations and 5,976 vertices in total
(duplicates counted only across configurations). None has all coordinates
strictly between zero and one. Therefore two overlapping seams cannot
both survive at an original vertex. Apply the one-overlap law there and
use convexity to round arbitrary real feasible points.

This result localizes the length obstruction to the number of overlapping
seams; for three or more, the analogous all-nonpure claim fails already
for the three distinct half-transpositions. No general four-thirds bound
for arbitrary metric inputs is claimed.
