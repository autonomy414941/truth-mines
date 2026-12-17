# Independent square-bundle choices, including colliding marks

Consider a ring of q>=3 factor cycles. A deterministic bundle
selects one internal marked edge at each of its two factors,
and connects their endpoint pairs by a two-edge matching
(each seam has mass 1/2). On a factor the deficit h_e is
one half times the number of neighboring bundles selecting e.
Thus a normal factor has two x=1/2 marks; a collision factor
has one x=0 mark, leaving a path of x=1. Other internal edges
have x=1. Any marks sharing a vertex can be separated by
inserting a compulsory zero-length gap, then contracting it;
all positive unmarked gap lengths can be arbitrary.

There are seam wiring bits c_i. A port choice traverses a
normal factor without switching its rail, and traverses a
collision path with a switch, unless its two seam occurrences
choose the same endpoint. Let r be the number of normal
factors, p the parity of all cable bits plus the number of
collision factors, and use two modes with probabilities 2/3
and 1/3.

**One seam per bundle (2/3).** Start at a uniform rail, selecting
the unique seam from each current output. Ordinary normal
factors have no switch: the parity arc containing the two
marks is once, and the other high path is doubled except for
one omitted edge. A designated switched normal factor
instead has parity arcs with one mark each; choose one
fairly to be even, omit its mark, and double its high path.
Ordinary collision factors use the whole path once, while a
designated wrong-side collision (uncrossed ports) is doubled.
Use the following designations.
* r>=2: switch a uniformly sampled normal factor if p=1;
  if p=0 switch two uniformly sampled distinct normal factors.
* r=1: switch its normal factor iff p=1.
* r=0: if p=1 choose a wrong-side collision according to the
  joint rule below; otherwise make no exceptions.

**Remove one bundle (1/3).** Delete that bundle and keep both
seams of every other bundle. On each normal factor use both
high paths and, if it is an endpoint of the remaining chain,
its mark at the missing bundle. On each collision factor use
its high path once at a chain endpoint and twice otherwise.
The two rails are joined at both ends, and each internal
collision path also joins its two ports. This is connected
Eulerian. Choose the removed bundle uniformly ordinarily.
If r=1,p=0 choose a bundle between two collision factors;
such a bundle exists since q>=3. If r=0,p=1 sample a
uniform bundle, then couple the other mode's wrong-side
collision to one of its endpoints, uniformly.

In the first mode the prescribed switches make the seam
choices close with even total phase. The two complementary
starting rails show each seam has probability 1/2. The
second mode uses a seam at most once, giving at most 2/3
overall. A normal high edge is in the even path in half the
first-mode states, and in the second mode is always used once,
so it uses at most (2/3)(3/2)+(1/3)=4/3. If r>=2, a given
normal factor is switched with probability at least 1/r,
so each of its marks uses at most
  (2/3)(1-1/(2r))+(1/3)(1/q)<=2/3.
For r=1,p=0 its two marks never occur in the removed-bundle
mode; for r=1,p=1 they use 1/2 in the first mode and at most
one in the second. An ordinary collision path costs one in
the first mode and at most two in the second. If r=0,p=1,
the extra copy of its path in the first mode occurs with
probability 1/q, matched by a reduction of one copy in the
second mode with probability 2/q. Its overall cap is 4/3.

One may now mix arbitrary deterministic local square-bundle
templates independently, with the choice at each bundle
sampling two internal adjacent endpoint pairs and one seam
matching. The edgewise mean is the specified real x when
the local template mixture accounts for the seam x and both
mark deficit distributions. Prior proofs for square points
and half-integral cycle cuts are close; this is presented as
a direct construction that removes the need to synchronize
neighboring choices, rather than a novelty claim about all
these approximation ratios. Bundles admitting only longer
local alternating circuits are not handled.
