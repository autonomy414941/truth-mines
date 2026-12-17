# Buffered ring modules: arbitrary networks with skew joins

Use the [four-port square-ring theorem](full-four-port-rings.md)
as the local input. A unit attachment edge is a short vertical
arc in a marked adjacent-port square with horizontal x=1/2
and vertical x=1. The marked squares lie in a single balanced,
fixed-permutation segment. Insert one unmarked buffer square
of the same weight type between consecutive marked squares.
Outside this marked/buffer segment keep at least three other
squares; those may have the arbitrary skew, orders and
subdivisions of the ring theorem.

Take any finite connected simple skeleton H and a separate
module per skeleton vertex. Each incident edge of H owns a
distinct marked square and its designated unit edge (the choice
of vertical edge within the marked square is specified below).
Remove the paired designated edges and insert a two-by-two
seam between their endpoint pairs, with weight matrix
[[a,1-a],[1-a,a]], 0<=a<=1 independently for each seam.
This new subtour point admits a 4/3 coordinatewise tour cover.
The topology of H is unrestricted; in particular this is not
a bounded-treewidth ring condition. There is no claim that
arbitrary Held--Karp supports reduce to these modules.

## Synchronized connector modes

Use the same threshold decomposition and odd/even probabilities
2/3 and 1/3 as the four-port ring construction. Marked squares
are always active and nondefective. Buffer squares are always
active and defective. Choose the odd-mode active phase fairly.
All marked squares lie on the same active run with deterministic
relative phases (buffer defects are prescribed), so designate
the vertical edge in each marked square present in one common
lane phase. The designated edges are then simultaneously
present once in half the odd-mode states, and simultaneously
absent in the other half. For each buffer use the vertical
doubled attachment in the odd mode, with the two choices of
short path equiprobable. Elsewhere maintain defect probability
2/3 as in the earlier proof: in a fully active layer the
required parity can always be achieved at this density by
mixing uniformly chosen allowed cardinalities on the at
least three free blocks, and otherwise the active runs do
not close.

In even mode, every designated and buffer square uses both
vertical tracks once. At every buffer add a doubled horizontal
edge chosen fairly. On the rest of the ring, use the standard
even mode, except if that portion has no intrinsic connector,
add one doubled short cross link there to connect the two
tracks. Choose it fairly among the two choices in each of
the at least three free blocks, not among the marked or buffer
squares. The resulting contribution on any such regular
short link is at most 1/9 after mixing, within the previous
edge estimates.

The ON law (probability 2/3) consists of the selected half
of odd mode and all of even mode. In odd ON, delete the
designated vertical edges and, in each marked square, double
the opposite vertical edge. Both horizontal edges were
already present, so this repairs the local severed path
without altering vertex parities. The open module is connected.
In even ON, delete the designated vertical edges as well.
Each deletion cuts one of two tracks. Between consecutive
buffer rungs there is at most one such cut, hence at least
one unbroken track connecting the rungs. The exterior part
connects the tracks either through its prescribed connector
or through its doubled short edge. Its two attachments
around the ends of the marked interval complete the same
connectivity argument. Thus every open module is connected,
regardless of lane permutations. The OFF law, the other
half of odd mode, already has all designated edges absent
and is connected.

The altered loads at marked squares: horizontal edges have
mean 2/3; the non-designated vertical has its previous mean
2/3 plus at most 2/3 from odd ON repair. At buffers,
horizontal load is (2/3)(1/2)+(1/3)(1)=2/3 and vertical
load is (2/3)(3/2)+(1/3)(1)=4/3. The other edge calculations
are the standard odd/even ones; each seam inside a module
still has the original bound. Open-module ports are odd
at the two deletion endpoints in ON and even in OFF.

## Joining modules

Use a common ON/OFF outcome, and independently draw the
conditional local module laws (correlation is not needed).
In ON at each network seam, choose its two-edge matching
with probabilities a and 1-a. Since all open modules are
already connected, every such choice yields a connected
Eulerian global tour. The ON contribution of an inserted
edge e is (2/3)x_e. In OFF choose any spanning tree of H;
at its seams select one edge with probability x_e/2 and
double it. That yields a connected Eulerian tour and adds
at most x_e/3 to each seam edge. Thus new edges obey the
required bound, even with zero entries or entirely fixed
wiring. No nonuniform preference condition on H is required.

For feasibility, suppose a cut splits p modules. At a split
module where t designated edges are cut, the original cut
mass is at least max(2,3t/2): each such edge sits in a distinct
marked square and the square cut uses an additional edge of
weight at least 1/2. Replacing a cut designated edge causes
no seam loss when only one side is split (the new seam cut
has mass one), and costs at most two in total when both sides
split. Charge at most one to each split endpoint pair.
When p>=2, every split module retains at least
max(2,3t/2)-t>=1, yielding a cut of mass at least two. If
p=1 no seam has both pairs split, so its original cut is
retained. If p=0 a nontrivial cut crosses a whole seam of
mass two. Degrees are preserved automatically.

The exact replay uses three six-block modules on a cyclic
network, each with two marked squares and one buffer. Every
seam is fixed and one is crossed relative to the other two.
It checks 222 connected, spanning, even states on 72 vertices
with rational loads and verifies the integer minimum cut
eight at scale four. It also checks connectivity of every
open module before ON sewing. The all-topology claim uses
the closure argument above, not this finite example.
