# Internal third ports in braided path blocks

Use the word and notation in [braided-paths.md](braided-paths.md),
with k chords. Index its gaps before insertion of ports by the position
of their left endpoint, starting from zero at a1 and ending at
2k-1 for the closing gap. As before, the left and right padding ports
have types 0 or 1 according to which of the two gaps in their respective
leaf arcs they occupy. Insert the third port in a different, internal
gap g. There are robust three-state laws for all k>=6 in these ranges:

| Left/right padding types | Interior gaps g |
| --- | --- |
| 0/0 and 1/1 | 2 through 2k-4 |
| 0/1 | 2 through 2k-5 |
| 1/0 | 3 through 2k-4 |

In particular all four padding combinations allow g=3 through 2k-5.
These statements do not cover the outermost internal gaps excluded
by the displayed ranges.

Feasibility follows from the same two-Hamilton-cycle decomposition
after contracting the prescribed pairs. A port subdivision cannot
decrease the boundary of a proper union of pairs. The three ports
are in distinct gaps here, so the union of all pairs has six
outgoing half edges. None of these layouts has a single-slot ear.

## Both ends can grow

Use the right-end transfer from the closing-gap proof, with R now
the first left endpoint a1 instead of a third port. The proof of the
fragment table depends only on retaining R and its outer half-edge
load, not on R being a port. Read the cycle in reverse to use the
same right-end transfer at the left, exchanging a_i with b_(k+1-i)
and swapping the first two state labels. On the reflected left,
the exterior endpoint R is b_k. The right and left transfer windows
have no common half edges except the closing edge b_k--a1 when k>=6.
Growing one window keeps the statewise load of that edge, merely
moving the terminal at that end. The opposite transfer profile is
therefore unchanged.

For mixed padding types the type-0 window needs an alternating
two-profile version, given here in the same edge orders as the type-0
table in the closing-gap proof:

    old     new
    011     011011
    110     101101
    101     110112

    101     110112
    110     101101
    011     011011

Each table sends the displayed old profile to the other one on its
new tail. The shared closing-edge loads (1,0,1) are fixed in both
phases. The type-1 window uses a fixed table; its variant obtained
by exchanging the two odd-port-designation rows is also fixed.
After reflecting the left profile, the seed chooses matching
state-by-state closing loads. For equal padding types the fixed
tables alone suffice. The exact verifier checks every used row
for parity, connection preservation, new slot attachment and edge
budgets, including the two-profile transition.

## Seeds and coverage

The verifier gives 26 explicit 15-city seeds with k=6: seven interior
gaps each for equal padding types, and six each for mixed padding.
Each seed has three connected spanning states with the required odd
vertices and both tail profiles. Growing to the right leaves the
numerical gap g unchanged; growing to the left shifts it by two,
since two old-word positions are inserted before it. Hence after
k-6 additions, the initial gap interval is translated by each even
shift from zero through 2(k-6). Those translated intervals overlap
and yield exactly the ranges claimed. The printed seed checks plus
the finite invariant tables are an unbounded induction, not an
extrapolation from the additional finite bidirectional replays.

## Completing all port placements on this word

The near-left gaps 0, 1, 2 require only the right transfer; reflection
gives the three near-right gaps. The verifier contains sixteen
three-chord seeds: every choice of the left and right padding gaps
and each of the three near-left gaps, including both orders when two
ports share a gap. The right profile is fixed or two-periodic, and
growing it leaves the near-left gap and port order unchanged. Together
with the central intervals above, this covers every third-port gap
when both leaf arcs contain a port. For shorter chains one may also
use the already proved seven-, nine-, eleven- and thirteen-slot results.

If the short arc of an end chord contains no port, delete its two
endpoints and preserve the intervening internal slot. This is the
reverse of [internal-slot insertion](interior-insertion.md).
The reduced cut rule follows by lifting a union-of-pairs cut with
the deleted pair on the side of the intervening slot, leaving its
capacity unchanged. Removing an end chord of this specific word
leaves the same word with one fewer chord. Repeat until both short
leaf arcs contain ports or the remaining block is one of the small
proved cases (a single chord, when feasible, is noncrossing).
The insertion theorem lifts the final law back. Hence **every
feasible placement of three ports on the standard braided path
word** has a robust four-thirds law at any length. This does not
identify that word with all chord diagrams whose intersection graph
is a path.
