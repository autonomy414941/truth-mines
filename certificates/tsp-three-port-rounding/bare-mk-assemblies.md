# Fully bare assemblies of Moebius--Kantor pieces

For every finite connected simple cubic core, use one copy of the
Moebius--Kantor graph per core vertex. Choose an arbitrary triple
of cap vertices at pairwise distance at least three in each piece,
and biject its caps with its incident core edges in any way. On
each seam sew the three stubs by any bijection preserving the
bipartition of the pieces. These hypotheses imply an everywhere
8/9 tour cover for the assembled support. The proof supplies the
global edge-colour compatibility hypothesis of the [subcubic
assembly theorem](cubic-subcubic-skeleton.md) without adding any intermediate pieces.

## Tree and path complement

Every connected cubic graph has a spanning tree T whose edge
complement is a union of paths and isolated vertices. Start with
any spanning tree. Vertices on any complementary cycle are tree
leaves, because they have degree two in the complement. Replace
one cycle vertex's tree edge by its edge to a cycle neighbour.
This is a new tree (it changes only the parent edge of a leaf).
The removed tree edge attaches the opened complementary path to
a different complementary component: its other endpoint is not
a tree leaf because a tree of order greater than two has no pair
of adjacent leaves; hence that endpoint had complementary degree
at most one. Thus no new complementary cycle appears. Repeat.

## Local palette data and sign consistency

There are exactly 120 proper labelled three-edge-colourings of
Moebius--Kantor. For each of its 16 separated cap triples, each of
the four relative sign profiles is possible.

At an endpoint of a nontrivial complementary path, reserve the
unique non-tree port. In two of the three possible roles for that
port, at least three sign profiles allow a reservation of at least
two rotations at the port while fixing the exact relative
permutation of the other ports. In the remaining role, precisely
two sign profiles allow this, and the prescribed relation between
their signs is on the pair of tree ports, not on the reserved one.

At an interior vertex of a complementary path, the tree port is
the anchor. Exactly two sign profiles have a joint rotation table with full projections
for the two path ports that meets every 2-by-2 box, after expressing
both port permutations relative to the anchor. Their sign equation
is on the pair of path ports, not on the anchor. These are exact
local checks of the full colouring enumeration.

Choose seam-end signs to respect the sewing and the above
restrictions. Every size-two sign profile restricts one pair of
tokens. At path endpoints a fixed pair uses two tree edges; at
path interiors a fixed pair uses two complementary edges. Fixed
pair cycles are impossible: they would give a closed
nonbacktracking walk entirely in the tree or entirely in the
complementary paths. Three-profile vertices impose a not-all-equal
constraint, discharged by choosing one pair. There is one Boolean token per core edge, with a known literal
negation at either endpoint depending on the sewing sign. Make an
auxiliary edge joining the two tokens of each fixed or chosen
pair. It has degree at most two, since each token can participate
only at its two endpoints. If a cycle contains a chosen pair,
replace that pair with one joining one old token to the third
token of the same branch. This literal inequality still implies
the not-all-equal condition. The third token had degree at most
one, because it was unused at this branch, and was outside the
cycle. The replacement opens the cycle without creating another.
Repeat; no cycle consisting entirely of fixed pairs can remain
by the tree and path argument. Assign the token parities by
propagating along the remaining paths. Thus signs can be chosen
for any sewing.

## Recovering the rotations

For each path endpoint choose a fixed exact relative permutation
of the two tree ports admitting its promised two rotations on
the reserved port. At a path interior the anchor is the sole
tree port, so prescribing its frame entails no restriction on
the relative two-port table. Choose representatives elsewhere and
propagate exact frames along T by renaming colors within the
already chosen sign. This fixes the tree seams.

Now solve each complementary path independently. At the first
endpoint there are at least two possible outgoing rotations.
Sewing sends this set bijectively to allowed incoming rotations
at the next vertex. Feeding at least two into a table meeting
every 2-by-2 box leaves at least two reachable outgoing rotations:
if there were at most one, the omitted two outgoing values
would make an empty box with any two allowed incoming values.
At the last endpoint two reachable values meet its two-element
reservation. Backtrack the path choices. Such choices change no
tree seam. All required colours are therefore compatible.

This works for arbitrary-size fully bare cubic cores within the
stated piece family. It does not say arbitrary cubic bipartite
graphs decompose into these pieces and does not handle nonuniform
Held--Karp vectors.


## Reproducibility and scope

The accompanying checker enumerates the exact local colourings
and tests every separated triple, all path anchors, and all
reserved endpoint ports. It also independently joins local
colour palettes for all 46,656 seam permutations of one fixed
bipartition-compatible cap assignment on K4. The finite K4 test
does not replace the proof on general cores. The [uniform-cover
problem of Haddadan, Newman, and Ravi](https://arxiv.org/abs/1707.05387v4)
concerns arbitrary 3-edge-connected cubic graphs; this result gives
the conjectured bound only for the assembled supports stated here.
