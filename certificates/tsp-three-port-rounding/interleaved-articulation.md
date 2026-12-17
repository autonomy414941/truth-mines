# Re-pairing an interleaved articulation

At a common factor of r rings, assume the two mark groups from
each ring are contiguous individually, but not necessarily
adjacent to each other. There are 2r groups in cyclic order.
Let A be the fixed perfect matching of groups induced by the
r exterior ring chains. Let M0,M1 be the two alternating
perfect matchings of consecutive groups around the factor.
Assume both A union M0 and A union M1 form a single alternating
cycle on all 2r groups. For r=2 with order A1 B1 A2 B2 this
holds; it also holds for r=3 with order ABCABC. All marks
are distinct, each winding is k>=3, and the pure exterior
chains are long enough to transport any desired singleton
label permutation and its induced pair map. Then there is
a coordinatewise 4/3 rounding of the original graph.

Use M0 to partition the factor into r consecutive two-group
paths. Along the original factor, these cuts remove precisely
the r unmarked connectors between the M0 pairs. Put in r
virtual closing edges instead, one per path. The exterior
chains under A and the artificial two-group factors under
M0 now form a single ordinary factor ring. Each artificial
factor has two grouped k-mark blocks. Its first and second
groups use canonical oriented labels; use the SAME local
Hall law and the SAME sampled local completion at all of
these factors. The law is invariant under subdivision of
unmarked paths, so the physical lengths can differ. Because
the singleton relation is a fixed permutation and the pair
relation induced, each chain can be assigned the appropriate
bijection between its two canonical boundary group labels
(identity or that permutation or inverse). This is exactly
the usual pure chain transfer problem. The sampled local law
has uniform label subsets in each shared mode, so each
exterior chain retains its own marginal law, and its
conditional completion connects all its vertices. In
particular the r virtual closing gaps have the same
multiplicity, and any even-mode separated fragments are
oriented identically at all artificial factors.

Delete the virtual gaps and put back every real connector
with that common multiplicity. Prove connectivity in three
cases, understanding each connected exterior chain as a
separate node for this check.

1. **Singleton, virtual edge odd.** If an artificial factor
   is split by deletion, its two path pieces each carry one
   seam endpoint, and in its two-group interval the first
   boundary endpoint is with the first group, the last
   with the last. This is because the removed virtual edge
   was odd, while the other omitted edge (if any) was even
   between the two seam endpoints. In the worst case all
   factors split this way; the exterior chains and restored
   connectors then constitute A union M1, which is connected.
   Any nonsplit local factor only adds connections.
2. **Singleton, virtual edge even.** A split factor contains
   a core with both exterior seam endpoints and one virtual
   boundary endpoint, plus one detached fragment on its
   other virtual endpoint. The connected exterior chains
   join all cores according to A union M0. If local factors
   split, all their fragments are on the SAME side of their
   two-group oriented intervals by the shared local state.
   The real connectors join the last side of each interval
   to the first side of the next, so every fragment attaches
   to a core. If there was no split, all factors are
   already connected by the exterior chains.
3. **Pair mode.** The two group-boundary gaps have the same
   parity in pair mode and opposite parities in singleton
   mode, and each has mean use 4/3; hence both are odd in
   pair mode. A split after virtual deletion has one or
   three exterior seam incidences in its two pieces.
   The piece with three reaches BOTH exterior chains, and
   the piece with one still attaches to its chain.
   Thus the cores connect by A union M0 in all cases, and
   all pieces attach even before restoring the connectors.

Parity is restored because actual and deleted virtual
multiplicities coincide at each cut endpoint. Each real
connector has average usage 4/3; the other original
marginals are unchanged. The checker exercises every
compatible arm matching for r=2 through 5 with exact local
Hall states and abstract connected arms. The theorem does
not require the safety sum used for the contiguous-interval
cactus splice; it instead requires the two alternating
cycles and a compatible shared state. Neither applies to
an arbitrary ordering of many ring groups.

For r=2 the same reasoning works with two different uniform
windings for the two arms whenever the grouped mixed
factor law is available (e.g. both windings between three
and four from the local tables). The two artificial factors
then still have identical grouped mark profiles. Select
one shared joint boundary subset state and let each arm
transport its same labels from one factor to the other;
the above connectivity and parity argument is unchanged.

## Several artificial cycles

The condition that A union M0 be one cycle can be relaxed at
one common factor. Suppose A union M0 has c alternating
components, A union M1 is still a single cycle, and all arms
have common winding k>=3. It suffices that
  c(3k-2)/(k(2k-1)) <= 1.
Use the safe grouped law in the preceding cactus-splice result.
Inside each artificial ring share a single local state across
its artificial factors (thus their fragment side is identical).
Its regular exterior chains can transport any required labels
as before. Across artificial rings share the common singleton
or pair mode, and in singleton mode also share the virtual gap
multiplicity. In the twice-used mode anti-couple the unsafe
flags of the artificial rings so at most one is unsafe. The
sum bound ensures that such coupling preserves every ring's
margin. Importantly, it is ring-level safety here: all virtual
factors of a given artificial ring have the same local
topology, so either all are safe or all are unsafe.

In the singleton once-used case the connectivity proof with
one side per group uses A union M1 directly, irrespective
of the component count of A union M0. In the pair case
each artificial factor has a core touching both its adjacent
chains, and any fragment touches a chain of its own
artificial ring; therefore the real connectors attach to
these already connected components. Their cyclic placement
around the original common factor makes the entire graph
connected.

In the singleton twice-used case all safe factors remain
internally connected on virtual deletion. If there is an
unsafe artificial ring, its core remains connected through
its exterior chains. Each of its disconnected fragments
lies on the same side of its two-group interval. Following
the physical cyclic order of artificial factors, each
maximal interval of safe factors between two appearances
of that unsafe ring has a core connection to it at one
of its two ends, and all connectors inside the safe
interval remain core connections. A fragment of an unsafe
factor connects to a core, not another fragment (all
fragments lie on the same side). Thus every core and
fragment lies in the same component. Multiplicity and
parity accounting is as before.

This single-junction theorem includes a contiguous star
(M0 gives one artificial cycle per original ring) and
some fully interleaved group orders with c=1. The
independent topology replay uses all 442 compatible
matchings of 2r groups for r=2..5 and 8,413 combinations
of local abstract states. Arbitrarily many differently
interleaved junctions in one cactus need a further
global composition argument.

## Several interleaved junctions in the same cactus

Suppose the original ring--junction incidence graph is a tree.
Each junction has any cyclic order of the incident mark groups,
with each group itself contiguous on that factor. The winding k
is common to all exterior segments, marks are distinct (split a
shared endpoint by a compulsory zero-length gap if necessary),
and every pure segment between successive artificial factors has
enough factors for arbitrary singleton-permutation and induced
pair transport. At each junction choose its two adjacent
matchings M0,M1 as before and let A pair the two groups of each
original incident ring. Assume A union M1 is one cycle at every
junction, and that the number c of cycles of A union M0 at that
junction satisfies the same c(3k-2)/(k(2k-1)) <= 1 bound.

Apply all M0 rewires simultaneously. Every resulting factor lies
on an artificial ring. A useful point is that the incidence
graph between these artificial rings and the original junctions
is still a tree, counting at most one incidence when an
artificial ring visits a junction several times. Indeed, remove
one original junction J. Every branch of the original cactus
has exactly two exposed groups at J, belonging to one original
ring. Regardless of regrouping at other junctions, all
remaining transition degrees are two, so each branch must
have one path joining those two exposed groups (and can have
additional closed components). The induced return matching at
J is therefore still A. Each artificial ring visiting J
contains a disjoint union of these branch paths; distinct
visiting artificial rings use disjoint branches. Another
junction lies wholly within a single branch. Thus different
artificial-ring neighbors of J cannot be connected in the new
incidence graph with J removed. This graph is connected, since
the original graph is connected and the transitions only split
at these junctions. It has no cycle, since a cycle would
contradict the preceding separation at one of its junctions.

Every artificial ring uses a shared grouped local Hall state
at all its artificial factors, including those at several
different junctions. This is possible because all have the
same mark profile and the exterior segments transport any
specified bijection of singleton labels and its induced pair
map. Number the two sides of every artificial factor in the
original forward order of its interval, irrespective of the
traversal direction. A segment's desired map is then identity,
the fixed local map, or its inverse, as dictated by those
side choices. Sharing a sample leaves every factor with its
own correct marginal and makes the virtual-gap multiplicity
and fragment side the same across its artificial ring.

Couple these full artificial-ring states along the new
incidence tree, with shared singleton/pair mode, shared
virtual multiplicity, and at most one unsafe artificial
ring at each twice-used junction. In the twice-used mode,
the required exclusive flag distribution exists by the
junction bound. It can be conditioned on the parent ring's
flag, and then every child state sampled conditionally
while preserving its original marginal. For singly-used
virtual gaps simply use the conditional full ring laws.
Now restore all junctions as follows.

* **Twice-used.** Each artificial ring keeps its connected
  original-seam core and possibly same-side local fragments
  at some junctions. At each junction all its adjacent cores
  and fragments join, by the preceding single-junction
  argument with at most one unsafe ring. Since the
  artificial incidence graph is connected, this joins all
  cores and fragments across all junctions.
* **Singly-used, pair mode.** Each affected factor has a
  component with contacts to both exterior chains, and any
  other component has a contact to one of them. Thus each
  artificial ring stays connected through its exterior
  chains and all the other components attach. The restored
  cyclic connectors at each junction connect its incident
  rings, independent of the internal grouping.
* **Singly-used, singleton mode.** Split every artificial
  factor in the worst case into a first-group piece with
  its first endpoint and a last-group piece with its last
  endpoint. This routes through the original branches
  according to M1. It gives just one circuit globally:
  start with the original ring routes; processing any
  junction merges its incident branch circuits into one,
  since before processing that junction its different
  original branches remain separated there and its
  previous rewires were wholly within branches. Local
  A union M1 is one alternating cycle. The cactus block
  tree accounts for a total of R-1 such mergers when there
  are R original rings. The last circuit is connected.
  Any artificial factor that did not split only adds
  connections to this worst-case picture.

All edges have the same parity and budget accounting as in
the one-junction construction. The proof does not cover a
junction for which neither choice of alternating adjacent
matching M1 gives one cycle with A. For example, the cyclic
group order AABCCB of three incident rings has that issue.
The independent checker tests several block trees with
256 layout instances and 12,286 abstract joint state
assignments, including repeated visits to a junction by
one artificial ring.
