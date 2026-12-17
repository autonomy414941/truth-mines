# Zero-fragment transition splicing at winding three and four

Suppose the factor quotient is connected, has even-degree hubs with
individually contiguous groups of k distinct marks, and all its
pure chains have common uniform winding k in {3,4}. Fix one of the
two adjacent transition matchings at each hub, calling it M1, such
that the M1 circuit partition has one circuit. Use the complementary
matchings M0 to replace each hub's grouped intervals by artificial
two-group factors, with one virtual closing edge each. There is no
restriction on the number of artificial rings or on their incidences.

At a grouped artificial factor use oppositely nested matched ranks
and cross the two endpoint chords at each rank. Exclude the k pairs
of labels of the same rank. For each of the 2k(k-1) remaining pairs,
use two singleton modes and a pair mode, equally weighted. For ranks
i<j, the singleton even arcs are outside and inside the nested
chords, and the pair even region is between them. Omit the unique
rank-i mark in the outside region and the unique rank-j mark in the
middle. Over the four combinations this charges both marks of each
rank twice. Both omissions occur when the virtual gap is odd,
so the virtual deletion causes no damage in doubled singleton mode.
The usual coordinate count is exact: each edge is odd twice per
triple before omissions, and each mark receives 2(k-1) omissions.
The singleton labels are uniform; allowed unordered pairs are uniform
on the complement of the native matching of label pairs.

For any intermediate factor, choose any noncrossing bijection of
the two mark sets. Fix its all-crossing endpoint convention and
allow at most one rank to flip relative to that convention.
There are finitely many local factor types at a fixed k, since
subdivision of unmarked gaps is immaterial. The independent checker
covers every noncrossing midpoint matching in cyclic order, every
perfect matching of forbidden pairs of its 2k boundary labels, and
the no-flip and every one-flip permutations. For each allowed pair,
it forms exact parity arcs or fixed crossing corrections. For each
mark the integer flow allocates the residual demand 2k-2 minus its
crossing credits to admissible even omission slots, with at most
one omission per slot. The checker tests exactly 300 cases at
winding 3 and 7,350 at winding 4, recomputes every expected coordinate
and boundary parity, and checks the grouped zero-fragment corner.
The excluded-pair matching is mapped across each factor by the
same chosen singleton permutation as the pair labels. Thus
arbitrary forbidden matchings can be propagated without loss,
within these two certified windings.

The restriction to one flip does not prevent eventual arbitrary
endpoint permutations. Normalize away the fixed endpoint maps
and cable bijections as in the all-winding continuation. In two
consecutive layers, the union of the two available sets of mark
transpositions is the alternating 2k-cycle from the winding seam.
The two-layer product contains the identity and every individual
transposition on that cycle. Adjacent swaps on a spanning path
write any permutation in at most L=(2k)(2k-1)/2 steps. For any
reachable set R of size r in S_(2k), let d be its expansion by
the next two layers. The telescoping and averaging argument gives
d >= r(1-r/(2k)!)/L, independently of the wiring. Each sufficiently
long half-chain therefore reaches over half the group. The same
argument from the other end, using inverse maps, reaches over
half; intersecting the sets gives any prescribed full permutation.
In particular the label maps can be chosen to transport the
native forbidden matching to the next artificial factor's native
matching. For each sample both physical pair and singleton
states agree across every seam. All completions can consequently
be sampled with their correct conditional laws.

Finally synchronize the canonical hub sample (or just its modes
and virtual multiplicity under compatible label transport).
In doubled singleton mode every virtual factor remains connected
after deletion, so all artificial ring cores are joined by the
original connectors. Otherwise the once-used singleton follows
the M1 Euler circuit even if all intervals split, and the pair
case retains the core connected to both neighboring chains and
any residual piece connects to one of those chains. Restore the
original connectors with the deleted virtual multiplicity. The
result has even degree, is connected and spanning, and preserves
each marginal. This removes the ring-incidence and safety-sum
constraints at windings 3 and 4, but not the hypothesis of a
single M1 circuit. It does not extend the finite local certificate
to higher windings or to arbitrary weights.
