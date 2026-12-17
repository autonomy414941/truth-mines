# Six-state phase closure at winding three

Suppose every bundle of the factor ring has winding three,
with six seams of mass 1/6. The three marks at each bundle
side are distinct, and a factor's two groups of three marks
are disjoint. The following certifies coordinate 4/3 without
any distinguished reset or mixed closing bundle.

There are three cyclic words on the factor's marks, up to
reflection, rotation and the two side names. For each word
there is a local connected law whose singleton permutation
takes input mark i to output mark 2-i, with independent
arbitrary endpoint flips at the three marks. In the pair
mode it takes the induced two-element-subset permutation.
The singleton labels each have unconditional mass 1/9,
the 15 pairs each have mass 1/45. A checker verifies all
24 laws at cap 4/3 on high gaps and 10/9 on marked edges,
and forces all unmarked gaps to occur.

Treat the input/output paired marks under this fixed
singleton reversal as one shared mark name per factor.
Across each winding-three bundle the mark incidence graph
is a six-cycle, equivalently K_3,3 minus a perfect matching.
Each allowed ordered pair of marks has one seam. Relabel
successive factors so the forbidden matching in the open
chain is equality. On closing the chain there remains a
mark permutation twist pi; equivalently extend the open
chain periodically, relabeling the next copy's states by
pi (or its inverse depending on cut convention).

Use state (a,b), a!=b, for the previous and current marks.
At current mark b its two possible predecessors and two
possible successors each carry their own port. The three
independent endpoint flips pick a permutation between those
predecessors and successors. Thus each step is (a,b)->(b,c),
where independently for each b it either chooses c=a or
the third mark. The corresponding eight permutations act
on six states. Their exact products of lengths four and five
include every target (a,b)->(pi(a),pi(b)); length two
includes the identity. Hence all q>=4 close. Once singleton
labels close, any common pair of initial labels closes
under their induced maps. Sampling the prescribed singleton
and pair modes gives the local laws exactly, and all factors
and all bundles are connected in the quotient tour.

For q=3, the same products permit identity and all
transpositions, but not the two three-cycles. If one factor
is not grouped, its cyclic word additionally admits, with
all eight endpoint flips, the mark permutation (1,2,0).
Relative to reversal this changes the forbidden-matching
twist by a transposition, possibly conjugated by gauge
labels, so a three-cycle becomes a transposition.

If all three factors are grouped, a separate verified
repair uses one factor whose singleton permutation need not
preserve marks. For any fixed forbidden permutation pi, a
canonical port matching is obtained by ordering the two
available destination marks at each source, and similarly
the available source marks at each destination. Every actual
port matching differs from this representative by arbitrary
within-mark flips at its two ends. Those flips are absorbed
by the two ordinary factors, which each already allow all
endpoint flips with their fixed mark reversal. At the repair
factor retain its two flip masks. The remaining finite
possibilities are 6^3 forbidden matchings and 8^2 flip-mask
pairs, totaling 13,824. The independent checker verifies
closure for every such normalized wiring using 95 exact
local repair laws and the two regular reflection laws.
It independently checks all repair laws' internal caps,
connectivity, and induced pair distributions. Therefore
the three-factor case also closes for every wiring.

## Mixing winding two and winding three with long same-type runs

The two cyclic mark words of a mixed factor (two marks on
one side and three on the other) admit local connected
4/3 laws with exactly the SAME joint law of their two
boundary subsets in both singleton and pair mode. The
exact certificate uses 93 states across the two words,
and checks both marginal types and identical joint weights.
A cyclic rotation or reversal of a word merely relabels
the actual ports relative to these abstract gate labels.

A pure winding-three run of at least five factors can
implement ANY bijection between its abstract incoming and
outgoing six singleton labels: the eight normalized steps
above have all 720 products at length five, and further
multiplication preserves that property. Its pair map is
induced by the singleton map. Any actual endpoint label
conversion is just a permutation, so arbitrary end labels
are covered.

A pure winding-two run of at least three factors likewise
implements any of the 24 singleton permutations, with
induced pair map and no net complement. In two-bit
coordinates its possible linear steps S and R have all
six invertible products by length three. The last two
recurrence constants adjust the two terminal mark bits
independently, yielding all affine maps on four points
(which are all permutations). To choose even complement
parity, if needed change an intermediate mark origin
while fixing the two initial and two final mark
coordinates. There is an intermediate bit at length at
least three, and flipping its origin toggles a neighboring
factor's endpoint flip. Thus one can ensure not all factors
are forced reverse permutations. Any nonreverse site is
flexible for cancelling a single complementary subset map.

Now suppose each maximal same-type run of bundles contains
at least four winding-two bundles or six winding-three
bundles, respectively. Each pure run then has enough
pure factors. At all mixed factors use the same shared
sample from the common gate distribution. Across each pure
run choose the map that identifies its two canonical
endpoint labels; in the pair mode it identifies their
two-element subsets as well. This closes the entire ring
and preserves each local law. Seam marginals are uniform
in both modes, and all internally connected factors are
joined by nonempty bundles. Hence the same 4/3 cap holds
for mixed winding-two and winding-three rings with these
run lengths, assuming no repeated marks. Shorter runs or
arbitrary mixtures need further work.
