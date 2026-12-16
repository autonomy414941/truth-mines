# The sharp real multilinear Bohnenblust–Hille constants

Status: open

## Target

Resolve the sharp values in the [Pellegrino–Teixeira Universality
Conjecture](https://arxiv.org/abs/1604.07595), namely
B(R,m)=2^(1−1/m) for every m. Also seek an unrestricted improvement for
[optimization problem 26b](https://teorth.github.io/optimizationproblems/constants/26b.html).
Here each monomial uses exactly one sign in each of m disjoint groups
of variables. This differs essentially from 26a.

## Starting point and strategy

By reading the sources, the known lower bound for the supremum is 2,
and the listed improvements concern upper bounds. The Boolean lower
bound in [#689](https://github.com/tomato414941/truth-mines/pull/689)
relies on common vertices in adjacent groups. Simply identifying such
variables would destroy multilinearity in the required disjoint groups.

Seek a new disjoint group construction, or a proof using sharp
vector-valued inequalities. First test dimension-m codes of disjoint
events, each fixing one private selector per group with no two events
using the same list of selectors. This could create ternary forms on
which to iterate a four-copy selector. Track both the proposed sharp
bound and the uniform value, and seek an unrestricted result.

## Branch / PR

None.

## Disjoint selector attempt

In each group i there are independent pairs indexed by j. Test either
equality or inequality of the two signs in pair j via their half sum
or half difference. A codeword consists of one label bit bᵢ and one
pair index uᵢ per group. Multiply these m tests and sum the resulting
products over M codewords. Require pairwise conflicts (some shared
pair with opposite labels) and distinct tuples of pair indices.
These conditions imply a ternary-valued form with M·2^m coefficients
of modulus 2^−m by disjointness in physical and coefficient space.
By argument its ratio is 2·(M/2^m)^((m+1)/(2m)). With only two pairs
available in each group at most half the patterns are possible, since
complementary index tuples cannot conflict.

For arbitrary alphabet size, the bit vectors b are necessarily distinct.
The same is true after independent reversals of labels at any pairs.
Here are two general necessary conditions, by argument.

* Write T=2^m−M for the number of unrepresented bit strings. Sum the
parity signs of the M represented strings after random independent
pair reversals. The absolute value is at most T by cancellation over
all bit strings. The mean square is M since distinct pair-index tuples
give orthogonal characters of the reversals. Hence T²≥M.
* For every subset S of groups, project the index tuples onto S. Let
o(S) count fibers of odd cardinality. The mean square of the analogous
parity sum restricted to S is at least o(S), by grouping equal
characters. By Parseval on the distinct bit strings, summing over S
gives ∑_{S nonempty} o(S) ≤ M T. In particular if the tuples have
minimum Hamming distance h, then T≥∑_{i<h} binom(m,i). Thus codes
with small deficits require many projections with even collisions.

Computation, exploratory SAT. Represent the possible words by label
vectors b, with inclusion bits. For each group create an equivalence
relation for equality of pair indices. Require a conflicting equality
and at least one inequality for each pair of included words. Symmetry
allows the missing zero vector (by the first bound), and a closest
other missing vector with its ones first. A cardinality counter bounds
the number missing. The solver returned unsatisfiable at m=3,M≥5
and m=4,M≥9, with no external certificate audit. These half-size bounds
are attained by choosing uᵢ=bᵢ₋₁ cyclically and taking b₁=0. The search
for m=5,M≥26 timed out. No general half-size upper bound established.

## Other route

By argument, the standard uniform random sign contraction still pays
the scalar Khinchine loss near exponent 2. At an individual step
coefficient entropy need not save any of it. Equal-modulus arrays
can have independent coefficient indices in the squared law while
each individual contracted fiber is a long equal-weight sum.
A possible way forward needs joint control of several contractions.
The [anisotropic estimates](https://arxiv.org/abs/2609.04143)
also leave the same Khinchine issue beyond the first twelve levels.
No proof or counterexample to the sharp conjecture. The cube gain
does not transfer directly.
