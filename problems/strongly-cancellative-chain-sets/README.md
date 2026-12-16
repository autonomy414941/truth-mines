# Strongly cancellative sets on products of chains

Status: open

## Target

Determine the growth of the largest strongly cancellative set in the product of k copies of an m-element chain. [Bidkhori and Huang (2011)](https://doi.org/10.37236/562), [preprint, Definition 2.1 and Section 5](https://arxiv.org/abs/0909.2817), require that for any three distinct members a,b,c both a∨b≠a∨c and a∧b≠a∧c. Their construction gives m^⌊k/2⌋, their published Theorem 5.4 gives exponential base at most √(2m).

## Central gap

Lean (PR #621) now bounds |C| by 1+∏ᵢ B(mᵢ), where B(m)=(m^(m²)/(m−1)^((m−1)²))^(1/(4m)) ≤ exp(1/4)√m. For ternary words this leaves exponential base between 1.73205… and 1.80925 (rounded up). Exact rates for m≥3 remain open.

Fix a member x. Each projection on the other word can have just one doubleton fiber involving x, and at most one projection can have such a fiber since otherwise C contains a chain of three elements. Thus the sum of the two entropies is at least 2ln(|C|−1). For a letter of mass t with probability a strictly below it, the two coordinate costs add to the letter entropy plus Δ(t,a)=φ(a+t)+φ(1−a)−φ(t), φ(t)=−t ln t. For J the primitive of binary entropy with J(0)=0, tΔ(t,a)≤J(a+t)−J(a)−J(t) by symmetry and a derivative sign. Sum over successive letters, then use an upper tangent to φ−J at 1/m.

## Ruled out

- Argument: having two separate message families with one directional decoder per family is too weak to prove a √m upper rate for m>1. A centered sandglass with odd m≥3 achieves rate (m+1)/2 in that model.

## Next

The interval estimate is strict at interior letters of positive mass. To close the gap to √m one needs more than coordinatewise entropy, since uniform ternary letters yield a conditional entropy strictly larger than ln(3)/2. Test the interaction between the two simultaneous injectivity requirements, or construct examples above the paired-coordinate lower bound.

## Branch / PR

[PR #621](https://github.com/tomato414941/truth-mines/pull/621) — strong-chain-cancellation. All ten new Lean modules passed local builds and compiled axiom checks. The static submission checks passed.

## Current strategy

Aim for the unrestricted exponential rate, either an exact √m
upper bound or a family exceeding the paired-coordinate construction.
Examine tensor ranks using both injectivity constraints together
and search for product-compatible codes. New barriers or numerical
evidence alone will remain on the card.

## Ternary search (computation)

For exponential rate one may restrict to antichains. Indeed each
word has at most one comparable partner (two above or two below
would collide and three in a chain are impossible), losing at most
a factor of two. In an antichain both decoders are injective even
including the threshold word. Such codes are closed under products.

Exhaustive search gives ternary antichain maxima 4,9,12 at lengths
3,4,5. A witness for 3 is 012 111 201 120 and for 5 is
00122 01112 02012 10121 01202 11111 12011 11201 20120 21110 22010 21200.
Checked forbidden triples directly. For the upper bounds, recursively
add incomparable words and delete forbidden triples through every new
word, using a greedy coloring bound on pair compatibility. Independent
cross-check with cardinality pruning and the equivalent criterion that
in every triple at least two different words each occur somewhere as
unique strict minimum, and at least two as unique strict maximum.
For the cross-check one can assume one chosen word sorted by permuting
coordinates. No conclusion for length 6 from the limited search there.

## New approaches and obstructions

**Argument.** Simulating each m-letter chain symbol by a private set
of r binary strings of length t and applying the binary result cannot
obtain √m if each meet and join separately must recover the private
index and the corresponding m-ary output. At symbol i, a length t
binary threshold with b ones would require 2^b≥(i+1)r and
2^(t−b)≥(m−i)r. At interior letters (i+1)(m−i)>m.

**Argument.** Another strategy is a matrix on pairs with nonzero
diagonal, allowed nonzeros between (x,y) and (u,v) only if
min(x,y)=min(x,v) and, when y=v, min(y,x)=min(y,u). Its tensor powers
would be diagonal on C×C by decoding v then u. But any single-letter
matrix obeying this support restriction has rank at least 2m−1.
For each y<m−1 take the row (y+1,y), supported on columns with v=y
and nonzero there. These m−1 rows are independent. The m rows with
y=m−1 restrict to a nonsingular diagonal matrix on columns v=m−1.
This rules out a rank m per-letter bound with these particular zeros.

**Computation, no general proof.** Two possible Hall matchings would
give the desired (antichain) bound. Assign distinct grid points z to
all ordered pairs x,y from C, requiring either
(1) min(x,z)=min(x,y), or (2) each z_i chosen from x_i,y_i.
Separately both matchings were found in every one of 11,950 random
greedy antichain codes (alphabets 3 to 5, lengths 3 to 6) by
bipartite maximum matching. Uniformly splitting the demand over
each cylinder in (1) fails even for C={02,11,20}, where z=01
receives 1/3+1/2+1/3. Rule (2) would have a weighted analogue
if one could pair the assignments to (x,y) and (y,x) as complementary
switches at each coordinate.

## Weighted bound (argument, open)

A stronger target is ∑_{x∈C} ∏ v_i(x_i) ≤ ∏ ‖v_i‖₂ for all
nonnegative letter weights. It would follow from the complementary
switch rule by AM–GM. Equivalently, 2H(X)≤∑H(X_i) for every law on
C by the Gibbs variational formula. It holds if one codeword x uses
only extreme letters in the coordinate supports, since the positions
where x is maximal and their complement each determine X. This
criterion misses 012 111 201 120 since no one coordinate determines
the word.

One potential counterexample mechanism is locally obstructed. Fix
x∈C, give all its letters weight 1, all others t times fixed
nonnegative amplitudes, and expand near t=0. Each distance-two
neighbor of x changes one letter up and one down. These changes
(coordinate and new value) form a matching across the neighbors by
the two injective decoders at x. The t² coefficient on the left is
at most that on the right, with equality only if both changes on
each edge e have equal amplitude a_e and all unused changes vanish.

In these equality directions every contributing word of distance
greater than two changes at least two positions up and two down
(a singleton change on either side would duplicate a neighbor's
projection). Hence no cubic term. The quartic coefficient of the
norm product on the right is
∑_{e<f}(1−s(e,f)/2) a_e² a_f², with s counting common endpoint
positions. For a distance-four word split its weight by AM–GM into
half the squared product of its two up amplitudes plus half that
for its two down amplitudes. Both pairs of changes identify the
word uniquely. For e,f disjoint this pays at most a_e² a_f². If
they share an endpoint with the same direction, at most the other
pair is usable. If an up position of e is the down position of f,
using both ups would make the word dominate both x and its neighbor
f on their two differing positions, a join collision. Both downs
are likewise impossible. If both endpoints coincide, parallel edges
also cannot contribute. Thus the fourth-order term cannot violate
the bound either. This local calculation does not address global
maxima or curved perturbations. Pursue a proof of the weighted
inequality or seek codes violating the matching conditions.
