# Four-adder entropy along binary hidden Markov forests

Let the input consist of any subset of the vertices of a finite
binary tree-Markov model (or forest). The remaining binary
vertices may be hidden. Allow arbitrary root biases, arbitrary
binary transition probabilities along edges, and either sign of
edge correlation. Then independent bit-flip noise on the observed
coordinates monotonically increases the order-3/2 Rényi entropy
of the ordinary fourfold integer sum, strictly unless the observed
input law is already uniform. In particular uniform is the strict
maximizer for this finite class in every dimension. A positively
correlated two-vertex tree need not be strongly Rayleigh; this is
not a restatement of the companion stability theorem.

## One-dimensional log-concavity of tree messages

Let h be a positive integer and let an edge have child success
probability a when its parent bit is 1, b when it is 0. In h iid
copies, conditional on the parent count k, the child count has
law Bin(k,a)+Bin(h-k,b) with independent summands. For any
nonnegative log-concave sequence f on {0,...,h} with interval
support, the sequence

    g(k) = E f(Bin(k,a)+Bin(h-k,b))

is log-concave. It suffices first to take 0<a,b<1; then nonzero f
gives positive g, and the endpoints follow by continuity.
For 1<=k<h take a common independent
W=Bin(k-1,a)+Bin(h-k-1,b), and put F_j=E f(W+j), j=0,1,2.
The sequence in j is log-concave because it is the convolution
of f with the reversed law of W. This uses the elementary
closure of interval-support log-concave sequences under
convolution (equivalently the two-by-two minors of the
associated Toeplitz matrices are nonnegative and their product
has this property by Cauchy–Binet). Both the Bernoulli factors
and their reflected convolutions lie in that class.

Now let u_c=(1-c,c)^T and M=[[F_0,F_1],[F_1,F_2]]. The three
values g(k-1),g(k),g(k+1) are
u_b^T M u_b, u_a^T M u_b, and u_a^T M u_a, respectively.
The determinant of this two-vector matrix gives the identity

    g(k)^2-g(k-1)g(k+1) = (a-b)^2 (F_1^2-F_0 F_2) >= 0.

The message comparison does not depend on the sign of a-b.

## Every conditional observed count is ultra-log-concave

Take h independent copies of the binary tree, and put a
count at each vertex. The counts themselves form a tree
Markov model with the just-described transition laws.
Indeed, given the full h-bit stack at a vertex, child
branches are independent, and a simultaneous permutation
of the h rows at that vertex does not change any
count-valued subtree law. Consequently those child laws
and their independence depend only on the parent count.
Equivalently one can verify the count factorization
recursively by this invariance. The count at any chosen
root is Bin(h,p) for its single-copy marginal p.

To add independent bit noise, attach to each observed
vertex a new binary leaf that is its noisy copy, and regard
the new leaves as observed. This is still a binary tree
model. Reroot at the observed coordinate whose conditional
count is in question (Bayes reverses tree edges, preserving
the Markov factorization). Conditioning on all other
observed counts inserts point-indicator likelihoods at the
corresponding vertices. Every inward likelihood message is
log-concave by the preceding lemma: one multiplies the
incoming log-concave messages and any point indicator,
then sends the result over the edge. At the root, the
conditional count mass is its binomial prior times the
product of the messages. Its ratio to the h-th binomial
coefficient is therefore log-concave. One may first assume
strictly positive tree parameters, so all unconditioned
messages used are positive at internal nodes, and then take
limits allowing deterministic edges and root states.
For a forest the other components are independent and
do not affect the conditional slice.

## Entropy derivative and strictness

Set h=4. Along rate-one independent flips at the observed
vertices, the fourfold output follows the product size-four
Ehrenfest count generator. The argument above proves
ultra-log-concavity of every count slice at each time, even
though the observed input after adding noise need not
itself be Markov on its observed vertices. The exact
one-coordinate power dissipation and its strict case are
proved and checked in the [companion note](strongly_rayleigh_ehrenfest.md).
Sum the slice derivatives over coordinates. The full
Rényi-3/2 entropy therefore increases. At positive finite
times all output masses are positive; equality of the
derivative would require every conditional slice to be
fair binomial, which makes the output the fair product.
By invertibility of the finite-time count chain this is
only possible for an initially fair product, which by
uniqueness of the fourth polynomial power forces the
uniform observed input. The limit at infinite time is
the fair product. This proves the finite strict comparison.

A latent binary star includes any mixture of two product
Bernoulli input laws with arbitrary component parameters.
A two-vertex tree covers every joint law of two observed
bits. These are illustrations, not restrictions on the
theorem. Shared latent variables with more than two states
or cycles are not included by the message argument.

This is a finite structured case of
[Gu's Conjecture 5.4](https://arxiv.org/abs/1809.07364),
not the unrestricted inequality. The ordinary log-concavity
convolution step is classical; the specific count-tree
message reduction supplies the hypothesis of the exact
scalar dissipation theorem. Neither the new tree argument
nor the companion generator reduction has yet had
independent mathematical review.

<!-- prior-art-terms: {"queries":["Gu four adder Renyi entropy hidden binary Markov tree binomial count message log concave Ehrenfest"],"declarations":[],"constants":[]} -->

## Arbitrary ultra-log-concave root counts

The same monotonicity holds for any hidden count forest built
directly with the kernels K_(a,b)(k,ell)=law of
Bin(k,a)+Bin(h-k,b) and an arbitrary ultra-log-concave
root count law in each component. The kernel directions
need not admit a rerooting arising from identical binary rows.

For this, downward as well as upward messages preserve
the needed class. Start the parent count at Bin(h,1/2).
After the edge the child count is Bin(h,(a+b)/2). Under this
reference the edge can be reversed: the reverse binary
probabilities are just Bayes' rule with fair parent and,
given a child count, the parent count again has a K-type
distribution. Consequently, if the actual parent law has
density f relative to Bin(h,1/2), the density of the actual
child law relative to Bin(h,(a+b)/2) is the reverse-kernel
expectation of f. The lemma above preserves its log-concavity.
Changing from one strictly positive binomial reference to
another multiplies the count likelihood by a geometric
factor in the count, preserving log-concavity. Thus forward
propagation of an ultra-log-concave count law is again
ultra-log-concave. The assertion for degenerate transitions
follows by continuity (or approximation by positive parameters).

For a chosen observed count, propagate upward likelihood
messages from its descendant-side branches and from all
branches that enter the ancestor path. These are log-concave
by the previous lemma and multiply. Propagate the
ancestor-side cavity distribution forward down the path:
at each node multiplication by incoming branch messages
preserves the ultra-log-concavity of the cavity law, and
the preceding Bayes calculation shows forward propagation
preserves it. At the target, multiply with its remaining
branch likelihoods. This proves the same conditional slice
condition. Adding count-noise leaves is again a permitted
kernel and shows monotonicity for observed count coordinates
at all positive times. The strictness argument for the
count chain is unchanged.

For instance the h binary rows may have different root
biases but share the same edge kernels on a common latent
forest. The root count is then Poisson-binomial and its law
is ultra-log-concave by Newton; conditional subtree count
laws do not depend on the identities of the rows with
parent bit one because the edge kernels are shared. Thus
for h=4 the same finite uniform bound holds for their
independent, not necessarily identically distributed sums.
If their ordinary output equals the fair product, each
row law is uniform: their nonnegative multiaffine
probability generating polynomials have product
proportional to prod_i(1+z_i)^4, and unique factorization
and the individual coordinate degrees at most one force
each factor to be proportional to prod_i(1+z_i).

## Three latent product components can already defeat slice monotonicity

There is a sharp limitation on extending the proof simply
to arbitrary categorical hidden vertices. Take a mixture
with weights (1/4,1/4,1/2) of product laws on three binary
coordinates with success-probability vectors

    (1,0,0), (0,1,0), (1/2,1/2,1).

Condition the fourfold sum on the first two observed counts
both being 2. Its third count has probabilities

    (8,16,20,12,3) / 59.

Indeed if j of the rows came from the third component,
and a came from the first, the other 4-j-a came from the
second. The needed third-component first and second counts
are 2-a and j+a-2, complementary among those j rows.
Their probability factor is (1/4)^j binom(j,2-a)^2.
Summing the compatible first-component choices gives
sum_a binom(4-j,a) binom(j,2-a)^2, whose values are
6,6,10,18,36 for j=0,...,4. Including the mixture weights
and the choice of the j rows gives the claimed masses.

This conditional law is not ultra-log-concave:
the ratio of the square of its binomial-adjusted mass at
1 to the product of those at 0 and 2 is 3/5. It has larger
Rényi-3/2 entropy than the fair size-four binomial.
For an exact check, its power numerator before dividing by
59^(3/2) is bounded above by
(8*283+16*400+20*448+12*347+3*174)/100 = 223.10,
while 59^(3/2)>59*7.68=453.12. Its power is therefore
below 1/2, whereas the fair binomial power
(18+6 sqrt(6))/64 is above 1/2.
The instantaneous Ehrenfest power derivative within this
slice is also positive: after removing the factor
(3/2)/59^(3/2), it equals

    -32 sqrt(2) + 32 + 8 sqrt(5) + 8 sqrt(3) > 0.

Both strict failures persist if the deterministic
component parameters are perturbed slightly into (0,1),
by continuity. The binary-root theorem covers every
mixture of two product laws, so three is the minimum
number of components giving this conditional-slice failure.
Crucially it only refutes a conditional-slice extension:
it is not a counterexample to simultaneous noise monotonicity
of the unconditioned output, or to Gu's conjecture.

<!-- prior-art-terms: {"queries":["four-adder Renyi ultra logconcave count forest binomial reversal hidden tree categorical conditional counterexample Ehrenfest"],"declarations":[],"constants":[]} -->

