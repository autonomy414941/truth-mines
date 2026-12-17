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

