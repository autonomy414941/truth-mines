# A multi-place obstruction to residue-only six-colourings

This is a restriction on one upper-bound strategy for Hadwiger–Nelson, not
a lower bound of seven on the real plane. Real-closed-field transfer
reduces the six-colour upper bound to the plane over the real algebraic
numbers. The following test shows that a plan based on choosing finitely
many nonarchimedean places where all unit directions are integral and
then colouring from a finite number of digits at those places cannot
work over every real number field, even over real quadratic fields.

## A local graph bound, uniform in precision

Let O be the ring of integers of a nonarchimedean local field of odd
residue characteristic, with maximal ideal (π) and residue field of size
q. On (O/π^m)^2 join two points when their difference has x²+y²=1.
Write d=q−χ_q(−1), with χ_q the quadratic character of the residue field.
The graph is d q^(m−1)-regular by smooth lifting: a solution at one
level has q lifts at the next because its nonzero reduction gives a
nonzero gradient. For every m≥1 its normalized adjacency eigenvalues
are at least −2√q/d.

For m=1 the field eigenvalue bound is the standard finite Euclidean
graph calculation of [Medrano–Myers–Stark–Terras](https://www.sciencedirect.com/science/article/pii/0377042795002618).
For completeness, inserting an additive-character constraint for
x²+y²=1 and completing the square gives, at a nonzero Fourier vector ξ,
χ_q(−1) times the sum over t≠0 of ψ(−t−(ξ₁²+ξ₂²)/(4t)).
The Weil bound is 2√q in the nondegenerate case; when the second
coefficient is zero the sum is −1.

For m≥2 use an additive character of O/π^m nontrivial on the top ideal.
Scaling this character parametrizes all additive characters: for any
nonzero scalar the corresponding principal ideal contains the top
ideal, so the parametrization is injective and the finite groups have
the same size. A nontrivial Fourier vector whose two coordinates are
divisible by π factors through a lower level. Its normalized eigenvalue
is unchanged by passing to that lower level, since every unit vector
lifts with the same multiplicity. For a primitive Fourier vector ξ,
sum over the last-digit fiber of every vector u at level m−1. The fiber
is a translate of the q-element tangent line ū·h=0, where ū denotes
the reduction of u. The character
sum vanishes unless the reduction of ξ is parallel to ū; in fact the
top-ideal additive character is nontrivial on the residue field and a
nonzero residue-field linear functional on this line is surjective.
There are at most two unit vectors ū parallel to a given nonzero
residue vector. Each has at most q^(m−2) representatives at level m−1,
and each surviving fiber contributes at most q. Thus the primitive
normalized eigenvalue has absolute value at most 2/d, proving the bound.

## Combining selected places does not help if they are all large

Let F be a number field, v range over a finite nonempty set of distinct
finite places, and fix a positive precision m_v at each. Denote by
O_S the elements of F integral at these selected places, with no
condition at other places. Suppose all q_v≥103. There is no proper
six-colouring of O_S² that depends only on the tuple of reductions
modulo π_v^(m_v).

Indeed weak approximation makes the reduction map onto the product of
the finite vertex sets. Moreover every edge of the categorical graph
product lifts to an actual unit edge in O_S². To lift a product edge,
first lift its starting vertex by weak approximation. For its direction,
lift each local modular solution to an exact local solution by Hensel's
lemma, using one nonzero partial derivative. Approximate those local
directions to the requested precision by rational circle parameters
t_v in F_v, using
((1−t²)/(1+t²), 2t/(1+t²)); the exceptional point (−1,0) is obtained
as a limit as |t|_v→∞. A single t in F approximates the finitely many
parameters by weak approximation. Its direction is integral at all
selected places and has their specified residues. This proves edge
lifting, so a putative reduction-only colouring must colour the whole
finite product.

The normalized adjacency of that product is the tensor product of the
normalized adjacencies. Each negative eigenvalue of a factor has
absolute value at most 2√q_v/(q_v−1)<1/5, and all its eigenvalues have
absolute value at most one. Every negative product eigenvalue therefore
has absolute value less than 1/5. Hoffman's bound gives chromatic number
strictly larger than six. In particular this does not use any general
chromatic-number assertion about categorical products of graphs.

## A specific real quadratic field obstructs the universal strategy

Take M=8 times the product of the odd primes at most 101 and
F=Q(√(M−1)). The radicand is positive and is 7 modulo 8, hence is not a
square. For every rational prime p≤101, 1−M is a square in Q_p (it is
1 modulo p for odd p, and 1 modulo 8 at p=2). Each completion of F above
such p contains a square root of −1: multiply a suitable square root of
1−M by the inverse of √(M−1). Approaching that root by parameters in F
in the rational circle formula produces unit directions with unbounded
v-adic coordinate absolute values, since the denominator tends to zero
while 2t does not. Thus none of these places has the integrality property
needed by the proposed strategy. All remaining places have residue
size at least 103 and are obstructed, even jointly and at arbitrary
finite precision, by the product argument.

These conclusions do not rule out a colouring that handles nonintegral
unit directions at the small split places, uses more than finitely many
digits, uses information other than reductions, or varies the data with
the vertex in a way that does not factor through the fixed reductions.
The closest quadratic-graph input is the cited field spectrum (also
compare the local-field Borel problem of
[Bardestani–Mallahi-Karai](https://arxiv.org/abs/1507.05300)); this argument
does not use a Borel obstruction to assert anything about arbitrary
colourability of a split local graph.
