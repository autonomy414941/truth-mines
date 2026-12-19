# Interior vertical-component audit

Author reduction, not a finiteness theorem. This records what the
one-primary boundary does not address and a separate necessary condition
on a possible codimension-one family of bad physical fibres.

## Horizontal and vertical components

Normalize total mass to 1 and use any of the standard algebraic
noncollision shape charts (distance variables adjoined). Consider a
dominant irreducible incidence component X whose generic mass fibre
is finite. Its dimension is five. In a projective closure over the
mass space the component remains irreducible and five-dimensional.
The positive-dimensional fibre locus of its proper projection has
codimension at least two: otherwise over a generic point of a divisor
the inverse image has dimension at least 4+1=5, although the inverse
image of the divisor is a proper closed subset of X. Consequently
a codimension-one family of bad physical fibres cannot be attributed
to horizontal components alone. The argument does not exclude
components whose projection is not dominant.

The mass-boundary theorem does not rule out interior vertical
components by topology alone. For example, in an affine positive
mass simplex take a sufficiently small real sphere around an
interior centre. A disjoint incidence branch can impose the sphere
equation on a shape variable a, impose m=centre+a (linear in m),
and include an entirely free coordinate in RP^1. Add a separate
single-point branch over every mass. Fibres of this model are compact,
finite near each vertex and generically on every affine hyperplane,
but infinite on the interior sphere. This is only a counterexample
to a proposed inference, not a central-configuration example.

## A first-variation test for a vertical component

Use the physical multiplier normalization lambda=1. Let
U=sum_{i<j} m_i m_j/r_ij and I=sum_i m_i |q_i-c|^2, with
c the centre of mass, and put Phi=U+I/2. At central configurations
its position derivative vanishes. The mass gradient at fixed positions is
A_i=sum_{j!=i} m_j/r_ij+|q_i-c|^2/2: in differentiating I the
centre variation vanishes by its defining weighted mean identity.

On a smooth physical incidence branch mapping submersively onto a
smooth mass submanifold B, take local product coordinates (m,t).
For each fixed m the positions vary in a physical fibre; hence Phi
is independent of t because its position derivative is zero.
Differentiating in directions xi in T_m B gives that xi dot A is
independent of t. The virial identity U=I and constancy of Phi also
give m dot A=2U+I/2=5I/2 independent of t. Thus all differences of A
on this local fibre are orthogonal to T_m B and to m. These orthogonal
conditions are independent because mass tangent vectors have sum zero
and m has sum one. In particular for a mass divisor (dim B=4) the
image of A on the local physical fibre lies in an affine line.

In a fixed centre-of-mass gauge along the fibre the single derivative
can also be evaluated without a self-velocity term:
A_i' = sum_{j!=i} m_j (q_i-q_j) dot q_j'/r_ij^3.
This follows by cancelling the q_i' terms using the physical force
equation. It gives a concrete way to investigate noncollinearity
or pole behaviour of the mass-gradient vector.

A proof that a nonconstant physical curve cannot have such a
collinear mass-gradient image would rule out smooth physical
vertical divisor branches. It would not exclude vertical strata
of smaller mass dimension. Neither step is established here,
and this note does not change the status of the 1+5 proof candidate.

## Pole test for the affine-line constraint

On the normalization of a complex physical curve, the six A_i
are meromorphic with the same signed distances used for the
critical-value identity. An affine-line identity from a physical
arc continues to the entire curve. In particular every Laurent
coefficient of negative degree at every pole must be parallel to
the one mass-gradient direction n. Two nonparallel coefficients,
at one pole or at different poles, suffice to exclude the divisor
case. This criterion does not assume that the mass gradient has a
pole at every pole of the position variables.

In the centre-of-mass gauge, if the most singular part of A
comes only from inverse distances, one uniquely strongest edge is
impossible: its weighted contribution to m dot A is a nonzero
multiple of twice the product of its endpoint masses. If exactly
two edges ij and kl tie at the strongest order, constancy of
m dot A forces their coefficients after weighting by the endpoint
mass products to be opposite. The resulting strongest coefficient
vector is proportional to

    e_i/m_i + e_j/m_j - e_k/m_k - e_l/m_l.

Shared endpoints cancel exactly. Distinct nonparallel endpoint
vectors at two poles would therefore obstruct a vertical divisor.
The finding of such poles is not supplied by the boundary proof.

One can also write the physical first variation as
A' = L(q dot v) - q dot (L v), componentwise, with
(L f)_i = sum_{j != i} m_j(f_i-f_j)/r_ij^3 and v=q'.
This is another form of the displayed derivative, but no available
sign controls this commutator on the shape-Hessian kernel for
all positive masses. Thus neither this linear route nor the
pole route yet excludes vertical components of the six-body
incidence. Both specify testable obstructions.
