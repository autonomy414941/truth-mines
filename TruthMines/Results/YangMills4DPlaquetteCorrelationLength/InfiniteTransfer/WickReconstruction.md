# Ordered Wilson correlations and positive-time sampling

[The physical theorem](WickReconstruction.lean) proves that the discrete data
actually measured by the Wilson probability law determine the bounded holomorphic
continuation of *all orders* of continuous, gauge-invariant spatial time-zero fields. At length
`n` the sample at a tuple of positive integer gaps is the ordinary product
integral at the cumulative times. No interpolation is fed in as a hypothesis.

For a positive transfer contraction the one-step powers on any cyclic sector
already have a [holomorphic continuation](ComplexTime.lean). This does not
by itself produce one time evolution for a word containing different fields:
an insertion can leave the preceding cyclic sector. The [global transfer proof](../../../Core/OperatorTheory/OsterwalderSchrader/WickSemigroup.lean)
uses positive integer samples to force the analytic vector evolutions
from all sectors to agree under addition and scalar multiplication.
Two Schwarz estimates control the remainder uniformly in the input vector,
so the glued evolution is holomorphic in operator norm, not merely on each
vector. The [ordered calculus](../../../Core/OperatorTheory/OsterwalderSchrader/WickWords.lean)
proves joint holomorphy, the bound and continuous boundary for arbitrary
bounded insertions before taking the vacuum coefficient.
The [raw-measure identification](WickWilsonSamples.lean) uses the existing
[time-zero field construction](TimeZeroReconstruction.lean) to obtain the
original Wilson product integrals, without creating a new Hilbert space.
The vacuum has norm one, so the absolute bound on every closed tube is just
the product of the original field sup norms. The empty tuple gives the unit vacuum coefficient.

**Uniqueness from lattice times.** Countably many discrete points need not
determine a general holomorphic function: the half-plane bound is essential.
The [sampling proof](../../../Core/OperatorTheory/OsterwalderSchrader/WickSampling.lean)
removes each integer zero `a` using `(z−a)/(z+a)`. The disk Schwarz lemma
bounds the holomorphic quotient by the *same* constant, also at the removed
zero. Near `z=2`, the square of the factor for `a≥4` is at most
`a/(a+1)`. A finite telescoping product tends to zero; the identity theorem
extends vanishing to the whole half-plane. Successive coordinate slices then
give uniqueness on a product of half-planes. The uniqueness conclusion compares
functions **on the tube**, not unrestricted arbitrary values outside it.

**Boundary.** The theorem identifies the fixed space of the zero-time projection
with the orthogonal complement of the original transfer kernel. At imaginary
times the supported evolution is unitary there and vanishes on the kernel.
A positive-time continuation need not reproduce equal-time contact values on
the original whole Hilbert space. No Lorentz group, relativistic locality,
continuum distributions, or positive mass gap is claimed.

The classical inputs are [Osterwalder and Schrader, §4, pp. 91–93](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-31/issue-2/Axioms-for-Euclidean-Greens-functions/cmp/1103858969.pdf#page=9)
for the holomorphic-semigroup reconstruction method, and [Pila, *Note on
Carlson's theorem*, p. 1](https://people.maths.ox.ac.uk/pila/carlson.pdf)
for uniqueness from natural samples. We need the bounded case only. These
bounded temporal lattice correlations are distinct from the full relativistic
reconstruction theorem.
