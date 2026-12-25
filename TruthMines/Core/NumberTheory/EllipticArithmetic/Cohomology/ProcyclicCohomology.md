# Continuous cohomology of the profinite integers

For the existing profinite integer group `Multiplicative ZHat`, let
`A` be a discrete representation with locally constant orbits.
If the underlying additive coefficient module is torsion element by
element, its continuous cohomology is the kernel of generator minus
identity in degree zero, the quotient by the image of generator minus
identity in degree one, and zero in every higher degree. No finite
cardinality, bounded exponent, trivial action, or restriction to
a finite quotient is imposed. The coefficient ring may be any discrete
commutative ring (including the integers); the declarations use the
universe-zero coefficient types of the existing native comparison APIs.

The coefficient module in degree one is identified by evaluating a
representative crossed homomorphism at the actual dense generator,
as in Milne's formula. Nonvanishing in degree one for the trivial
two-element integer-module coefficients witnesses sharpness.

## Classical sources and public declarations

* J. S. Milne, [*Lectures on Étale Cohomology*](https://www.jmilne.org/math/CourseNotes/LECc.pdf),
  §14, the computation of continuous cohomology of the procyclic group
  immediately following Proposition 14.15, and §15 (cohomological
  dimension of finite fields):
  `zhatContinuousH0Equiv`, `zhatContinuousH1Equiv`,
  `zhatContinuousH1Equiv_cocycle`,
  `zhatContinuousH_succ_succ_subsingleton`, and
  `zhatContinuousH1_trivialZModTwo_nontrivial`.
* R. Sharifi, [*Group and Galois Cohomology*, Chapter 2](https://www.math.ucla.edu/~sharifi/notes/groupcoh-ch02.html),
  Proposition 2.2.10 (degreewise exact continuous cochains) and
  Theorem 2.2.13 (long exact cohomology sequence):
  `nativeDiscreteCochains_shortExact`, `nativeContinuousConnecting`,
  `nativeContinuousLongExact`, `nativeContinuousLongExact_zero_injective`,
  and `nativeContinuousConnecting_natural`.

## Native proof

The long exact sequence is that of the existing algebraic image of
Mathlib's continuous homogeneous cochain complex. Exactness uses the
existing continuous surjective-coefficient lifting theorem and native
tuple evaluation for injection and the middle kernel. Its usual
categorical connecting map is transported through the established
comparison with actual continuous cohomology. This gives exactness at
all three successive positions in every degree and naturality of the
connecting homomorphism.

The coinduced term is the underlying representation of the actual
Mathlib resolution object in degree one, continuous functions from
the compact group to the discrete module, with its diagonal action.
The unit inserts constant functions. The explicit equivariant tuple
contraction evaluates a homogeneous cochain at a new first vertex
and at that same group element in the coefficient function.
The alternating face differential verifies the contraction on
positive-degree cocycles; hence `nativeCoinducedH_succ_subsingleton`
gives actual coinduced acyclicity.

For the real profinite integers, translation by the dense generator
defines an equivariant difference on this coinduced representation.
The kernel consists exactly of constant functions. Surjectivity uses
compactness and the existing reduction maps of the profinite integers:
a locally constant function factors through some reduction modulo a
positive integer. The sum over a period is annihilated by a positive
integer because the coefficients are torsion elementwise. Repeat the
period by that multiplier and use negative partial sums, including the
wraparound equality, to solve the difference equation continuously.
This proves exactness of the two-term coinduced resolution.

The long exact sequence and coinduced acyclicity give the higher
vanishing. Invariants of the coinduced module are evaluated at the
identity; the induced difference is identity minus generator, with
the same image as generator minus identity. The existing degree-one
connecting calculation then identifies the quotient isomorphism
with evaluation of a representative cocycle at the generator.
Density identifies the invariants of the original representation
with the kernel of generator minus identity.

## Existing APIs and scope

Mathlib already provides the ordinary finite-group cohomology
complexes, continuous resolution, continuous cohomology maps,
categorical short exact complexes and homology sequences. Core
already provides ordinary and continuous H1 comparison, the
degree-one connecting map, continuous cochain lifting, native
tuple evaluation, and finite-quotient colimits. This development uses
those objects directly, not a substitute cyclic cochain definition.
The new results are the all-degree native continuous long exact
sequence, compact coinduced acyclicity, and the exact continuous
profinite-integer theorem with the canonical evaluation formula.

This does not assert higher vanishing for arbitrary discrete
nontorsion coefficients, topological (for example adic) coefficient
modules, finite cyclic groups, or arbitrary procyclic quotients.
Identification of a finite field's absolute Galois group with
`Multiplicative ZHat` is a separate standard comparison; it is
not assumed as a theorem proved here.
