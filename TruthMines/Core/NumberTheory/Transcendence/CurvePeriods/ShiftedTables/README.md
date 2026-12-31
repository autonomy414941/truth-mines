# Sampled shifted-block tables and curve-period precision

The established shifted-table construction from Cobham's proof is shared
by the existing BetaExpansions, BetaDistance, IndependentBases,
PadicDynamics, DigitIndependence and LowComplexityNumbers proofs. It is
independent of the problem-specific morphism, digit or orbit vocabulary.

The canonical free-natural-ultrafilter exponential scale is
[`ExpScale.samplingScale`](../../Shared/SamplingScale.lean).
[`Moderate`](Sequences.lean) is the actual shared `ExpScale.HeightO`
specialized to that scale; `moderate_iff` gives exactly the original
positive eventual linear-height bound. The existing native height-growth
operations supply addition, multiplication, constants, negation and
inversion, without separate estimates in the Result packages.
The sampling specialization uses the existing lightweight natural-sequence
constructor [`Arith.natScale`](../../../Arith/Scale/Natural.lean). The generic
moderate sequence algebra and the algebraic-number scalar restriction
can now be imported together without the former declaration collision.

* [Sequences](Sequences.lean): sampling germs, S-unit shifts, common marks
  and finite total height bounds.
* [ShiftSpace](ShiftSpace.lean) and [GermBasis](GermBasis.lean): shifted
  submodules, finite shift extraction, independent germ bases and stable
  product rank using the shared [polynomial-growth lemma](../../../../Analysis/PolynomialGrowth.lean).
* [Coefficients](Coefficients.lean): coefficient spans of multiplicative shift
  families and freeness over sampling germs, using the native algebra adjoin.
* [LocalRates](LocalRates.lean): local exponential precision, sampled
  logarithmic rates and their strict submodule filtration.
* [Approximants](Approximants.lean) and [RationalValue](SampledResidue/RationalValue.lean):
  all-order moderate approximants and their images in the shared
  [sampled real residue field](SampledResidue/Basic.lean),
  compared to the strict local-rate filtration. The moderate rational image is an
  intermediate field, with its existing exact residue arithmetic.
* [Tables](Tables.lean): actual multiplication tables with bounded rank
  ratio and finite shifts.
* [Adelic](Adelic.lean) and [Restrictions](Restrictions.lean): the
  single-place bounds and independence of threshold restrictions.
* [Precision](Precision.lean) and [Transfer](Transfer.lean): uniform
  precision and the existing `relation_bound` via an actual projection
  of period coefficients.

The final relation theorem is unchanged: fixed blocks of linear height,
one unit block and shifted approximants with a nonzero projected limit
give the established height- and rank-controlled exponential precision
bound. No new transcendence claim is made here. The problem-specific
Statement and Solution entry points remain in their Results packages.

## Finite-alphabet expansions

The [fixed-table approximation algebra](FixedTableApproximation.lean)
contains the canonical `Approximable` predicate and additive, multiplicative,
and simultaneous approximation proofs. The [BetaExpansion](BetaExpansion/) subchapter specializes the shifted-table
construction to one algebraic base and an arbitrary finite alphabet with
number-field-valued letters. `Blocks`, `Short`, and `Compression` give the
exact block cocycle and height-controlled finite table; `Powers` and
`Prefixes` read arbitrarily long prefixes using the same table, even for words
varying with the sampling scale. `Comparison`, `Transfer`, and `Accuracy`
transfer the sampled exponential precision between contracting places,
using the fixed-table algebra and [GeometricTail](../../ExponentialApproximation/GeometricTail.lean).
`Remainders`, `Local`, `Heights`, and `Coincidence` give the true
normalized remainder, uniform logarithmic-height bound, and exact collision
for repeated blocks (whose finite-alphabet elementary bounds live in
[Words/FiniteAlphabet](../../../../Combinatorics/Words/FiniteAlphabet.lean)). These are the already-used proofs underlying
BetaExpansions, BetaDistance, DigitIndependence, IndependentBases,
PadicDynamics and LowComplexityNumbers, not new transcendence claims.
Problem-specific greedy dynamics and orbit theorems remain in Results.

## Rational radix actions and product-field transfer

The [RadixActions](RadixActions/) subchapter contains the previously shared
Mahler-period approximation engine. [Spec](RadixActions/Spec.lean) states the
Archimedean product bound on independent rational germs and its coefficient-field
extension condition, using the canonical [sampling germ](Sequences.lean) directly.
[Growth](RadixActions/Growth.lean) and [Avoidance](RadixActions/Avoidance.lean)
connect the sampled exponential quotient and the existing exceptional-subspace
escape theorem with clearing integer denominators. [SampleRank](RadixActions/SampleRank.lean),
[Coordinates](RadixActions/Coordinates.lean), [Levels](RadixActions/Levels.lean) and
[Boxes](RadixActions/Boxes.lean) control the sampled rank of finite rational boxes.
[Radices](RadixActions/Radices.lean), [ResidueCarry](RadixActions/ResidueCarry.lean),
[ResidueFamily](RadixActions/ResidueFamily.lean), and [ResidueAction](RadixActions/ResidueAction.lean)
construct finite residue shift families and their exact action on sampled levels.
The rational boxes use the existing [GermBasis](GermBasis.lean) powers,
space, rank positivity and independent trimming directly; the general
monomial independence and disjoint-field transfer are in Core FieldTheory.
[Transfer](RadixActions/Transfer.lean), [Representations](RadixActions/Representations.lean),
[Relations](RadixActions/Relations.lean), [ActionAlgebra](RadixActions/ActionAlgebra.lean),
and [ProductField](RadixActions/ProductField.lean) prove the existing field and
algebraic-independence transfer results. The existing rational and Galois pencil
arguments are integral parts of this proof. The actual Mahler-function,
Fredholm-series, and digit-specific claims remain in Results; this extraction
asserts no new product-field or transcendence result.
