# Power-free polynomial values

- [MomentBounds](MomentBounds.lean): arithmetic moment and root-count bounds.
- [PeriodicCRT](PeriodicCRT.lean): periodic counts, Chinese remainder
  multiplicativity, and finite-prime modulus arithmetic.
- [EulerSieve](EulerSieve.lean): inclusion-exclusion, density, and power-free
  counts; `Free` is the existing all-prime predicate and `free_two` is its
  exact comparison with Mathlib's `Squarefree`.
- [ExactExtractionDefs](ExactExtractionDefs.lean): the exact maximal power
  factor, finite extraction count, and inclusion-exclusion mass, preserving
  the original integral-twist definitions.
- [ExactExtraction](ExactExtraction.lean): exact signed factorization,
  existence of the full power factor for nonzero values and nonzero
  exponents, finite-support sieve identity, summable extraction mass,
  and divisibility/uniqueness of the maximal square factor. The existing
  integral, rational, power-twist, and orbit-counting proofs consume these
  theorems directly.
- [BelyiDivisors](BelyiDivisors.lean): divisor estimates used in the
  distribution bounds.

- [IntegerBoxes](IntegerBoxes.lean): exact finite integer interval
  membership and cardinality.
- [BinaryForms](BinaryForms.lean): coprime rational representatives and
  evaluation of Mathlib's homogeneous polynomial; [BinaryFormMetrics](BinaryFormMetrics.lean)
  and [BinaryFormDirections](BinaryFormDirections.lean) give the existing
  real height and transverse-direction bounds.
- [BinaryFormResidues](BinaryFormResidues.lean) and [BinaryFormIntervals](BinaryFormIntervals.lean):
  integral residue/content reduction and real interval counts.
- [FiniteCounting](FiniteCounting.lean): the shared finite-subset covering,
  product/image and dyadic bounds used in the twist estimates.
