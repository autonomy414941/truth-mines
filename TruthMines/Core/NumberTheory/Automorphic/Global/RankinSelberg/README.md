# The global equal-rank integral and its poles

**Theorem.** Over every number field and in every positive rank, the equal-rank integral of two rationally invariant functions, continuous on the norm-one group and with all square height moments, continues meromorphically, satisfies the Fourier functional equation, and has explicit signed residues at zero and one. It is not an Euler factorization.

**Reference.** H. Jacquet and J. A. Shalika, [On Euler products and the classification of automorphic representations I, §4, (4.1)–(4.4)](https://www.math.columbia.edu/~hj/On%20Euler%20products%20I.pdf#page=51): the Eisenstein kernel at one, the full-center integral, and its Petersson pole criterion in the right half-plane. The two-sided continuation, functional equation and residue at zero here follow from adelic Poisson summation for that kernel. We treat finite-order characters times imaginary powers of the norm, not every unitary Hecke character.

* [FullCenterPairing](FullCenterPairing.lean) identifies the meromorphic
  pairing away from its possible poles with integration over
  $Z(\mathbb A)\mathrm{GL}_n(F)\backslash\mathrm{GL}_n(\mathbb A)$.
  For two unitary central characters whose ratio is the finite-order Hecke
  character in the integral, the quotient integrand is exactly the product
  of the cusp form, the conjugate cusp form and the Eisenstein kernel.
  In particular a common central character need not have finite order.
  [CentralDisintegration](CentralDisintegration.lean) normalizes the
  norm-one idele class fiber to have Haar probability one and proves the
  disintegration. The measure on the full-center quotient is locally finite
  and invariant under translation by every adelic general linear matrix.
  The two quotient spaces are not identified. The compact fiber uses the
  [arithmetic norm-one idele class theorem](../../../Arith/NormOneIdeleClass.lean),
  also used by the toric compactification.
* [PairingContinuation](PairingContinuation.lean) proves meromorphic
  continuation, entire continuation for nontrivial finite-order character,
  and the inverse-transpose/Fourier functional equation. The analytic input
  is not an assertion of the functional equation:
  [RapidInput](RapidInput.lean) requires all weighted square moments on the
  rational norm-one quotient. It explains how compact support on the
  quotient or pointwise rapid decrease with absolute integrability supplies
  these moments. It does **not** infer arbitrary height moments from bare
  square integrability on a noncompact quotient.
* [PeterssonResidue](PeterssonResidue.lean) computes both residues. At zero the sign is negative and the test itself is evaluated at zero; at one its Fourier transform is evaluated at zero.
  The Hilbert inner product is conjugate in its first argument, so the
  coefficient for $f\overline h$ uses $\langle h,f\rangle$. For arbitrary
  Schwartz–Bruhat test, its Fourier value at zero and this inner product
  decide whether the pole is present. A nonzero diagonal Petersson vector
  with the standard test has a simple pole. Over every number field and in every positive rank, a compactly supported automorphic quotient test realizes nonzero residues at one and at the Fourier-dual zero boundary; such a test is not asserted cuspidal. Orthogonal pairs are entire.
* [RankOneCharacters](RankOneCharacters.lean) constructs the cuspidal vectors
  attached to any two finite-order idele-class characters. In rank one
  their normalized pairing is exactly Tate's scalar continuation on the
  whole plane, scaled by the actual quotient Haar mass. With the standard
  test its pole at one occurs if and only if the two characters are equal.
* [UnitaryTwist](UnitaryTwist.lean) also permits any real imaginary-norm
  parameter. It identifies the twist with the actual shifted Mellin kernel.
  Its poles are characterized at every spectral parameter by the two translated boundary points, the Petersson form and the two test values. This does not recover an arbitrarily assigned central character from the norm-one restriction.

For cuspidal vectors in rank at least two the Petersson corollaries assume the stated decay; no nonzero cuspidal witness is constructed in that range. A pole criterion for equivalence of two independently given representations is not asserted.

The compact-vector averaging is expressed separately from the analytic
kernel. Full global Whittaker unfolding (§4.5), Euler products, general
archimedean twists, the strong multiplicity-one theorem and converse
theorems are not consequences of this package alone.

The integrated numerator and initial height estimates are adapted from the
[MIT-licensed formalization](https://github.com/autonomy414941/truth-mines/blob/3c6fb717cd2b2e3564ee78ec2c31c21de7f97818/TruthMines/Core/NumberTheory/Automorphic/Global/RankinSelberg.lean).
