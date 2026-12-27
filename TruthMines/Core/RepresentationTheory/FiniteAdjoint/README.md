# First adjoint cohomology of finite `SL₂`

This package computes the native first group cohomology of the trace-zero
adjoint representation over odd finite fields, including the exceptional
field of order five. The carrier is Mathlib's special linear matrix group
and special linear Lie algebra, with the genuine conjugation representation.
No abstract substitute for first cohomology, inertia restriction, or the
matrix group is used.

* [Cohomology.lean](Cohomology.lean): `adjointH1_eq_zero` proves the
  unconditional vanishing for every finite field of odd characteristic
  other than cardinality five, including the field of order three.
  The proof uses ordinary restriction-transfer on the actual upper root
  subgroup, cancels the torus part, and proves the remaining root coefficients
  are coboundaries.
* [ExceptionalFive.lean](ExceptionalFive.lean):
  `adjointH1Inertia5Equiv` computes the exceptional group as a one-dimensional
  `ZMod 5` vector space, with lower-left upper-transvection evaluation as
  its coordinate. A concrete polynomial crossed homomorphism attains that
  coordinate and is verified on actual subgroup generators, then on the
  whole group. Every field of order five is isomorphic to `ZMod 5`; the
  displayed equivalence uses this concrete representative. This is finite-group
  cohomology, not local or global Galois deformation duality.
* The restriction step directly uses the existing Core theorem
  `index_nsmul_eq_zero_of_finiteRestriction` in
  [FiniteCorestriction](../../NumberTheory/EllipticArithmetic/Cohomology/FiniteCorestriction.lean)
  and cancels the nonzero field scalar. No parallel transfer argument is added.

## Sources

- Henri Darmon, Fred Diamond, Richard Taylor, *Fermat's Last Theorem*,
  in *Current Developments in Mathematics, 1995*, Lemma 2.48
  (the vanishing assertion in the chapter).
  [Author text, Lemma 2.48](https://wstein.org/edu/Fall2003/252/references/darmon-diamond-taylor/Darmon-Diamond-Taylor-Fermats_Last_Theorem.pdf#page=82).
- Edward Cline, Brian Parshall, Leonard Scott, *Cohomology of finite groups
  of Lie type, I*, Publ. Math. IHÉS **45** (1975), 169–191,
  Theorem 4.2(c) (the A₁(5) adjoint case, pp. 184–185) and Table 4.5.
  [Canonical article](https://www.numdam.org/article/PMIHES_1975__45__169_0.pdf).
