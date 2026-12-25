# Shintani norms on integral orders

This is the finite-order correspondence of
[Scholze, Proposition 2.1](https://www.math.uni-bonn.de/people/scholze/GLn.pdf#page=5)
at genuine unramified completions in Galois towers of number fields.
It applies to every matrix order in the completed integer ring, not merely
to the full matrix algebra with scalar principal congruences. The algebraic
theorems also allow any finite-free (possibly noncommutative) algebra over
the base integer ring.

Write `R` and `S` for the base and relative integer rings, `M` for the
order, and `I` for a two-sided ideal of finite index. The base integral group
is `Mˣ` and the relative group is the units of the scalar-extended order.
Their congruence kernels are the units congruent to one in the actual
quotients, on the relative side using the image of the tensored ideal.

- [FiniteQuotient.lean](FiniteQuotient.lean):
  `finitePlaceMatrixOrderNorm` gives the correspondence on the two native
  quotient groups. Their isomorphisms to the finite unit groups transport
  the true coefficient Frobenius and scalar inclusion. The residue-degree
  power of Frobenius is the identity on the native quotient. The equivalence
  is characterized by ordinary conjugacy of the ordered Frobenius product
  to the extended base class; matching stabilizers are isomorphic as groups.
- [FiniteCounting.lean](FiniteCounting.lean) gives normalized finite class
  weights and conditional averages on finer reduction fibres, without
  assigning the same unnormalized Haar mass to the two kernels.
- [CompactNorm.lean](CompactNorm.lean):
  `finitePlaceCompactOrderNorm_eq_mk_iff` characterizes the integral norm
  class by conjugacy in the actual relative integral group.
  `finitePlaceCompactOrderNorm_allFiniteReductions` gives compatibility
  with every finite-index two-sided ideal. The
  `finitePlaceCompactOrderNorm_nativeQuotient` bridge uses the
  original unit quotient with the scalar factor on the left.
- [PrincipalBridge.lean](PrincipalBridge.lean) identifies the finite
  matrix-algebra norm with the existing principal-congruence norm under a
  canonical bijection of their twisted classes.
- [Examples.lean](Examples.lean): `iwahoriCompactOrderNorm_atAmbientDepth`
  specializes to matrices upper triangular modulo the maximal ideal and uses
  entrywise ambient congruences, not just scalar multiples of the order.
- [HaarCoset.lean](HaarCoset.lean):
  `finitePlaceCompactOrderNorm_kernelIntegral` identifies the Haar
  averages on matched coarse congruence cosets for any real class test
  factoring through a finer finite quotient, using probability Haar on
  each kernel and the native Borel structures. The relative integrand uses
  the compact norm itself, followed by the finer reduction. This is the
  finite-quotient case of [Scholze, Corollary 2.3](https://www.math.uni-bonn.de/people/scholze/GLn.pdf#page=6),
  not the upgrade to all locally integrable class functions.

The proof reuses the actual equivariant congruence normal basis and
commutative polynomial norm of the
[principal-congruence development](../Congruence/README.md).
The regular polynomial action, unit lifting, and tensor quotient keep the
noncommutative order and its two-sided ideals throughout. Finiteness and
compactness recover genuine integral conjugacy from the congruence tower.
The Haar assertion pushes invariant probability to exact normalized
counting in the finite groups and uses the finite fibre identity.

External work includes [O'Desky's integral centralizing norm root](https://andrewodesky.com/rh/lean/UpperTheory.Gal.InertialTypesAlt.L.goodDelta/),
the [field-valued separable stabilizer theorem](https://andrewodesky.com/rh/lean/UpperTheory.V.Z.Tf.Orb.twCentImg_holds/),
and [orbital transfer near the identity](https://andrewodesky.com/rh/lean/UpperTheory.ConvolutionTheory.Loc.nearUp/).
The first is a genuinely related ingredient; the latter two have different
ambient groups and regularity or support requirements. The interface here
uses arbitrary finite-index two-sided ideals in integral orders, and exact
compact-kernel averages. It does not claim ambient orbital-integral
matching, base-change lifting of representations, or global cyclic descent.
