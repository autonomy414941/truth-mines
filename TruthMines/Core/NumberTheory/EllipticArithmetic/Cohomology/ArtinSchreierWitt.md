# Artin–Schreier–Witt theory

For every field K of characteristic p and every length n, this package
proves the canonical continuous Galois cohomology isomorphism

  W_n(K)/(F−1)W_n(K) ≃ H¹(K, Z/(p^n)),

using the genuine truncated p-typical Witt vectors. It identifies the
isomorphism with the canonical connecting homomorphism, including the
root-cocycle formula and every coefficient reduction m ≤ n.

## References and scope

- E. Witt, *Zyklische Körper und Algebren der Charakteristik p vom Grad
  p^n*, J. Reine Angew. Math. 176 (1937), 126–140,
  [§5](https://maths-people.anu.edu.au/~borger/classes/copenhagen-2016/references/Witt-original.pdf#page=10),
  especially Satz 11 and the characteristic-p Witt equations preceding
  Satz 12. The latter gives the classical field-extension classification.
  Here the cohomological Artin–Schreier–Witt theorem is formalized.
- Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
  first edition, Remark 4.3.13(2), points out the Witt generalization
  of the Artin–Schreier isomorphism in Proposition 4.3.10.

The result is independent of perfectness, finite field degree, and
finite-dimensionality of any ambient field. All finite Witt lengths,
including zero, are covered. The representation/cohomology universes
follow the existing native continuous cohomology implementation.
This is not a claim of the full field-extension lattice classification
or of an infinite, topological Witt-vector comparison.

## Modules and principal declarations

- [ArtinSchreierWittTruncation.lean](ArtinSchreierWittTruncation.lean):
  directly reuses the existing `WittPacking.map` and `coeff_map`
  (generalized in place to arbitrary source and target universes),
  proves their functorial and truncation properties, truncated Verschiebung, and the
  first coordinate ring map preserving actual Witt arithmetic.
  `truncatedVerschiebung_exact` proves the exact length filtration.
- [ArtinSchreierWittRepresentation.lean](ArtinSchreierWittRepresentation.lean):
  `truncatedWittFiltration_shortExact` gives the same exact sequence
  in native discrete Galois representations; all orbit maps are
  locally constant for the Krull topology.
- [ArtinSchreierWittFrobenius.lean](ArtinSchreierWittFrobenius.lean):
  true Frobenius and Frobenius difference on the truncations.
  `truncatedWittDifference_surjective_of_base` and
  `truncatedWittDifference_exact_of_base` prove the full lifting
  through the filtration; the constant ring is identified by the
  existing isomorphism W_n(F_p) ≃ Z/(p^n).
- [ArtinSchreierWittInvariants.lean](ArtinSchreierWittInvariants.lean):
  `truncatedWittBaseInvariantsEquiv` identifies the invariant
  Witt module with the actual base-field Witt ring, and the constant
  inclusion and Frobenius difference are equivariant maps.
- [ArtinSchreierWittAcyclic.lean](ArtinSchreierWittAcyclic.lean):
  `truncatedWittGaloisCohomology_succ_subsingleton` proves acyclicity
  in every positive degree, for every Galois extension and length,
  using the adopted additive Hilbert 90 and the native long exact
  sequence along the Verschiebung filtration.
- [ArtinSchreierWittH1.lean](ArtinSchreierWittH1.lean):
  `artinSchreierWittSequence_shortExact`,
  `artinSchreierWittH1Equiv`,
  `artinSchreierWittH1Equiv_mk`, and
  `artinSchreierWittH1Equiv_cocycle` are the actual exact sequence,
  canonical cohomology isomorphism, and its connecting and root
  computations. No cohomology vanishing or exactness of the Witt
  sequence is assumed in these headline declarations.
- [ArtinSchreierWittNaturality.lean](ArtinSchreierWittNaturality.lean):
  `artinSchreierWittSequenceReduction` and
  `artinSchreierWittH1Equiv_reduction` give naturality for the true
  reduction of cyclic coefficients and Witt truncation.

The proof reuses the existing coefficientwise truncated-ring map in
`WittPacking`; its original implementation is unchanged, with only
source and target universes generalized. No duplicate map definition or
coefficient lemma remains. The proof uses the native Witt-vector operations and their
truncations, the existing prime-field Witt comparison, the existing
continuous representations, exact sequences and connecting map,
and the adopted additive Artin–Schreier theorem. For arbitrary
characteristic-p base fields, the separable closure supplies exactly
the roots needed in length one; the filtration lifts the solutions
to every length. The same filtration propagates positive-degree
acyclicity. No perfect-field or algebraically closed replacement
for the separable closure is used.
