# Finite étale Galois theory over a field

Foundation track 12, item 2. This package formalizes the finite étale
fundamental-group equivalence over an arbitrary field and its interface with
the small étale site. It uses Mathlib's actual `CommAlgCat.FiniteEtale`,
`AlgebraicGeometry.Scheme`, `Scheme.AffineEtale` and `ContAction FintypeCat`
categories. All Galois actions use the Krull topology.

## Main results

* [GaloisFiber.lean](GaloisFiber.lean): Each homomorphism from a finite
  product of fields to a field factors uniquely through one component. All
  embeddings of a subfield of the separable closure extend to automorphisms;
  the stabilizer of an embedding of a field is the fixing subgroup of its
  field image. The geometric fibre of a finite étale algebra has open
  stabilizers, and its maps separate the algebra's elements.
* [GaloisDescent.lean](GaloisDescent.lean): Evaluation gives an algebra
  isomorphism from a finite étale algebra to the equivariant functions on
  its geometric fibre. For an arbitrary Galois set the equivariant
  function algebra is the product of the fixed fields of its orbit
  stabilizers.
* [FiniteGaloisSets.lean](FiniteGaloisSets.lean): If the set is finite and
  the action continuous, those fixed fields are finite separable, and the
  descent algebra is genuinely finite étale. The natural evaluation is a
  bijection from the original set to the geometric points of that algebra.
* [FiniteEtaleEquivalence.lean](FiniteEtaleEquivalence.lean):
  `finiteEtaleGaloisEquivalence` proves
  `(CommAlgCat.FiniteEtale K)ᵒᵖ ≌ ContAction FintypeCat (Ω ≃ₐ[K] Ω)`
  for every separable closure `Ω` of `K`. Its functor is the actual
  algebra-homomorphism fibre; the forgetful finite-set functor is Mathlib's own
  `FiniteEtale.fiber K Ω`. The inverse is equivariant-function descent
  with pullback on morphisms and natural evaluation isomorphisms.
* [FiniteEtaleSchemes.lean](FiniteEtaleSchemes.lean):
  `finiteEtaleSchemeGaloisEquivalence` gives the corresponding equivalence
  for genuine finite étale schemes over `Spec K`. The fibre of any such
  scheme is identified with the actual morphisms `Spec Ω ⟶ X` over
  `Spec K`, naturally in the scheme and equivariantly for precomposition
  by the spectra of Galois automorphisms.
* [FieldAffineEtaleSite.lean](FieldAffineEtaleSite.lean):
  `affineEtaleOverField_isFinite` proves that every affine étale scheme
  over the field is finite. `affineEtaleGaloisEquiv` identifies the native
  small affine étale site with finite continuous Galois sets; for perfect
  base fields `affineEtaleAbsoluteGaloisEquiv` uses exactly
  `Field.absoluteGaloisGroup K`, also used by the absolute Galois
  cohomology of the elliptic arithmetic infrastructure.
* [FieldEtaleCovers.lean](FieldEtaleCovers.lean):
  `fieldEtale_cover_iff_geometric` identifies covers in the small étale
  site of a field with jointly surjective families on its geometric
  fibre, without imposing finiteness on the schemes. For the native
  affine étale site, `affineEtale_cover_iff_galois` proves that covering
  families correspond exactly to jointly surjective equivariant maps under
  the Galois equivalence.

The construction works also over imperfect fields: the main theorem
uses a separable closure, not a putative identification of the fixed
field inside an algebraic closure. Empty finite étale schemes and empty
finite Galois sets are admitted.

The correspondence of covers supplies the site-level input for the
comparison of étale sheaves with discrete Galois modules. This package
does not yet claim that sheaf comparison, higher cohomology of fields,
smooth/proper base change, Poincaré duality, or cycle-class maps.

## References

* Stacks Project, [Tag 03QR, Lemma 58.2.2](https://stacks.math.columbia.edu/tag/03QR):
  schemes étale over a point and continuous discrete Galois sets.
* Stacks Project, [Tag 0BNE, Lemma 58.6.3](https://stacks.math.columbia.edu/tag/0BNE):
  the finite étale fundamental group over a field.
* Stacks Project, [Section 59.56](https://stacks.math.columbia.edu/tag/03QW):
  the Galois interpretation of étale sheaves over a field.
