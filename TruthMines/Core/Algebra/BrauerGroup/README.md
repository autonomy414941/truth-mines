# Central simple algebras and the Brauer group

This directory develops the usual multiplicative Brauer group on the
native `CSA`, `IsBrauerEquivalent`, and `BrauerGroup` declarations of
Mathlib. A central simple algebra is a finite-dimensional unital
algebra over a field, with no proper nonzero two-sided ideals and
center equal to the scalar field. The quotient uses the existing
matrix-stabilization relation, not another definition of similarity.

## Mathematical content

* `Enveloping.lean`: the canonical action of the enveloping algebra
  on the underlying vector space identifies
  `A ⊗[K] Aᵐᵒᵖ` with the algebra of all linear endomorphisms
  of `A`. The proof uses Jacobson density on the actual simple
  bimodule and computes its linear commuting endomorphisms.
* `AzumayaTensor.lean`: the native Azumaya condition is equivalent
  to finite-dimensional central simplicity over a field. The
  tensor product of two central simple algebras is central simple.
  The proof factors the canonical enveloping action through the
  endomorphism tensor isomorphism.
* `Group.lean`: tensor product, the field, and the opposite algebra
  induce multiplication, identity, and inverse on the native Brauer
  quotient. Matrix stabilization is checked via genuine matrix
  algebra isomorphisms.
* `BaseChange.lean`: arbitrary field extension preserves central
  simplicity, induces the usual group homomorphism, and is compatible
  with identity and composition. Over an algebraically closed field
  the group is trivial, and every finite central simple algebra has
  square dimension over its scalar field.

## References

* Gille–Szamuely, *Central Simple Algebras and Galois Cohomology*,
  first edition, Construction 2.4.6 and Proposition 2.4.8.
  [Chapter 2](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=45).
* Stacks Project, [Sections 11.4–11.5](https://stacks.math.columbia.edu/tag/074J):
  Lemmas 11.4.8–10, Definition 11.5.2 and its scalar-extension
  functoriality, Lemmas 11.5.3–4.

The results concern all fields and all native finite-dimensional
central simple algebras; there are no splitting-field or
characteristic restrictions. The quotient-level constructions are
on the same-universe native Mathlib `CSA.{u,u}`. The enveloping, tensor, scalar-extension and square-dimension theorems
are universe-polymorphic. The endomorphism comparison applies to arbitrary
finite-dimensional vector spaces, not just algebras. This
chapter does not assert the separate Galois-cohomological
classification or the Skolem–Noether theorem.
