# Ringed-site cohomology and finite or adic coefficients

For a commutative ring sheaf on a site whose native abelian and
module sheaf categories have enough injectives, `moduleCohomologyEquiv`
identifies Ext from the
actual unit module with cohomology of the underlying abelian sheaf in
every nonnegative degree. No terminal object or torsion-freeness of
the coefficient ring is required. The site object, site morphism and
coefficient universes are independent; the native equivalence of
module-sheaf categories with a small model proves their Grothendieck
abelian property on essentially small sites. The existing dense
module-sheaf equivalence with the essentially small affine étale
basis proves the same for actual modules on the small étale site.
Forgetting commutative rings preserves any existing limit, irrespective
of the diagram object universe, so the actual ring-valued sheaf
also exists without raising the ordinary small étale coefficients.
The comparison is the exact forgetful functor on Ext
precomposed with the canonical integer-to-unit map. It is natural in
the coefficient module, commutes with connecting homomorphisms, and
agrees with global-section evaluation in degree zero.

The comparison over each site object U is also proved, when the site is
locally small in the coefficient universe.
`moduleSectionsGeneratorHomEquiv` identifies the free module sheaf
on Mathlib’s native `shrinkYoneda.obj U`, using `shrinkYonedaEquiv`, with the representing object
for actual sections over U. `moduleObjectCohomologyEquiv` identifies
its Ext with the Ext defining abelian cohomology over U. When
coefficients occupy the site hom universe,
`moduleObjectCohomologyEquiv_native` has exactly Mathlib's existing
`Sheaf.H'` as target, and the unlifted representable free module has
its actual section-representing universal property. These give both
global and object-local comparisons in Stacks Lemma 21.12.4.

The proof establishes `ext_forget_injective_vanishes`: positive Ext
from any pointwise torsion-free abelian sheaf to the underlying
abelian sheaf of an injective module sheaf vanishes. The canonical
comparison is deduced by dimension shifting. The induction uses the
native sheafification adjunction and the existing diagram scalar
extension, preserving a monomorphism whenever its quotient is
torsion-free. It does not require flatness of the coefficient rings.

`adicCommRingSheaf` is the actual ring sheaf of continuous functions on
the pro-étale site, whose underlying coefficient sheaf is the one
already used by the native cohomology groups.
`adicRingCohomologyEquiv` applies the comparison in every degree to
any topological commutative ring, including discrete `ZMod (ℓ^n)`,
integral and rational ℓ-adic coefficients.

References: Stacks Project, Cohomology on Sites,
[Stacks Lemma 21.12.4](https://stacks.math.columbia.edu/tag/03FD);
Bhatt–Scholze, *The pro-étale topology for schemes*, Lemma 4.2.12 and
Definition 6.8.1. No cup product, graded-commutativity, cycle-class or
duality theorem is claimed here.
