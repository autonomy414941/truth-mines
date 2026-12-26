# Reduced characteristic polynomial, norm and trace

Reference: Gille–Szamuely, *Central Simple Algebras and Galois
Cohomology*, first edition,
[§2.6, Proposition 2.6.2 (pp. 38–39)](https://www.math.ens.psl.eu/~benoist/refs/Gille-Szamuely.pdf#page=52).
The construction applies to every finite-dimensional central simple
algebra over every field, without assuming the field infinite,
perfect or algebraically closed.

## Genuine splitting models and Galois descent

`splitMatrixHom` is the actual ground-field algebra homomorphism
obtained by scalar extension and a splitting isomorphism
`E ⊗[K] A ≃ₐ[E] Matrix (Fin n) (Fin n) E`.
In `SplitMatrixInvariants.lean`, an automorphism of the field acts on
the scalar-extension factor of the tensor algebra. Transporting this
action and comparing with entrywise coefficient action gives an
algebra automorphism over the splitting field, hence a single
conjugating matrix by the adopted Skolem–Noether theorem. This
conjugator works simultaneously for the images of all elements.

`SplitMatrixBaseChange.lean` identifies the entrywise behavior of
the adopted genuine matrix scalar-extension equivalence on elementary
tensors. The existing `extendSplitting` construction is exposed
rather than duplicated. The resulting formula, together with
Skolem–Noether, compares characteristic polynomials over further
extensions.

`ReducedCharpoly.lean` uses the adopted existence of a genuine
finite Galois splitting field and the Mathlib characterization of
the base field by fixed points. All coefficients of a split
characteristic polynomial descend via `Polynomial.lifts`.
Comparison with another splitting model is made over the algebraic
closure of that other field, into which the chosen finite algebraic
splitting extension embeds. The two actual extended models agree up
to inner conjugation. Thus `existsUnique_reducedCharpoly` establishes
the choice-independent polynomial characterized by **all** splitting
models, not an arbitrary polynomial satisfying a necessary identity.
The main API is `reducedCharpoly` and `reducedCharpoly_map`, together
with its monicity and exact degree.

## Reduced norm and trace

`ReducedNorm.lean` defines reduced norm and trace as the signed
constant and negative penultimate coefficients respectively.
`reducedNorm_map` and `reducedTrace_map` identify these maps with the
ordinary determinant and trace in every actual model. The norm is
multiplicative and the trace is linear. For Proposition 2.6.2,
invertibility of a split matrix is detected by its determinant.
Conversely, when that matrix is a unit, faithful scalar extension
makes left multiplication by the original algebra element injective.
Finite-dimensionality makes it surjective, so the element is a unit
in the original algebra. This proves
`isUnit_iff_reducedNorm_ne_zero`. The original algebra also satisfies
its reduced characteristic polynomial (`aeval_reducedCharpoly`).

`ReducedInvariantBaseChange.lean` gives the same invariants after
arbitrary field scalar extension, using an actual common splitting
model, with no separability or algebraicity condition on the
extension.

## Homogeneous reduced norm forms

`ReducedNormForm.lean` forms the actual generic matrix
`∑ i, X i • M_i`, using the splitting matrices of any finite
family of algebra elements. The determinant is homogeneous of degree
`n`, via the determinant expansion and the native homogeneous
polynomial algebra. The same conjugating matrix works over the
polynomial ring, so the determinant itself (not merely its evaluation
function) is Galois fixed and descends coefficientwise. Hence
`exists_homogeneous_reducedNormForm` yields a homogeneous polynomial
representing the reduced norm on coordinates even over finite base
fields. For a basis of a division algebra this is the genuine norm
form of degree the square root of the vector-space dimension.

These results supply the reduced-norm input for the classical
vanishing of Brauer groups of C1 fields. No C1 or Tsen theorem is
asserted in this package.
