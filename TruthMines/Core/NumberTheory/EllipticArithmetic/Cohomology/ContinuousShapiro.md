# Continuous Shapiro and transfer

This package proves the open-subgroup case of continuous Shapiro's
lemma and the corestriction-restriction identity in all nonnegative
cohomological degrees. The group is a compact locally compact
topological group (in particular any profinite group), the subgroup is
an actual open subgroup, and the coefficient ring and modules have
discrete topology. No normality, trivial-action, finite-coefficient,
or degree bound is required. When the original representation has
locally constant orbits, the coinduced representation does as well
(`openCoinduced_orbit_locallyConstant`).

## Sources and declarations

* Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*,
  2nd edition, I, Proposition 1.6.4 (Shapiro's lemma; open-subgroup
  case): `continuousShapiroEquiv` and `continuousShapiroEquiv_apply`.
  See also Poonen, *Rational Points on Varieties*, Lemma 1.4.5.
* Milne, *Class Field Theory*, Chapter II, Proposition 1.11
  (Shapiro's lemma), Example 1.29 and Proposition 1.30 (corestriction
  and the index identity): continuous version
  `continuousCorestriction` and
  `continuousCorestriction_restriction`.
  [Author's notes](https://www.jmilne.org/math/CourseNotes/CFT.pdf).
  See also Neukirch–Schmidt–Wingberg, I, Proposition 1.6.5
  (corestriction via Shapiro).

## Native models and construction

The coinduced module is the existing `Rep.coind` for the subgroup
inclusion. Its counit is evaluation at the identity.
`continuousShapiroCochainMap` and `continuousShapiroMap` are precisely
the existing continuous cohomology restriction and coefficient
maps, not a replacement cohomology functor. The forward linear
equivalence applies that map (definitionally).

The proof compares actual continuous homogeneous cochains with
locally constant equivariant tuple functions, using the existing
`NativeBar.resolutionEval`, `resolutionHomeomorph`, and differential
formula generalized in the finite-quotient colimit development. On
tuples, evaluating at one and reconstructing by translation identifies
coinduced cochains with subgroup-equivariant cochains on the ambient
group. An open subgroup has a finite right-coset quotient; choosing a
normalized section yields a continuous subgroup-equivariant retraction.
The simplex prism supplies the actual simplicial homotopy from its
composite with the inclusion to the identity, and the standard
simplicial-to-chain-homotopy construction gives the cochain homotopy.
Thus the native restriction-and-evaluation map is a cohomology
isomorphism in every degree.

For transfer, `openCoinducedTrace` is the finite coset sum of
the translated values of the coinduced function, independent of the
representatives and equivariant by permutation of the cosets.
Its composite with the existing adjunction unit is multiplication by
the actual subgroup index (`openCoinducedTrace_unit`).
Applying the native cohomology maps and the inverse of Shapiro gives
the cohomological transfer; the index identity is proved via the
native map's composition and additivity.

Mathlib already provides ordinary (noncontinuous) group cohomology
Shapiro, algebraic coinduction, and the continuous cohomology
resolution and maps. This proof is built on those and the existing
Core evaluation and comparison APIs rather than implementing new
group cohomology or coinduction objects. Scope is the open-subgroup
case; no claim is made for arbitrary closed subgroups, cup product
compatibility or the full Mackey formula.
