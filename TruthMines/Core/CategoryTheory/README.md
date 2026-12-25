# Category-theory foundations

## Beck–Chevalley and descent

[DescentComparison](DescentComparison.lean) proves the Bénabou–Roubaud
comparison for a contravariant pseudofunctor into categories with chosen
adjunctions. It uses Mathlib's own `Pseudofunctor.DescentData` and
`Pseudofunctor.DescentDataAsCoalgebra` rather than a parallel notion of
descent. For any family of arrows into an object of a category with
pullbacks, the actual Beck–Chevalley base-change maps give an equivalence
if they are invertible on pullback squares.

* `baseChangeTransformation_eq_mate`: the base-change transformation is
  precisely the existing Mathlib mates correspondence applied to the
  pullback functors' coherence isomorphism.
* `coalgebraToDescentEquiv`, `descentCoalgebraEquivalence`,
  `chosenCechDescentCoalgebraEquivalence`: equivalences with the actual
  descent coalgebras, including the chosen double/triple-pullback Čech
  model. The inverse is computed by transposing the descent arrow on a
  pullback and applying the inverse base-change mate.
* `comparisonToDescentIso`, `cechDescentComonadComparisonIso`: the
  equivalences identify the actual comparison functors, not just their
  source and target categories.
* `effectiveCechDescent_iff_comonadic`: for a single arrow, ordinary
  effective descent is equivalent to the comonad comparison functor
  being an equivalence.

Reference: J. Bénabou and J. Roubaud, *Monads and Descent*, §1
([English translation](https://groupoid.space/books/vol4/jean.pdf)).
This is the dual (coalgebra) form of the comparison theorem. The theorem
is categorical; invertibility of the mates in specific geometric
situations, such as extension of scalars or sheaf pushforward, is a
separate hypothesis to check in those applications.

## Chosen adjunctions

[AdjointLift](AdjointLift.lean) lifts any pseudofunctor with chosen
adjunctions on its image 1-morphisms to Mathlib's bicategory `Adj` by
taking mates on 2-morphisms. `liftAdjoints_forget` recovers the original
pseudofunctor strictly, including its coherence data. This is used by
[faithfully flat module descent](../Algebra/ModuleDescent.lean), which
proves Stacks Project Proposition 35.3.9 (tag 023N) for the actual
extension-of-scalars pseudofunctor.
