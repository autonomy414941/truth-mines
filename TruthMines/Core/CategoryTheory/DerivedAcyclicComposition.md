# Leray's acyclicity lemma and the general Grothendieck composition theorem

## Source and exact scope

- Stacks Project, Lemma 13.16.7 (Leray's acyclicity lemma,
  [015E](https://stacks.math.columbia.edu/tag/015E)): a bounded-below
  complex of right acyclic objects computes the total right derived
  functor. Here the categories are arbitrary abelian categories and
  the source has enough injectives, which gives the everywhere-defined
  native right derived functor on the bounded-below derived category.
- Stacks Project, Lemma 13.22.1
  ([015M](https://stacks.math.columbia.edu/tag/015M)):
  the canonical derived-composition comparison is an isomorphism
  if and only if the first functor sends each injective object to an
  object right acyclic for the second functor.
- The resulting Grothendieck spectral sequence
  (Stacks 13.22.2, [015L](https://stacks.math.columbia.edu/tag/015L))
  has the actual E₂ terms R^p G(R^q F(A)), converging to
  R^{p+q}(G ∘ F)(A), with its finite filtration. This replaces the
  stricter injective-preserving hypothesis in the existing application.

RightDerivedAcyclic is the standard definition using the canonical
localization comparison at the degree-zero complex. In particular,
it does not stipulate a new vanishing axiom, and does not require that
the image itself be injective.

## Main declarations

- computesRightDerived_of_boundedBelow: every actual bounded-below
  complex of right acyclic objects computes the native right derived
  functor, through the canonical homotopy localization transformation.
- rightDerivedPlusUnit_isIso_iff_computes: comparison with the actual
  cochain localization unit. This uses Mathlib's existing unit-app
  formula, including the genuine associator and quotient isomorphisms.
- derivedCompComparison_isIso_iff_acyclicImage: the two directions
  of the classical criterion for the existing Core
  DerivedLocalization.derivedCompComparison (not a new competing
  comparison).
- derivedCompAcyclicIso: the actual derived-composition isomorphism,
  whose forward map is precisely the existing canonical comparison.
- derivedGrothendieckAcyclicAbutmentIso and
  derivedGrothendieckAcyclicFiltration_finite extend the existing native
  Grothendieck spectral object to the ordinary composite with its finite
  filtration. The existing E₂ formula and first-quadrant graded page
  stabilization are reused.

## Mathematical proof

BrutalTruncationSplit constructs the natural inclusion and projection
of Mathlib's actual stupid truncations, the exact complementary short
complex, and its splitting in each degree. The canonical connecting
chain map of the native degreewise-split short complex gives the actual
distinguished homotopy triangle. BoundedBrutalTruncation lifts that
triangle to the genuinely bounded-below homotopy category and proves
its distinguishedness through the native quotient and inclusion
functors with their shift comparison isomorphisms.

DerivedAcyclicObjects uses the localization transformation between the
two genuine triangulated functors. Its objectwise isomorphism condition
is stable under isomorphisms, zero objects, shifts, and extensions in
distinguished triangles. BoundedAcyclicComplex proves the finite-length
case by integer-support induction, including the empty complex and the
single-degree base.

BoundedBelowAcyclicComplex then proves the entire acyclicity lemma:
for each degree n, the canonical comparison on the upper brutal
truncation at n+1 is an isomorphism by the finite case. The removed
lower brutal tail starts in degree n+2. Its underived and derived
calculations have vanishing cohomology in degrees n and n+1 by the
existing lower-connectivity theorem. The actual maps in the two
distinguished triangles give an isomorphism comparison in degree n,
and detection of isomorphisms by all derived cohomologies gives the
canonical total comparison isomorphism.

DerivedAcyclicComposition evaluates the existing canonical comparison
on an injective resolution of an arbitrary bounded-below object. Its
first-functor image consists of right acyclic terms for the second
functor, so Leray's lemma supplies the missing comparison. Conversely
evaluate the canonical comparison on the degree-zero complex of any
injective object, where the other localization units are isomorphisms.
The canonical composition factorization forces the second localization
unit to be an isomorphism on the first-functor image, precisely the
right acyclicity condition. Thus the full equivalence, not only its
sufficient direction, is established.

No restriction to finite-support inputs, finite diagrams of objects,
or injective-preserving functors remains in the theorem.
