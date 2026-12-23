# Cassels–Tate foundation: local invariant work in progress

This is a preservation and pre-submission review snapshot, not a completed theorem or a proposed contribution. It uses genuine continuous Galois cohomology, actual field-unit actions and finite local towers. Sources are outside the main formalization module globs.

## Latest preserved checkpoint

The actual scalar defect of the three left-additivity line classes, its
restriction at each completion, and its zero total invariant now yield
`CasselsTateLeftSumScratch.corrected_left_lineSum_add`. This is the
same-stage geometric addition on the existing Weierstrass point classes.
The grounded choice comparison and the bilinear alternating interface
in `CasselsTateChoiceUniquenessScratch.lean` and
`CasselsTatePairingScratch.lean` have author kernel checks with precisely
the standard three axioms. Both files still take their clearly stated
finite-stage inflation stability input. The unconditional all-place
bridge is not included in this checkpoint. The source archive has not
had an independent cold replay. No Ready submission is implied.

The actual finite-stage map and its two completion evaluation
formulas are now also archived in
`CasselsTateNativeNormalizerTowerScratch.lean`. These formulas use
casts along equalities of places rather than an inferred equality of
large cohomology presentations. Both finite and infinite normalization
views, the genuine map, its exact finite and infinite pointwise
descriptions, and the finite normalizer comparison pass the kernel
with the standard three axioms. The arithmetic component of the
all-place finite-sum preservation has also been author-checked.
The full geometric-residue comparison and the unconditional terminal
pairing are not part of this archive checkpoint.

Kernel-checked milestone entry points are the finite-stage inflation maps, their exhaustiveness for absolute continuous degree-two cohomology, the bound for finite relative degree-two cohomology, the actual local ramification degree identity, the valuation description of the finite unramified invariant, and the true Frobenius restriction rule. The relevant top-level source files are listed below with their scope:

- `CasselsAbsoluteFiniteH2InflationScratch.lean`: injection and exhaustiveness by actual finite Galois stages.
- `CasselsPadicRelativeH2SizeScratch.lean`: finite relative degree bound in arbitrary finite Galois towers.
- `CasselsLocalRamifiedUnramifiedBaseChangeScratch.lean`: matching relative degree and actual uniformizer exponent.
- `CasselsUnramifiedRelativeInvariantScratch.lean`: valuation modulo degree in finite unramified relative cohomology.
- `CasselsUnramifiedFrobeniusRestrictionScratch.lean`: actual restriction of Galois automorphisms and the residue-degree power rule.
- `CasselsTransportedSubgroupEvenScratch.lean`: comparison of native restriction with the index-power generator.

Further kernel-checked milestones:

- `CasselsPAdicInflatedUniformizerScratch.lean`: the actual finite Galois compositum, restriction of inflation and vanishing of every inflated class from the degree-matched unramified stage over the upper field.
- `CasselsH2ActualGaloisTowerScratch.lean`: the native finite Galois-tower inflation–restriction exact sequence, with Hilbert 90, and the square used in the compositum.
- `CasselsAbsoluteStageInflationNaturalityScratch.lean`: inflation from finite stages commutes with passage to the genuine absolute continuous classes.
- `CasselsUnramifiedRationalInvariantScratch.lean`: the finite valuation evaluation, including the uniformizer generator and the positive normalization in rational numbers modulo integers.

- `CasselsPAdicRelativeInflationImagesScratch.lean`: equality of the two actual inflated images in the common field-unit cohomology (the finite comparison in Milne III, Proposition 1.8).
- `CasselsBarH2CarryClassScratch.lean`: explicit positive carry normalization in the bar complex and the finite coordinate bijection, under the already established cyclic cardinality formula and uniformizer evaluation. The group coordinate is oriented by the chosen generator.

The absolute-stage comparison now also passes a kernel check:

- `CasselsPAdicAbsoluteUnramifiedCoverScratch.lean`: every genuine absolute continuous H² class of field units has a representative inflated from an actual finite unramified stage, with the two algebraic-closure models compared through finite stages.
- `CasselsAbsoluteUnitRestrictionScratch.lean`: actual continuous restriction using the native absolute Galois group homomorphism and the real inclusion of algebraic-closure units.
- `CasselsBarH2InflationScratch.lean`: inflation preserves the bar invariant under the specified generator and valuation compatibilities; `CasselsPAdicLiftBarOrderScratch.lean` checks the actual local coefficient valuation and uniformizer value.

The arithmetic normalization and actual unramified transition now pass targeted kernel checks:

- `CasselsPAdicBarInvariantValueScratch.lean`: an actual base uniformizer carry has invariant (1/n) in degree (n), with arithmetic Frobenius; the stage invariant is injective.
- `CasselsPAdicBarTransitionScratch.lean`: actual included unramified stages have exactly equal oriented invariants after their native H² inflation. The residue generator and order are compared in the actual common algebraic closure.
- `CasselsBarH2RestrictionScratch.lean`: at the finite bar-complex level, restriction along a subgroup of index (f) with coefficient valuation scaling (e) multiplies the rational class by (ef). The integer correction to the raw sum need not vanish as an integer.

The intended downstream use is the Cassels–Tate residual construction on the existing elliptic-curve cohomology. The following additional entry points are kernel-checked:

- `CasselsPAdicAbsoluteInvariantGlueScratch.lean` and `CasselsPAdicAbsoluteBrauerExistenceScratch.lean`: the actual absolute continuous field-unit H² of a finite p-adic intermediate field is isomorphic to rational numbers modulo integers, by gluing the arithmetic-positive charts into the genuine absolute cohomology type.
- `CasselsPAdicInvariantChoicesScratch.lean`: the finite stage formula is independent of the uniformizer and absolute Frobenius lift.
- `CasselsNativeTwoCochainNaturalityScratch.lean`: the ordinary continuous H² map acts on the actual inhomogeneous representatives by pullback and the equivariant coefficient map. `CasselsInnerActionH2Scratch.lean` gives the locally constant primitive for simultaneous inner conjugation and coefficient action.

Closure-model independence, the actual absolute restriction degree formula, and the full Cassels–Tate construction remain separate. In particular, the finite bar formula is not yet an absolute restriction theorem. There is no claim here of global degree-three vanishing, choice independence of Cassels–Tate, or a new local invariant theorem. See [Milne, Class Field Theory, ch. III](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=109). Prior Lean source already states the [local invariant](https://n-yamaguchi-0729.github.io/NYLL/modules/Nyll.ClassFieldTheory.LocalClassFieldTheory.Brauer.LocalInvariant/) and the [global exact sequence](https://github.com/n-yamaguchi-0729/NYLL/blob/62bbd45d58434d117905b0afd54fd487db8dd101/Nyll/ClassFieldTheory/GlobalClassFieldTheory/Brauer/HasseNoether.lean#L172); this branch does not incorporate that library or claim novelty for those theorems.

## Direct Cassels–Tate comparisons

The fixed-level residual at every actual finite and infinite completion,
its finite support, and the resulting invariant sum are preserved in
`CasselsFullResidualSupportScratch.lean` and
`CasselsFixedLevelInvariantSumScratch.lean`. In
`CasselsPrimitiveCorrectionScratch.lean`, shifting the primitive by a
global cocycle changes each genuine residual by minus its actual
localization. Thus the finite sum is unchanged when the global
reciprocity identity applies to that global class. This is not a new
proof of global reciprocity.

`CasselsMixedLevelDescentScratch.lean` checks the correction for a right
Kummer change and the change-of-level comparison. The outstanding
right-hand term is the cup of two local squared-level Kummer classes.
`CasselsSplitThetaDefectScratch.lean` checks the three noncommutative
identities for the proposed diagonal argument, including its orientation
and the exact local correction, not just its multiple by two.

For the actual elliptic diagonal one can work at an even common level m,
put n=m², twist the product of closure units and E[2n] by the true
Weil pairing, and quotient by the central embedded E[2]. The commutator
descends to e_n. The preimage E[2m] of E[m] splits the extension by the
quadratic sign on the four-element E[2] applied to m times a lift.
At a completion a 2n-Kummer lift of an n-Kummer class identifies its
theta obstruction with a self Weil cup, killed by the actual Kummer
orthogonality theorem. This construction follows the framework in
[Morgan–Smith, Definition 5.19, Example 5.20 and Theorem 5.10](https://arxiv.org/abs/2103.08530).
Specialization to the genuine Weil pairings, global degree-three
vanishing, and the final pairing are not claimed by this snapshot.


`CasselsNativeThreeRepresentationScratch.lean` constructs the actual
absolute continuous H³ class of a locally constant three-cocycle.
`CasselsNativeThreeCoboundaryConverseScratch.lean` proves that zero of
that native class gives a locally constant two-cochain whose
inhomogeneous differential is the original cocycle. It does not
assert that absolute global H³ vanishes.

## Actual torsion and change of theta lifts

The doubled-level multiplication map has the exact lower-torsion kernel
and is surjective on geometric points by the existing Core multiplication
theorem. `CasselsTorsionKummerTransitionScratch.lean` checks the all-level
projection of an indicated Kummer cocycle and its native H¹ class,
so enlarging a common level is compatible with the actual connecting map.
The four points of geometric E[2] are counted in
`CasselsWeierstrassTwoTorsionCardScratch.lean`, using the Weierstrass
two-torsion cubic and the nonvanishing discriminant.

`CasselsBicharacterCoverScratch.lean`,
`CasselsBicharacterQuotientScratch.lean`,
`CasselsFourPointRefinementScratch.lean` and
`CasselsThetaQuotientSplitScratch.lean` verify the central cover, exact
quotient, commutator comparison and equivariant splitting from the
specified bicharacter. They do not yet construct the geometric Weil pairing.
`CasselsActualRightDefectScratch.lean` gives the genuine locally constant
defect in an exact extension and proves that changing lifts changes it by
an actual scalar coboundary.

## Global class-formation entry point

`lake build TruthMines.Core.NumberTheory.Arith.CFT.HasseNorm` verifies
the Core Hasse norm theorem (all places, including the real sign and
complex cases, all finite cyclic extensions of number fields). The proof
uses the exact idele norm index and strengthens Core's existing S-unit
index comparison in `CFT/Lower.lean`; it does not invoke the global
Brauer exact sequence. The axiom audit of `cyclic_hasse_norm_iff` lists
only propext, Classical.choice and Quot.sound. A mathematically
equivalent Lean theorem already exists in
[Tau Ceti](https://github.com/TauCetiProject/TauCeti/blob/cd41bffcb343151b3e58c89392e206b11fe78c1c/TauCeti/NumberTheory/ClassFieldTheory/Global/HasseNorm/Basic.lean#L158).
The point of this internal step is the connection to the existing Core
types and proof of the norm index, not a stand-alone result claim.

The next application is the norm-one representative of an idele class,
Hilbert 90 on the actual restricted product, and the class-formation
computation. For a general finite Galois extension, the lcm of the
local degrees need not equal the global degree; compare Milne, CFT,
VIII §4, Example 4.5. Do not replace the absolute argument by finite-stage
surjectivity. Global Brauer reciprocity and absolute H³ vanishing are not
established in this snapshot.

### Relative Brauer localization checkpoint

The existing cyclic idèle-class vanishing now uses the consolidated Core
Hasse norm criterion. The finite-tower comparison reuses the original
class action and fixed-class descent. Cyclic central subgroups and the
native finite-group transfer then give `global_classH1_subsingleton`
for every finite Galois extension of number fields. The original idèle
classes, not a parallel quotient, also enter `ideleShortExact`.

`relativeBrauer_detected_at_completions` is the injectivity direction at
the actual relative Brauer groups. The bridge passes through native
degree-two cohomology of the idèles and the evaluation at each
decomposition group, identified with the Galois group of the completion
extension. The gluing of primitives respects the restricted product:
a unit-valued local 2-coboundary has a unit-valued primitive, since
its valuation would otherwise give a nonzero homomorphism from a
finite group to the integers. No restriction on ramification is used
in this gluing step.

Author Lean checks and standard-three-axiom audits passed for the new
map, its endpoint and the reused dependency chain. This is a research
checkpoint, not the absolute Brauer–Hasse–Noether sequence or a proof
of Cassels–Tate. Compare Milne, *Class Field Theory*, VII §2, VII §5
and VIII §4; related absolute exactness is present in NYLL at
`62bbd45d58434d117905b0afd54fd487db8dd101`. The absolute comparison,
compatibility with the sum of normalized invariants, and absolute
degree-three vanishing still need proof here.

### Cyclic normalization checkpoint

The native Bockstein for the actual rational coefficient sequence
is natural under restriction and equivariant coefficient maps. Its
scalar class is the positive carry cocycle in a finite exponent
coordinate. On a cyclic group this cocycle is a boundary exactly
on the norm image, and the specialization to field units uses
the actual algebraic norm. The finite character on the genuine cut-out
field and on each completion is faithful; its rational coordinate is
independent of enlarging the denominator, via the canonical coherent
roots of unity. The relative localization map has the actual cochain
formula of restriction and applying the completion algebra map.

The matched analytic character's kernel at a finite completion is
exactly the relevant completion norm image, including ramified places.
The existing cyclotomic Frobenius choice is generalized to a prescribed
root of unity, retaining the existing caller; this supplies the
unramified auxiliary character for the mixed-kernel comparison. That
comparison shows how one common auxiliary character reduces equality
of two genuine local multiplicative maps to equality of their mixed
kernels. The relevant CFT target build and author-only
standard-three-axiom audits passed.

This is a finite-level research checkpoint. Identifying the absolute
local invariants with these character values, the global reciprocity
sum, and absolute degree-three vanishing are not claimed here.

### Native localization and ramified base-change checkpoint

`CasselsRelativeBrauerCharacterLocalizationScratch.lean` identifies the
existing idelic relative localization with the native restriction and
coefficient map on the actual completion Galois group. The same map
takes a Bockstein cyclic class to the completed scalar class of the
restricted character. This is finite relative localization, not yet a
formula on the absolute local invariant.

`CasselsCyclicCarrySurjectivityScratch.lean` represents every native
degree-two class of a finite cyclic group by the same carry cocycle
used for the norm kernel. The proof sums the original cocycle on the
powers of a generator and gives the coboundary correcting it to the
carry representative.

`CasselsPAdicBarBaseChangeScratch.lean` proves the base-change calculation
for a common finite unramified chart. The completed coefficient
valuation scales by the ramification exponent, and arithmetic
Frobenius restricts to the residue-degree power. The bar invariant
therefore scales by their product. The theorem states its explicit
common-chart and valuation-ratio inputs; it does not assert absolute
base-change naturality on an arbitrary local class. The local model
inflation transport in `CasselsAbsoluteH2ClosureModelScratch.lean` was
also rechecked.

These files were author-checked in Lean with only the standard axioms.
The identification with the analytic character at every place and the
absolute global sum and degree-three vanishing are still open in this
branch. This checkpoint is not a submission or an independent audit.

### Function field and coefficient transport checkpoint

The generic x-coordinate in Mathlib's actual Weierstrass function
field is transcendental. Evaluation at a point with transcendental
x-coordinate is an algebra homomorphism of the actual function fields,
and the two coordinates determine this map. Over an algebraically
closed field the generic point translated by any point still has
transcendental x-coordinate. This constructs pullback by translation
as an algebra automorphism, with composition and inverse matching
the native point group law.

The order valuation on the same function field is obtained from the
degree of the actual norm of the rank-two affine coordinate ring
over the x-line. Its values on x and y have exponents 2 and 3 in the
multiplicative-integer convention, so x/y has exponent -1. Every
maximal ideal of the smooth affine coordinate ring over an
algebraically closed field is the (x-a,y-b) ideal of an actual point.
The two native secant-coordinate identities cancel the apparent poles
after translation by an affine point. The valuation-to-local-ideal
comparison and the principal divisor exact sequence are not asserted.

At finite stages the bar invariant of a Bockstein scalar class is the
coefficient's additive valuation times the character on the chosen
group element. The cyclic norm-kernel formula uses the norm on the
entire finite group. The relative H² scalar class is transported by
commuting base-field and coefficient-field isomorphisms, including
the semilinear changes used in completion models.

These eight files passed author-side Lean checks with the standard
kernel axioms only. This is not independent verification or a
submission. Both the real Cassels–Tate pairing and its alternation
remain open here. For the divisor route and the obstruction attached
to the rational origin, see Poonen–Stoll, §3.1 and Theorem 5. For the
alternative finite-level theta-group route and the four-point quadratic
refinement, see Morgan–Smith, §§5.2–5.4. Neither route removes the need
to match actual normalized local Brauer invariants, global
reciprocity and continuous degree-three vanishing.

### Affine divisor and residue checkpoint

The native affine coordinate ring of a smooth Weierstrass curve over
an algebraically closed field is a Dedekind domain. The proof checks
the principal maximal ideal in each actual localization using either
nonzero partial derivative. The divisor exponent equivalence reuses
Mathlib's native fractional ideal factorization, and the kernel of
the induced class map consists exactly of divisors of actual
function-field units.

Coefficient base change acts functorially on the actual Weierstrass
function fields; for Galois automorphisms this is a semiring action
fixing the generic coordinates. The norm-degree valuation and the
exact secant cancellations together give the residues of both
coordinates of any actual affine translation at the origin.

The finite-support route does not require a lower bound for the
number of rational elliptic curve points over residue fields. Over a
residue field larger than the finite set of forbidden coordinates,
a vertical fiber of degree two and a horizontal fiber of degree three
can avoid those coordinates. The new arithmetic lemma proves
that an element killed by the degrees of all irreducible factors
of both actual fibers is zero, including repeated factors. To apply
it to the homogeneous-space pairing, the evaluation at each good
point over an unramified residue extension must have unit-valued
cocycles; the restrictions of local invariants then multiply by
the residue degrees. This application to all places is a proof
plan, not a formalized global pairing.

The eight new files passed author Lean checks using only the standard
axioms. The unramified lifting, projective degree-zero divisor
comparison, global reciprocity and degree-three vanishing are not
claimed by this backup. For related recent formal work, Meng Tong,
*Universal relations among Cassels–Tate pairings of simultaneous
quadratic twists*, [§1.1 and p. 18](https://hexagonmath.org/pdf/2612.04853v1),
handles finite-module pairings for specified twist families; the
comparison with the classical pairing on Sha is outside that
formalization.

## Actual projective orders and residue fields

The exact sequence on the genuine geometric points now uses the normalized orders everywhere. Its native middle maps are projectivePrincipal and projectiveSum; the kernel of the first is the scalar units, and the kernel of the second is the image of the first. The latter map is onto the actual Weierstrass elliptic group.

- CasselsWeierstrassPointIdealRelNormScratch.lean computes the relative norm of every smooth affine point's height-one ideal as the linear ideal at its x-coordinate. CasselsWeierstrassNormDegreeDivisorScratch.lean applies this to native prime ideal factorization. Hence the sum of finite orders equals minus the genuine order at infinity, including all multiplicities.
- CasselsWeierstrassProjectiveOrderScratch.lean identifies every principal divisor coefficient with the native normalized point order, and its translation formula with actual addition of elliptic points. CasselsWeierstrassPointResidueScratch.lean proves existence and uniqueness of the scalar residue at each geometric point via localization, and also at the origin by translation.
- CasselsWeierstrassSquareIdentityScratch.lean verifies the symmetric difference quotient for a long Weierstrass equation, and its identity with the vertical-line/ordinary secant ratio. It is the entry to the two-variable divisor comparison needed for left additivity; the cochain descent of that comparison is not yet proved.
- CasselsWeierstrassFiberClosedPointsScratch.lean constructs the actual point over the residue extension of each irreducible vertical or horizontal factor, whose degree is the factor's polynomial degree.

These are author kernel checks with only the three standard axioms, not checks of a completed pairing. The still-open steps are the twisted continuous Galois divisor sequence, simultaneous global/local cochain descent and finite support, the absolute arithmetic reciprocity bridge, and the first-variable additivity argument. This follows [Poonen–Stoll, §3.1 and Theorem 5](https://arxiv.org/abs/math/9911267). Their canonical principal polarization associated with the origin is negative under the geometric convention sending P to the class of [P]−[O]. The current snapshot does not assert a Cassels–Tate pairing on Sha, a new class field theory theorem, or nondegeneracy modulo divisible classes.

## Twisted modules and the scalar lift

Author-checked, standard axioms only. Actual scalar transport commutes with Weierstrass translation. A point cocycle a acts by P ↦ a(g)+g(P); the corresponding action on functions is T_{-a(g)} after coefficient transport, with T_P f(X)=f(X+P). The origin polarization is negative under the identification P ↦ [P]−[O]. Consequently, if a(g)=g(B)−B locally, the twisted fixed point is −B.

- CasselsWeierstrassTwistScratch.lean and CasselsWeierstrassDivisorActionsScratch.lean verify both actual actions, equivariance of the principal divisor, and the ordinary coefficient action induced on actual degree-zero divisor classes. CasselsWeierstrassTwistContinuityScratch.lean verifies the locally constant orbits.
- CasselsWeierstrassAngularNaturalityScratch.lean proves that a twisted rational point gives an equivariant multiplicative retraction onto actual scalars. It uses the angular coefficient for x/y at the origin, transported by translation; this works for every nonzero function, including at zeros and poles.
- CasselsWeierstrassAnyTranslationScratch.lean constructs generic translation over an arbitrary ground field via the relative algebraic closure. Its comparison with the algebraically-closed version remains to be integrated. CasselsWeierstrassGoodReductionRingScratch.lean gives the actual vertical prime: the specialization kernel is the ideal generated by the base uniformizer, separately from invariance of its valuation under translation.
- CasselsNativeUnitPrimitiveScratch.lean checks the equivariant unit-part projection when the uniformizer is fixed. CasselsScalarObstructionLiftScratch.lean checks the cochain step that lifts an actual scalar obstruction given an idèle primitive and a lift of the projected idèle-class cocycle.
- CasselsAuxiliaryFrobeniusOrderScratch.lean checks that the unit q modulo q^n−1 has order n. CasselsClassImageComparisonScratch.lean checks the finite cardinality step comparing an inflation kernel with a cyclic source.

For the scalar obstruction of the homogeneous-space construction, let f be a finite-stage function lift of the divisor coboundary. Its third coboundary is a scalar cochain of finite range. At all but finitely many places those values are units. For an idèle primitive one may take the unit part of local angular evaluations at the unramified places outside that finite set, and the actual angular evaluations at the other places. The actual finite-stage assembly is not yet checked. This does not replace the separate finite-support proof for the final Cassels–Tate local Brauer classes.

To finish the scalar lift compare the finite idèle-class H² with the image from idèles after adjoining a cyclic auxiliary field M of degree n=[L:K]. An auxiliary cyclic generator is represented by an actual base idèle; its restriction to LM/L evaluates to the n-th power under norm compatibility. Its inflation has order n, exhausting the inflation kernel once the degree-n bound and the arithmetic maps are checked. Absolute Brauer reciprocity, archimedean comparison, finite support, and first-variable additivity are not established in this snapshot.

## The finite arithmetic for removing the scalar obstruction

The following modules passed targeted author Lean checks with only
the three standard logical axioms. This is a research checkpoint,
not a submission.

- `CasselsNativeAuxiliaryCyclicScratch.lean` constructs an actual
  cyclic cut-out of any positive order. Its local companion,
  `CasselsNativeLocalAuxiliaryCharacterScratch.lean`, gives an
  unramified character with prescribed arithmetic Frobenius order at
  an actual finite place.
- `CasselsActualCyclicIdeleBocksteinScratch.lean` identifies the norm
  kernel of the matched Hecke character with the principal-times-norm
  subgroup using existing Core class field theory. A base idèle of
  the full character order gives a Bockstein class of the full
  extension degree in actual idèle-class H².
- `CasselsGlobalIdeleClassH2SizeScratch.lean`,
  `CasselsNativeClassKernelScratch.lean`, and
  `CasselsClassBocksteinTowerScratch.lean` prove the finite degree
  bound, the full-order criterion for an inflation image to lift
  from idèles, and compatibility of the carry with ordinary
  inflation and restriction. `CasselsClassInflationIdeleImageScratch.lean`
  combines these on the actual cyclic compositum, simultaneously for
  every class of the base level. No disjointness of the cyclic and
  base extensions is required.
- `CasselsNativeScalarLiftScratch.lean` and
  `CasselsScalarInflationNativeScratch.lean` prove at the cochain
  level that the scalar three-cochain of an actual idèle primitive
  becomes a coboundary when the inflated class has an idèle lift.
- `CasselsWeierstrassAnyTranslationNaturalityScratch.lean` proves
  that coefficients commute with actual translation and preserve
  the origin order over arbitrary fields.
  `CasselsWeierstrassRationalAngularScratch.lean` descends the
  angular retraction to a characteristic-zero coefficient field
  via the absolute Galois fixed-field theorem.
  `CasselsWeierstrassRationalTwistAngularScratch.lean` checks the
  equivariant retraction for a rational point of the actual twist,
  in particular the negative of the primitive point when the twist
  cocycle is a coboundary.

The actual local angular retractions still need to be assembled as a
restricted-product idèle primitive for the Cassels–Tate cochains.
This checkpoint does not assert global Brauer reciprocity, global H³
vanishing, or the Cassels–Tate pairing.

The integrated, author-checked result is
`CasselsCasselsTateScalarObstructionScratch.scalar_primitive_after_cyclic_compositum`.
Its input is a scalar three-cochain together with an actual idèle
two-cochain whose differential is its diagonal. Its conclusion is an
actual field-unit two-cochain killing the inflated obstruction after
a finite cyclic compositum. The input is not a global H³ axiom.

## The actual Sha inputs and locally trivial finite twists

The author-checked entry point
`CasselsActualShaFiniteTwistsScratch.exists_common_locally_trivial_finite_Sha_twists`
takes two elements of the original all-place continuous `pointSha`
and preserves their native cohomology classes. Both locally constant
point cocycles are represented on a common genuine finite Galois
extension. For every upper completion their associated twists have
rational points. There is no chosen Kummer level and no Sha
finiteness assumption.

This uses the existing native degree-one comparison, with its
functoriality now exposed in
`TruthMines/Core/NumberTheory/EllipticArithmetic/ContinuousCohomology.lean`.
The actual completion embeddings are compared by a finite Galois
conjugator. The change of a local coboundary primitive is given by the
point cocycle at that conjugator; the resulting point descends via
the actual fixed field of the restriction kernel.

`CasselsScalarObstructionFiniteTwistsScratch.scalar_primitive_of_finite_locally_trivial_twist`
connects these points to the earlier scalar lift. The equivariant
angular maps are transported across each orbit of places. Outside
the ramified set and the non-unit places of the finitely many scalar
values, the unit part uses a base uniformizer. The resulting
cochain lies in the actual idèle restricted product and still
has the specified scalar boundary.

## The corrected homogeneous-space line cocycle

The genuine principal divisor of the line function is the difference
of the three elliptic point divisors and the geometric origin.
The line-ratio cochain using the negative point cocycle for the second
argument has principal divisor exactly the prescribed twisted
two-coboundary. Its rational-unit differential is a scalar in the
original finite field. The action and the rational functions commute
with genuine coefficient extension.

`CasselsActualShaLineWitnessScratch.exists_actual_Sha_corrected_line`
takes two elements of the original all-place continuous `pointSha`.
It returns a common finite Galois stage retaining their unchanged
native H¹ classes, actual local points for both twists at every
completion, and a scalar-corrected line cochain. The result uses the
actual local angular idèle primitive and the cyclic auxiliary
compositum, not a global H³ axiom. The corrected cochain is a native
twisted group-cohomology 2-cocycle via `lineH2Cocycle`.

The seven new source modules and the existing continuous Sha
comparison were author-checked with the three standard axioms only.
This is not a submission. The next step is to connect the local
point primitives to a unique scalar cohomology class at each
completion, then pass to the absolutely normalized invariants,
prove finite support and global reciprocity, and show bilinearity and
alternation. No Cassels–Tate pairing on Sha is yet claimed.

## Actual scalar preimages at all completions

When the second twist is locally trivial, its point-divisor lift
differs from a divisor coboundary by the divisor of an explicit
product of two actual geometric line units. The rational residual
then has a scalar preimage over the original upper completion:
scalar descent uses naturality of the angular coefficient and does
not treat the completion as algebraic over the global field.

`CasselsActualCompletionLineClassScratch.exists_unique_completion_line_class`
proves existence and uniqueness of that scalar class using the
actual decomposition cover and the actual finite completion.
Angular evaluation at any fixed point of the first twist retrieves
it. This includes the infinite completions at the level of the
scalar class, without claiming their numerical invariants.
`CasselsCompletionScalarInflationScratch.completionAbsoluteInflation`
identifies the scalar representation with that on the field units of
the completion extension, transports to the exact image in the
selected local algebraic closure, and injects into ordinary absolute
continuous H². The latest coherent author replay used only the three
standard axioms. Finite support, normalized global reciprocity and
the final pairing remain open; this is not a submission.

## Simultaneous cyclic auxiliary field

The arithmetic input to the cyclic splitting proof now works for
every prescribed positive residue degree at finitely many pointed
finite places, while all real places become complex.
`CasselsUnramifiedSimultaneousModulusScratch.lean` proves exact
large prime-power Frobenius order at a prime conductor outside a
specified bound. In
`CasselsSimultaneousCharacterAvoidanceScratch.lean`, the sizes of
the bad evaluation kernels on the finite character group follow
from actual character duality. The bound permits the order-two
sign test alongside the high-order finite tests in a single
cyclotomic character. In
`CasselsSimultaneousGlobalSplittingScratch.lean`, the completion
norm formula gives divisibility of the actual residue degrees of
its cyclic cut-out field; the corresponding canonical unramified
charts lie in those actual local fields.

These are author Lean checks with only the standard logical axioms.
This is not a submission or the assertion that an arbitrary global
Brauer class has already been proved to split there. The remaining
arithmetic steps are compatibility with localization in a compositum,
finite support, and the equality between local numerical invariants
and the matched reciprocity values.

### Relative localizations and the exceptional set for scalar Brauer classes

The actual completion H² maps now commute with finite-stage inflation
and restriction in number-field towers. The two maps transport to
the genuine pointed p-adic fields using their completion isomorphisms.
The normalized p-adic invariant uses arithmetic Frobenius and is
independent of the chosen uniformizer and Frobenius lift. At a complex
base completion native relative H² vanishes, and the real sign gives
the half-integer convention for the archimedean evaluation.

An arbitrary scalar class on a finite Galois stage localizes to zero
at all but finitely many finite places: away from ramification and
the nonunit places of its finite cocycle values, it comes from the
valuation-zero representation, whose H² vanishes. The common
residue-degree divisor for the cyclic auxiliary extension holds at
every upper place over a prescribed finite set, and each genuine
pointed completion degree divides the corresponding global degree.
The final connection from chart containment to a cyclic presentation
of every global scalar class is still under construction. This is
not yet a proof of global reciprocity for all scalar classes or the
alternating Cassels–Tate pairing.

The direct p-adic cochain localization is checked to be exactly the
native completed-field localization followed by the existing pointed
completion isomorphism. A model-stage class vanishes after restriction
when the intervening base contains its canonical unramified chart.
The necessary change-of-stage identities at completed fields and the
global inflation/restriction localization composite have independent
checks; the final assembly with the simultaneous cyclic auxiliary is
not yet complete.

At infinity, the native relative invariant takes its value in the
two-element real sign group and is injective; the sign-one convention
gives zero, and the negative sign gives the class of one half. In the
geometric branch, the actual affine integral Weierstrass coordinate
ring localized at its special-fibre generic point is a discrete
valuation ring. Its uniformizer is the image of the same coefficient
uniformizer, not an auxiliary point evaluation. Preservation of the
vertical valuation under the twisted curve action, hence the finite
support of the geometric residual, still needs verification.

The direct p-adic localization squares for genuine inflation and
restriction are now both kernel-checked. First compare the actual
decomposition homomorphisms on field elements and their coefficient
inclusions, then take the ordinary cochain maps. Using explicit
places, a zero class in the p-adic model is precisely a zero class
in the completed-field realization. The remaining arithmetic
assembly specializes the degree-matched chart result in the common
number-field compositum; the global cyclic presentation and the
normalized reciprocity sum are not yet established here.

On the geometry side, vertical reduction from the generic local ring
is surjective onto the residue curve's actual function field, and its
kernel is the maximal ideal. A coordinate-ring element has valuation
one exactly when its specialization is nonzero. The normalized
valuation is preserved by a field map once it preserves valuation-one
units and the value of the coefficient uniformizer. Finally, if the
valuation of a true local scalar residual is a coboundary, its
relative class is zero at an unramified place. These are steps toward
finite support; they do not yet prove that the actual twisted curve
action preserves the vertical valuation.
