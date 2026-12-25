# Discrete, integral and rational coefficient sheaves

This section of Foundation Track 12.2 identifies the genuine coefficient
sheaves on the native small pro-étale site of every scheme X. It implements
the discrete and adic coefficient constructions of Bhatt–Scholze,
*The pro-étale topology for schemes*, Lemma 4.2.12 and Section 6.8
(<https://arxiv.org/abs/1309.1198>).

The comparison uses the same coefficient-category universe lift as
Mathlib's `Scheme.EllAdicCohomology` and the adopted [adic cohomology
interface](AdicCohomology.md). The underlying coefficient presheaves
are the actual continuous-function presheaves, not discrete or abstract
cohomological stand-ins.

## Main comparisons

* [AdicConstantComparison.lean](AdicConstantComparison.lean) proves
  `discreteCoefficientIso` for every discrete topological abelian group.
  The canonical map from the constant presheaf sends a value to the
  constant continuous section of the given object. Local surjectivity
  uses the open fibres of each continuous discrete-valued function,
  lifted as a Zariski cover in the actual small pro-étale site.
  Local injectivity treats the empty-scheme cover separately. The
  locally bijective map therefore identifies its sheafification with the
  native continuous-function sheaf. The isomorphism extends the actual
  constant presheaf map (`discreteCoefficientIso_unit`) and commutes
  with every homomorphism of discrete coefficient rings
  (`discreteCoefficientIso_natural`).

* [PadicResidueLimit.lean](../../NumberTheory/PadicHodge/PadicResidueLimit.lean)
  proves `exists_of_compatible_residues` for the actual ZMod tower with
  all reduction transitions, using Mathlib's ring-theoretic universal
  property `PadicInt.lift`. The polynomial evaluation ring maps encode
  the given residues as values of the variable; their compatibility
  follows from the constant and variable evaluations. The native
  uniqueness theorem is `PadicInt.ext_of_toZModPow`.

* [AdicIntegralComparison.lean](AdicIntegralComparison.lean) defines
  the actual topological finite coefficient tower `finiteAdicDiagram`
  and the corresponding actual constant sheaf tower
  `finiteConstantDiagram`, with transition maps induced by the native
  ring reductions `ZMod.castHom`. Their isomorphism
  `finiteConstantDiagramIso` respects every transition.
  `integralAdicIsLimit` gives the limiting cone with legs induced by
  `PadicInt.toZModPow`; `integralConstantIsLimit` and
  `integralFiniteConstantIso` identify the actual integral adic
  coefficient sheaf with the limit of the constant finite coefficient
  layers. The proof reuses the established local constancy of the
  reductions in Core's `TateIntegralScalars.lean`. A compatible family
  of continuous finite-valued sections lifts pointwise using
  `PadicInt.lift`; continuity follows from equality of one finite
  reduction on a neighborhood and the actual p-adic norm estimate on
  its kernel. This yields the limit universal property on each site
  object, and evaluation reflects the presheaf limit. The sheaf
  forgetful functor reflects that limit.

* [AdicBoundedFraction.lean](AdicBoundedFraction.lean) works on actual
  continuous sections on any topological space. A fraction with
  denominator l^n is the continuous function obtained from an integral
  section by the native ring inclusion and multiplication by l^(-n).
  Inclusions are injective, and two numerator representations compare
  by multiplying each numerator up to a common denominator.
  `boundedFractionDesc` proves extension of every compatible
  family of additive maps from the integral copies into an abelian
  group. Every rational section has an integral numerator locally:
  the open sets where its product by l^n has norm less than one cover
  the space. No global uniform denominator is assumed when the
  domain is not quasi-compact.

* [AdicRationalLocalization.lean](AdicRationalLocalization.lean) proves
  `boundedLocalizationIsColimit` on the actual presheaves, so their
  colimit consists of the bounded-denominator sections. Its inclusion
  in the rational coefficient presheaf is locally bijective using the
  actual denominator opens. Consequently the rational coefficient
  sheaf is the sheaf colimit of the sequential integral coefficient
  diagram with multiplication by l on successor maps
  (`rationalLocalizationIsColimit`, `rationalLocalizationIso`).
  Each leg of the rational cocone is explicitly the native
  integer-field coefficient map followed by multiplication by l^(-n)
  (`rationalLocalizationCocone_ι`).

## Scope and integration

These are identifications of actual coefficient *sheaves*, not an
assertion that higher cohomology commutes with an inverse limit or
with rationalization. In particular, the comparison with derived
finite-level cohomology and the continuity of higher geometric
Galois representations still require separate theorems. The actual
Tate-twisted coefficient sheaf, its comparison with the cyclotomic
representation construction, proper/smooth base change, Poincaré
duality and a cycle-class map are subsequent targets.

The work extends the native adic cohomology and Galois-action interface
of #1423 and uses the continuous reduction theorem established in
the integral Kummer package #1419. It does not reprove the field
Kummer or Galois H¹ comparisons. Mathlib provides the actual
pro-étale sites, continuous function presheaves, integral adic
cohomology, and the ring-theoretic p-adic limit theorem. Its
`AlgebraicGeometry/Sites/ConstantSheaf.lean` explicitly leaves the
discrete constant sheaf identification open. These comparisons add
the actual coefficient-sheaf universal properties and their explicit
transition morphisms in the repository's existing coefficient universe.
No external implementation is copied or imported.
