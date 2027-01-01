# Étale-to-pro-étale comparison for Kummer theory

The construction uses the existing small étale and weakly étale sites
of an arbitrary scheme. See the introduction to [Stacks 61.19](https://stacks.math.columbia.edu/tag/099R)
and Bhatt–Scholze, *The pro-étale topology for schemes*, §5.1.

The relevant statements are in the namespace
`TruthMines.Core.AlgebraicGeometry.EtaleMotives.EtaleProEtaleComparison`.

* `incl`, `upperAdj`, `comparisonInv`: the actual inclusion of
  étale objects, its inverse/direct-image adjunction on abelian sheaves
  in the larger coefficient universe, and the exact inverse image
  preceded by coefficient universe lift. The common flat Kan-extension
  argument is used by both this construction and pro-étale base change.
* `upperConstIso`, `constLiftIso`, `comparisonConstBack`:
  the canonical comparison of the same integral generator, via
  sheafification and the true terminal objects.
* `muCoefficientIso`: for each positive integer m invertible on X,
  the inverse image of the actual small étale root-of-unity sheaf is the
  actual pro-étale kernel of multiplication by m on the unit sheaf.
  `RelativeRootsOfUnity.rootMapEquiv` exhibits the actual relative
  finite étale scheme representing roots, on **every** scheme over X.
  The inverse-image comparison follows by the universal property on
  abelian sheaves; additivity is tested at the actual universal pair
  of roots, not imposed as an additional hypothesis.
* `kummerCompare_natural`: naturality of the actual finite Kummer
  connecting maps in every cohomological degree, for all powers
  of a positive invertible integer.
* `gmCohomComparison_picard`: the actual comparison in degree one
  sends the native étale class of a line bundle to its native
  pro-étale class, and thus agrees with the established common Picard
  identification. The proof transports the actual Čech augmentation
  extension class, with precisely the original frame cocycle orientation.
* `etaleLineBundleChern_compare`: under the root coefficient comparison
  the ordinary étale finite first Chern class is the previously defined
  native pro-étale finite first Chern class.

The finite Chern construction and representability of roots are the
classical Kummer theory of [Stacks 59.28](https://stacks.math.columbia.edu/tag/03PK)
and its reference to Groupoids, Example 39.5.2. The common Picard
identification uses geometric Hilbert 90 for the étale topology
([Stacks 59.24.1](https://stacks.math.columbia.edu/tag/03P7)) and the
native pro-étale identification already established in
[ProEtalePicardH1.lean](ProEtalePicardH1.lean).

This package does not claim the general inverse-image formula for
arbitrary sheaves in 61.19.1, the derived direct-image theorem in
61.19.5, or arbitrary-degree cohomology comparison isomorphisms in
61.19.6. In particular the coefficient morphism on G_m is constructed
and used without treating a general inverse-image comparison theorem
as a hypothesis.
