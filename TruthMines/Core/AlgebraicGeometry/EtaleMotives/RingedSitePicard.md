# Picard group of the ringed site

## Classical theorem

[Stacks Project, Cohomology on Sites, Lemma 21.6.1 (040E)](https://stacks.math.columbia.edu/tag/040E)
identifies the Picard group of a locally ringed site with the first cohomology
of its sheaf of units.

Here the objects are actual sheaves of modules over a native sheaf of
commutative rings. The local condition is existence of a generator on
every object of the slice, locally on the site. The group of isomorphism
classes of these locally free rank-one modules is proved to have the
genuine sheaf tensor as its addition. The construction and proof work
with this line-bundle condition even without imposing locally ringedness.
On schemes the local condition is exactly the existing
`IsRankOneSchemeModule`, not another scheme-level line-bundle definition.

## Modules and main interfaces

* **RingedSiteFrames:** the actual units sheaf, the associated module
  obtained by sheafifying the free-module quotient by unit-action
  relations, and the actual sheaf of local generators. The latter is a
  units torsor. A local generator remains a generator after native module
  sheafification, by compatibility of scalar coordinates and sheaf gluing.
* **RingedSitePicard:** `nonempty_sliceFrame_iff` identifies the frame
  condition with a true isomorphism from the unit on the slice.
  `locallyInhabited_frame_iff_native` identifies its local existence
  with Mathlib local generator data having one generator in every chart.
  `frameModuleIso` reconstructs a module-sheaf isomorphism by gluing
  local linear maps. The class is invariant under module isomorphism
  and `lineBundleClass_eq_iff`, `lineBundleClass_surjective` establish
  exact injectivity and surjectivity. `sitePicardEquivH1` is the resulting
  bijection. The quotient is by actual sheaf-module isomorphisms, with
  its representative equality proved by `sitePicardMk_eq_iff`.
* **RingedSitePicardTensor:** `lineBundleClass_tensor` proves that the
  existing native tensor (pointwise tensor followed by module
  sheafification) maps to the sum of the input classes.
  `sitePicardGroup` is the actual native bundled abelian group and
  `sitePicardGroupMk` its line-bundle class constructor.
  `sitePicardAddEquivH1` is the resulting additive equivalence;
  `sitePicard_add_mk`, `sitePicard_zero`, and
  `siteLineBundle_tensor_inverse` identify the actual tensor, unit,
  and existence of an actual tensor inverse. No abstract unverified
  group law on the line bundles is assumed.

The existing `SheafTorsorClassification` gives the native degree-one
class and its bijective classification, with the free-abelian Ext
augmentation from `CechExt`. The present construction supplies the
line-bundle/torsor comparison and tensor law which are not supplied by
the torsor classification alone. It uses native `SheafOfModules`,
slice restrictions, module sheafification, and pointwise module tensor.
The latter agrees with the existing `DenseModuleSite.sheafTensor`
where their universes match.

This theorem concerns line bundles on the given site. It makes no
additional assertion that arbitrary module sheaves on another
topology descend to schemes, and does not claim a higher-codimension
cycle-class or Poincaré-duality theorem.
