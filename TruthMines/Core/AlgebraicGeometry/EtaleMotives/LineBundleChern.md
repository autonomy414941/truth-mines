# Genuine first Chern class of a scheme line bundle

This package constructs the usual degree-one multiplicative-group class
and its Kummer first Chern class from actual Zariski-locally free
rank-one `Scheme.Modules`. It uses the native small pro-étale
multiplicative-group sheaf, its Ext-defined cohomology and the actual
Kummer exactness and geometric Tate comparison in
[ProEtaleKummer.md](ProEtaleKummer.md).

## The classical cocycle-to-cohomology map

[CechExt.lean](CechExt.lean) implements the free abelian augmentation
construction in Stacks Project [Tag 03AJ](https://stacks.math.columbia.edu/tag/03AJ),
in the form adapted to a locally inhabited presheaf of choices and a
natural additive cocycle on each pair of choices. The free abelian
presheaf augments to the constant integer presheaf, and its genuine
kernel has a coefficient map defined by evaluation of the cocycle
relative to a local choice. The augmentation-zero condition proves
that this evaluation is independent of the choice. Sheafification
makes the augmentation epic, and the resulting actual short exact
sequence supplies an Ext extension class. Composing with the actual
kernel map gives an element of native degree-one sheaf cohomology.

This class is additive in the cocycle, zero on coboundaries, and
invariant under refinement of the presheaf of choices. A compatible
global choice gives the zero class. Neither a new cohomology functor
nor a comparison axiom is introduced.

## Actual scheme-module frames and units

[LineBundleFrames.lean](LineBundleFrames.lean) uses the existing
Mathlib `Scheme.Modules` and the genuine unit sheaf of modules over
the open slice site. A frame is an isomorphism with the actual
restriction of that sheaf of modules. Evaluation on every smaller
open gives an actual linear equivalence over the structure ring.
The two-frame ratio gives an actual structure-ring unit, and all
restriction and triple cocycle identities are proved.

[ProEtaleFrameChoices.lean](ProEtaleFrameChoices.lean) defines the
presheaf of actual frame charts containing the image of a small
pro-étale object. Local inhabitation follows from the actual
preimage Zariski cover. The ratio is evaluated on the intersection
of the two charts and pulled back by the actual map on sections,
so it defines a genuine one-cocycle in the existing pro-étale
multiplicative-group sheaf.

[ProEtaleLineBundleH1.lean](ProEtaleLineBundleH1.lean) defines the
resulting `lineBundleProEtaleClass`. It is independent of the
choice (through the refinement theorem), invariant under actual
module isomorphisms and zero for a globally trivial module.

## Tensor additivity

[SchemeModuleTensor.lean](SchemeModuleTensor.lean) uses the
existing [geometric HKR sheaf tensor](../../AlgebraicGeometry/Hodge/HKR/DenseModuleTensor.lean)
`DenseModuleSite.sheafTensor X.sheaf M N`, whose pointwise tensor
is Mathlib's native presheaf tensor. The actual product frame
equivalence and its restriction law are proved for the existing
`sectionTensor`. No parallel tensor constructor is introduced.

[TensorModuleFrames.lean](TensorModuleFrames.lean) proves that
over a common trivializing open the actual tensor presheaf is
isomorphic to the unit presheaf of modules. The global
sheafification map restricts to a locally bijective map on the
slice. The existing Core `pointwiseRestrictTensorIso` supplies the
canonical isomorphism there, using Mathlib's slice locality results.
The product frame is therefore
a genuine frame of the sheafified tensor, and the tensor of two
rank-one modules is rank-one locally free. Its frame ratios are
exactly the products of the two original ratios.

[LineBundleTensorClass.lean](LineBundleTensorClass.lean) uses
simultaneous actual trivializing choices and their three natural
refinements to prove additivity under the actual sheaf tensor
product in native multiplicative-group cohomology.

## First Chern classes

[ProEtaleLineBundleClass.lean](ProEtaleLineBundleClass.lean)
constructs the integral, finite and rational Kummer first Chern
classes by applying the previously proved actual connecting
homomorphisms. Finite reductions of the integral class are the
finite Kummer classes. These assignments are additive for the
actual sheaf tensor product, invariant under isomorphism and
zero on a globally trivial module (using the native class
above). Over a field, for a coefficient prime invertible in
the separable closure, the actual geometric class lies in the
existing twist-one Galois invariant module in degree two.

This is the forward first-Chern construction for genuine
rank-one scheme modules and its tensor additivity, not an
assertion that the full Picard/cohomology comparison is an
isomorphism. Scheme-module pullback compatibility, the
identification of codimension-one Chow classes via Cartier
divisors, higher-codimension cycle classes, numerical descent,
proper/smooth base change and Poincaré duality remain separate
tasks.

## References

- Stacks Project [Tag 03AJ](https://stacks.math.columbia.edu/tag/03AJ)
  (the free augmentation construction in the first-cohomology torsor
  correspondence), [Tag 03AV](https://stacks.math.columbia.edu/tag/03AV)
  (Čech to native cohomology), [Tag 040E](https://stacks.math.columbia.edu/tag/040E)
  (first cohomology and invertible sheaves), [Tag 03P7](https://stacks.math.columbia.edu/tag/03P7)
  (Picard groups and the multiplicative-group class).
- Stacks Project [Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
  (tensor product of sheaves of modules and sheafification),
  [Tag 01CR](https://stacks.math.columbia.edu/tag/01CR)
  (rank-one locally free modules), and
  [Tag 03PL](https://stacks.math.columbia.edu/tag/03PL) (Kummer exactness).
- U. Jannsen, *Continuous étale cohomology*, Math. Ann. **280** (1988),
  207–245, (3.27).
- S. Schreieder, *Refined unramified cohomology of schemes*,
  Compos. Math. **159** (2023), §6.1.1, (6.2)–(6.3), §6.1.2
  (Kummer connecting classes and pro-étale cohomology).
