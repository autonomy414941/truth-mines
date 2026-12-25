# Deformation to the normal cone

Import `TruthMines.Core.Geometry.EtaleMotives.NormalDeformation`. The declarations below are in the namespace `TruthMines.Core.Geometry.EtaleMotives.NormalDeformation`.

For a scheme `X` and a quasi-coherent ideal `I : X.IdealSheafData`, let `Z = I.subscheme`. The deformation space and the normal cone are constructed without a field, smoothness, reducedness, separation, or regular-embedding assumption. For any morphism `s : X ⟶ Spec k` to an affine base we use the ordinary parameter line over `k`. Flatness of the time morphism is proved when `k` is a field.

| Construction | Lean entry point |
| --- | --- |
| Deformation with its extended Rees atlas over every affine open | `globalDeformation`, `globalToOriginal`, `chartIsPullback` |
| Time map, intrinsic relative line coordinate, flatness over a field | `globalTime`, `relativeTime`, `timeSection_chart`, `globalTime_flat` |
| Genuine cone chart with degree n equal to Iⁿ/Iⁿ⁺¹, including its multiplication | `normalRing`, `conormalGradingLinear`, `conormalGrading_monomial`, `coneMonomial_mul` |
| The global cone over Z is the scheme-theoretic origin fibre | `normalConeToCenter`, `normalConeOriginCartesian`, `normalConeOriginIso` |
| The punctured family is X × Gₘ, preserving both projections | `puncturedProductIso`, `puncturedProductIso_fst`, `puncturedProductIso_snd` |
| Closed immersion of Z × A¹ into the deformation | `centerProductInclusion`, `centerProductInclusion_ambient`, `centerProductInclusion_time` |
| Its restriction at zero is the cone's degree-zero augmentation | `normalZeroSection_inclusion`, `normalZeroSection_chart`, `normalZeroSection_projection` |
| Its restriction off zero is the product of Z → X and the identity on Gₘ | `centerTorusInclusion_product` |

On an affine chart with coordinate ring R the extended Rees ring sits inside R[T,T⁻¹]. Its coefficient at integer i belongs to I^max(i,0). The deformation parameter is **T⁻¹**. Modulo this parameter the ring is the ordinary Rees algebra modulo its extended centre ideal. Inverting the parameter gives the Laurent polynomial algebra. The canonical comparison under any coefficient extension is surjective and is an isomorphism for a flat extension (`baseChange_surjective`, `flatBaseChange`); no isomorphism under arbitrary nonflat change is claimed. Projection to X is affine; over locally Noetherian X it is of finite type (affine, hence quasi-compact, and locally of finite type).

**Sources.** W. Fulton, [*Intersection Theory*, 2nd ed.](https://doi.org/10.1007/978-1-4612-1700-8), Chapter 5, §5.1 (deformation construction). [Stacks Project, Tag 062Z](https://stacks.math.columbia.edu/tag/062Z), normal cone and conormal algebra. Here M° is constructed on the affine time chart by its extended Rees algebra. This module does not assert a comparison with the blow-up compactification, a Chow specialization operator, refined Gysin maps, or the intersection product.
