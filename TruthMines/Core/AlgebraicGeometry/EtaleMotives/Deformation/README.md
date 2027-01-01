# Deformation to the normal cone

Import `TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation`. The declarations below are in the namespace `TruthMines.Core.AlgebraicGeometry.EtaleMotives.NormalDeformation`.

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

**Sources.** W. Fulton, [*Intersection Theory*, 2nd ed.](https://doi.org/10.1007/978-1-4612-1700-8), Chapter 5, §5.1 (deformation construction). [Stacks Project, Tag 062Z](https://stacks.math.columbia.edu/tag/062Z), normal cone and conormal algebra. Here M° is constructed on the affine time chart by its extended Rees algebra. This description of the family does not identify its blow-up compactification. Integral Chow specialization for this family is constructed below.

## The normal cone of a regular immersion

For an arbitrary commutative ring R and finite weakly regular sequence generating I, the canonical map from the symmetric algebra of I/I² over R/I to the associated graded algebra of I is an isomorphism. The comparison is the initial-form map itself; it does not depend on the chosen generating sequence. The sequence gives a conormal basis indexed by its length (the construction lists the supplied generators in reverse order). The zero quotient is allowed.

| Statement | Lean declaration |
| --- | --- |
| Canonical comparison, bijective for a regular sequence | `normalSymmetricPresentation`, `regularSequenceNormalBundleEquiv` |
| Conormal basis of the specified generators and its ordering | `regularSequenceConormalBasis`, `regularSequenceConormalBasis_spec` |
| All degrees, including zero: symmetric degree n maps isomorphically onto the initial forms, additively identified with Iⁿ/Iⁿ⁺¹ | `regularSymmetricHomogeneousEquiv`, `normalHomogeneousQuotient` |
| Restriction of the actual global cone over its closed centre and the regular-chart bundle identification | `coneOverCenterChart`, `regularCenterChartIso` |
| After an arbitrary affine base change, the new cone is a closed subscheme of the pulled-back old normal bundle; the comparison is an isomorphism for flat base change | `pulledRegularBundleEmbedding`, `regularPulledConeIso` |
| Genuine strictness after nonflat change of ambient | `selfRestriction_coneComparison_not_isIso` |

An affine chart of the bundle is the spectrum of the symmetric algebra of the conormal module, with its actual centre projection. Changing the coefficient ring uses the canonical scalar-extension map of symmetric algebras, not a chosen basis. A nonempty Cartier divisor restricted along its own inclusion shows why flatness cannot simply be dropped. The geometric statements are on the individual centre charts; they do not assert a globally free bundle. No Chow specialization, supported Gysin or self-intersection formula is asserted here.

References: Stacks Project, [Lemma 10.69.2(1)](https://stacks.math.columbia.edu/tag/00LN) (ring as its own module), [Lemma 31.21.4](https://stacks.math.columbia.edu/tag/063H), and [§31.20](https://stacks.math.columbia.edu/tag/062Z).

## Integral specialization to the normal cone

For a closed subscheme defined by an arbitrary ideal sheaf on a finite-type scheme X over a field, write M for the deformation and C for its scheme-theoretic normal cone. For every integer n the homomorphism `NormalDeformation.specializationToNormalCone` sends CHₙ(X) to CHₙ(C), with **integral** coefficients. Neither X nor its center needs to be reduced, smooth, equidimensional or regularly embedded. There is no choice of affine covers, dimension function or class lift in the public input: degrees at points are the transcendence degrees of their residue fields over the given ground field.

Import `TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.SubvarietySpecialization` for the map and all computation theorems. First apply the ordinary flat pullback to X × Gₘ. The torus projection has pure dimension one even at nonclosed points (`productProjection_pureOne`). Choose any class on M restricting to that flat pullback, then cut the class on M (not on the punctured product) by the parameter at zero. `specializationToNormalCone_exists_lift` gives such a lift; `specializationToNormalCone_of_lift` says every lift gives the same class **in C**, without assuming pushforward from C is injective. Equivalently take the closures of the irreducible components of a product-cycle representative and cut by time (`specializationToNormalCone_of_productRepresentative`).

For an integral ambient X, `specializationToNormalCone_fundamental` sends the fundamental class of X to that of the full normal cone C, including its generic lengths. More generally, for **every** integral closed V in an arbitrary X, `specializationToNormalCone_subvariety` computes the specialization as the actual time-zero divisor on the closure of V × Gₘ in M, with its multiplicities, viewed in C. `integralProductCartesian` verifies that this V × Gₘ is the actual pullback. We do not identify the global extended Rees construction on V with this closure by a separate functorial comparison theorem.

The supported operation for a scalar function on a scheme is `SingularTame.principalSupportChowCap`: it descends from cycles even if the function vanishes on whole components. The proof exhibits rational equivalence inside the zero scheme using the two-dimensional tame boundary, including all branches over a singular point. The trivial restricted line kills self-intersection on the zero scheme itself. This is the trivial-line case of [Stacks, Lemma 42.30.2 (02TO)](https://stacks.math.columbia.edu/tag/02TO); the specialization construction follows Fulton, *Intersection Theory*, 2nd ed., §5.2. This specialization alone does not provide a general supported Gysin operation for arbitrary line bundles or a full intersection product. The regular-immersion construction below uses it.

## Refined Gysin for regular closed immersions

Import `TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.RefinedGysin`.

Let $Z\hookrightarrow X$ be cut out locally at its centre by a regular sequence of constant length $c$. Regularity means a generating regular sequence on affine neighbourhoods of the centre (Stacks, [Tag 0638](https://stacks.math.columbia.edu/tag/0638)); the statement over arbitrary rings does not replace this by a purely stalkwise assumption. The module used here is the pullback of the actual ideal sheaf: on affine charts it is $I/I^2$. The comparison `regularConeIso` identifies the global scheme-theoretic normal cone with `VectorTotalSpace.total` of this conormal module. Its defining linear map is the degree-one initial form, not an arbitrary identification of polynomial algebras. This comparison does not require a global frame or a Noetherian ambient ring.

For any test map $Y\to X$, put $W=Y\times_X Z$ and $N'=N_{Z/X}|_W$. The morphism `refinedConeEmbedding` is a closed immersion $C_WY\hookrightarrow N'$. It is an isomorphism under flat base change, but need not be for a nonflat test. Fix any field structure $Y\to\operatorname{Spec} k$ on the test scheme. If this map is separated and of finite type (hence $Y$ is Noetherian), `refinedGysin` gives an integral homomorphism $\operatorname{CH}_{p+c}(Y)\to\operatorname{CH}_{p}(W)$. No field structure on $X$ is needed. Specialize to $C_WY$, push into $N'$, and invert the ordinary flat pullback along the vector bundle. `flatPull_refinedGysin` and `eq_refinedGysin_iff` characterize the answer on $W$; `refinedGysin_of_lift` evaluates it from any extension over the deformation. Rank zero and arbitrary integer degrees are included. On every integral generator, `refinedGysin_subvariety` computes the answer with its true scheme-theoretic zero-fibre multiplicities. When the test is integral of dimension $p+c$ and the comparison from its cone onto the pulled bundle is an isomorphism (for example, for a flat test), `refinedGysin_fundamental_of_integral` derives the expected degree on the centre and sends the ambient fundamental class to the entire fundamental class of that centre. These definitions alone assert no general bivariant compatibility.

Source: W. Fulton, [*Intersection Theory*, 2nd ed.](https://doi.org/10.1007/978-1-4612-1700-8), §§5.2 and 6.2 (definition of the refined Gysin homomorphism); [Stacks Project, Tag 0636](https://stacks.math.columbia.edu/tag/0636) for the normal cone and bundle conventions.

For the geometric zero section of a vector bundle, see
[zero-section normalization](ZeroSection.md). It compares the deformation
construction on all Chow classes with the inverse of bundle flat pullback
(Fulton, *Intersection Theory*, second edition, Example 6.2.3).

For arbitrary further tests of a square of two regular closed immersions, see the [excess intersection formula](ExcessIntersection.md) (Fulton, Theorem 6.3).


### Two centres and the Vistoli rational equivalence

Import `TruthMines.Core.AlgebraicGeometry.EtaleMotives.Deformation.VistoliConeFundamental`.
For two closed centres A, B in a scheme Z of finite type over a field,
`vistoli_iterated_specializations_commute` compares both orders of genuine
normal-cone specialization of every integral Chow class, after pushforward
to the common product of the two normal cones over Z. The comparison from an
iterated cone is a closed immersion; no nonflat base-change isomorphism or
proper-intersection assumption is used.

For Z with homogeneous fundamental cycle (including nonreduced Z),
`vistoli_iterated_cone_fundamentals_equal` identifies the two pushed
**fundamental cycles** in this Chow group. Its proof uses stalkwise regularity
of the Rees parameter and the local length formula at generic points, also
when the first cone is nonreduced. This is the closed-immersion scheme form
of Kresch, [*Canonical rational equivalence of intersections of divisors*,
Proposition 2.3 in the preprint](https://arxiv.org/pdf/alg-geom/9710011).
It is not a statement about general Artin stacks or a proof of all bivariant
Gysin axioms.

For a concrete check, take Z to be the affine line with both centres (x).
The first face is Spec k[t,u,v]/(tu), but the intrinsic deformation in it is
only the component u=0: the two agree after inverting t, not globally. With
centre (x²), the first normal cone already has ring k[x,v]/(x²) and its
generic multiplicity is two. Replacing it by its reduction or applying an
integral-ambient formula a second time would give the wrong cycle.

## Interchanging two refined Gysin maps

Given regular closed immersions of constant codimensions `r` and `d` in two ambient schemes, test both on a separated finite-type scheme `S` over a field. Write `A,B` for the scheme-theoretic inverse images in `S`. On every integral Chow class, the two ordered refined intersections agree in **Chow of (A ×_S B)**, after the canonical exchange of the factors; pushforward to `S` is not needed. Regularity is required of the original immersions, not of their inverse images. The latter may coincide or have excess intersection, including over nonreduced test schemes.

The entry point is `NormalDeformation.refinedGysin_commute` in `RefinedGysinInterchange`. It implements William Fulton, [*Intersection Theory*, 2nd ed.](https://doi.org/10.1007/978-1-4612-1700-8), §6.4, Theorem 6.4. The proof pulls the asserted equality up to the fibre product of the two normal bundles. There it follows from the two-centre cone specialization; homotopy invariance makes pullback injective. This commutation for independent embeddings is distinct from the composition rule for a chain of embeddings (§6.5).

## Rational and numerical Chow algebras and correspondences

See [Chow correspondence operations and degree adjointness](FultonCorrespondence.md), for the genuine integral/rational covariance and descent to numerical classes over any field.
