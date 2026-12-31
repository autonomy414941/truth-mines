# Étale cohomology, algebraic cycles, and integral Chow groups

Maintainer-approved Core foundation track: `padic-hodge-and-motives`
(Track 12, items 2–3 in [Core/README.md](../../README.md)).

## Scope

This package establishes the first stage of Track 12.2 directly on Mathlib's
`AlgebraicGeometry.Scheme`, `Scheme.smallEtaleTopology`, `StandardEtalePair`,
`CategoryTheory.Sheaf.H`, and `groupCohomology` (unlike Core's universe-0 pointed
site [`EtSite`](../../NumberTheory/Transcendence/Deep/Et/Site.lean) and root-extraction
API [`EtRoot`](../../NumberTheory/Transcendence/Deep/Lisse/EtGalois.lean), this package
works directly on Mathlib's universe-polymorphic `smallEtaleTopology` and
`StandardEtalePair`, reusing `Polynomial.separable_X_pow_sub_C_unit` in the same way):

- [EtaleSite.lean](EtaleSite.lean):
  - `etalePrecoverage_le_fppfPrecoverage` and `etaleTopology_le_fppfTopology`
    (the big étale precoverage/topology is coarser than, i.e. contained in, fppf;
    Tag 021L), and the `Scheme.etaleTopology.Subcanonical` instance.
  - Terminal object `terminalEtale X` (`isTerminalEtale X`), covering criterion
    `ofArrows_singleton_mem_smallEtaleTopology`, and continuity of the forgetful
    functor `Scheme.Etale.forget X` (`isContinuous_etaleForget`).
  - Abbreviation `etaleH X F q : Type u := CategoryTheory.Sheaf.H F q` for
    degree-`q` étale sheaf cohomology of an abelian sheaf `F` on
    `X.smallEtaleTopology` (via `IsGrothendieckAbelian`).
- [KummerSheaf.lean](KummerSheaf.lean):
  - Multiplicative group sheaf `gmSheaf X` (`U ↦ Γ(U, 𝒪_U)ˣ`, written
    additively), shown to be an étale sheaf via representability by
    `Spec (ULift ℤ)[T;T⁻¹]` and subcanonicity of `Scheme.etaleTopology`.
  - The `n`-th power endomorphism `gmPowHom X n` and the sheaf of `n`-th roots
    of unity `muSheaf X n` (`U ↦ rootsOfUnity n Γ(U, 𝒪_U)`), proved to be its
    categorical kernel (`isLimitMuSheaf`).
  - Standard étale Kummer covers `kummerStandardEtalePair` for
    `Spec R[T]/(T^n - u) ⟶ Spec R` when `IsUnit (n : R)` and `0 < n`, proved
    étale (`etale_spec_kummerStandardEtalePair`) and surjective
    (`surjective_spec_kummerStandardEtalePair`).
  - For any scheme `X : Scheme.{u}` and `n : ℕ` with `IsUnit (n : Γ(X, ⊤))`,
    local surjectivity (`isLocallySurjective_gmPowHom`), epimorphism
    (`epi_gmPowHom`), and short exactness (`kummerShortComplex_shortExact`) of
    `0 → μ_n → 𝔾_m → 𝔾_m → 0` on `X.smallEtaleTopology` (note that for
    `n = 0`, `IsUnit (0 : Γ(X, ⊤))` implies `X` is empty, where the empty cover
    suffices).
  - Resulting Kummer long exact sequence (`kummerLongSequence_exact`) and
    low-degree exactness statements (`kummerConnecting`,
    `kummerConnecting_eq_zero_iff`, `kummer_exact_at_H1_mu`,
    `kummer_exact_at_H1_gm`).
- [FieldCohomology.lean](FieldCohomology.lean):
  - Acyclicity of separably closed fields
    (`globalSections_surjective_of_epi_isSepClosed`,
    `subsingleton_etaleH_succ_of_isSepClosed`): for any `[Field Ω] [IsSepClosed Ω]`,
    `q : ℕ`, and étale abelian sheaf `F` on `Spec Ω`,
    `H^{q+1}_ét(Spec Ω, F) = 0`.
  - Finite Galois refinement of étale covers of `Spec k`
    (`etaleCover_exists_galois_mem`), the tensor-product isomorphism
    `galoisTensorEquivPi : (L ⊗[k] L) ≃ₐ[L] (Gal(L/k) → L)` (specializing Core's
    [`TensorNorm.splitEquiv`](../../NumberTheory/Automorphic/Global/CyclicBaseChange/TensorNorm.lean)),
    and Galois descent
    (`galois_descent_existsUnique`, `galois_descent_invariant`,
    `galois_descent_iff`).
  - Hilbert's Theorem 90 for étale cohomology
    (`subsingleton_etaleH1_gm_spec_field`): for every field `k : Type u`,
    `H¹_ét(Spec k, 𝔾_m) = 0`.
  - Kummer isomorphism over a field (`kummerFieldEquiv`, evaluated via
    `kummerFieldEquiv_apply_mk`): for any field `k : Type u` and `n : ℕ` with
    `(n : k) ≠ 0`,
    `kˣ ⧸ (kˣ)^n ≃* Multiplicative (etaleH (Spec (.of k)) (muSheaf (Spec (.of k)) n) 1)`.
  - Non-vacuous witness `nontrivial_etaleH1_mu_two_rat`
    (`H¹_ét(Spec ℚ, μ₂)` is nontrivial, witnessed by `-1`) and vanishing witness
    `subsingleton_etaleH1_mu_of_isSepClosed` (`H¹_ét(Spec Ω, μ_n) = 0` for all
    `n : ℕ`).
- [TateModuleBridge.lean](TateModuleBridge.lean) (Core integration with Track 12.1
  [PadicHodge/TateGenerator.lean](../../NumberTheory/PadicHodge/TateGenerator.lean)):
  - Power transition morphisms `muPowTransition X m d : muSheaf X (m * d) ⟶ muSheaf X m`
    and the `p`-adic Tate module of global sections
    `muTateGlobal X p` (defined over `terminalEtale X`; each factor agrees with
    `etaleH X (muSheaf X (p ^ n)) 0` via Mathlib's `Sheaf.H.equiv₀`).
  - Canonical isomorphism `tiltRootsEquivMuTateGlobal`: for any `p`-adically
    complete commutative ring `R : Type u` with `¬IsUnit (p : R)`,
    `Additive (unitsUntilt R p).ker ≃+ muTateGlobal (Spec (.of R)) p`.
  - Compatibility with Tate generators
    (`isPrimitiveRoot_tiltRootsEquivMuTateGlobal`), generic-fiber pushforward
    connecting to `kummerShortComplex_shortExact` and `kummerConnecting`
    (`exists_compatible_primitive_mu_sections_genericFiber`), and concrete
    `ℂ_[p]` instantiation (`exists_compatible_primitive_mu_sections_padicComplex`);
    over algebraically closed `C`, short exactness and `kummerConnecting = 0` hold
    automatically, so `tiltRootsEquivMuTateGlobal` is the main bridge theorem.

## Finite étale Galois theory

The second stage of this package is documented in
[FieldGalois.md](FieldGalois.md). It proves the finite étale Galois
equivalence over arbitrary fields, identifies actual scheme geometric
points with the Galois fibre and the native étale point, and identifies
the affine étale site and abelian sheaves on it with those on the finite
continuous Galois set site equipped with jointly surjective covers.
The finite Galois refinements and automorphisms from FieldCohomology are
compatible with this geometric fibre.

## Abelian étale sheaves and discrete continuous Galois modules

[FieldGaloisModules.md](FieldGaloisModules.md) proves the full equivalence
between abelian sheaves on the small étale site of any field and arbitrary
discrete continuous integral representations of its Krull Galois group.
It identifies the stalk with the actual native geometric point, shows the
Galois action by precomposition of geometric lifts, and naturally
identifies degree-zero cohomology with the invariant submodule of the
native representation. [FieldEtaleContinuousCohomology.md](FieldEtaleContinuousCohomology.md)
identifies actual field étale cohomology naturally with native continuous
Galois cohomology in every degree, without a finite-coefficient restriction.

## Continuous absolute Galois comparison for Kummer coefficients

[GaloisKummerComparison.lean](GaloisKummerComparison.lean) compares the existing field Kummer isomorphism with the native continuous-cohomology isomorphism for the actual Galois action on roots of unity, using the same quotient by powers. It sends the existing étale connecting class to the Galois connecting class. At integral coefficient level [GaloisTateComparison.lean](GaloisTateComparison.lean) identifies the compatible roots representation with muTateGlobal over the separable closure, respecting automorphisms via muTateGlobalMap. See [the continuous Galois Kummer package](../../NumberTheory/PadicHodge/README.md#continuous-galois-kummer-theory-track-122) for the integral continuous H¹ theorem. The continuous Galois package also proves the actual rank-one integral Tate module and rational Tate tensor localization of continuous H¹. The absolute cyclotomic character used by both the Galois and geometric representations is defined in [AbsoluteCyclotomicCharacter.lean](AbsoluteCyclotomicCharacter.lean), re-exported by the existing geometric module. These are Kummer-coefficient comparisons, not a general comparison theorem for all sheaves.

## Adic cohomology and geometric Galois actions

The next stage, described in [AdicCohomology.md](AdicCohomology.md), provides
the exact inverse image of abelian sheaves on the native small pro-étale
sites, its canonical constant and topological coefficient comparisons,
and the functorial linear pullback in every degree. The integral
cohomology specializes definitionally to Mathlib's
`Scheme.EllAdicCohomology`; rational cohomology uses the actual sheaf of
continuous functions into the adic field. The geometric Galois action
comes from the actual base-change scheme, with a cyclotomic twist and
invariant submodule at the representation level.

## Actual discrete and adic coefficient sheaf comparison

[AdicCoefficientComparison.md](AdicCoefficientComparison.md) gives the
canonical identification of discrete constant sheaves with actual continuous
coefficient sheaves, the limit of the finite constant coefficient layers
as the integral adic coefficient sheaf, and the rational coefficient
sheaf as the sheaf colimit under multiplication by the prime. The comparison
respects the actual residue transitions and rational denominator maps.
These are sheaf-level theorems in the same coefficient category used by
the native adic cohomology, not a claim that higher cohomology commutes
with those limits or colimits.

## Genuine geometric Tate coefficients and the cyclotomic comparison

[GeometricTateCoefficients.md](GeometricTateCoefficients.md) identifies
the actual roots-of-unity kernels with finite geometric constant sheaves,
and their true inverse limit and rationalized sheaf with integral and
rational adic coefficients using a compatible primitive root basis.
The geometric scheme pullback on the actual roots has the native
cyclotomic factor. The resulting comparison identifies the
cohomology of the true rational Tate sheaf in every degree with the
existing scalar-twisted model for twist one, including fixed classes.

## Integral Kummer exactness and geometric connecting classes

[ProEtaleKummer.md](ProEtaleKummer.md) proves the genuine integral
Kummer short exact sequence using explicit affine covers adjoining
compatible roots, weakly étale and surjective over their bases.
The actual native connecting maps in every degree commute with
finite reduction, all power transitions, pullback and rational
localization. Base-defined multiplicative-group cohomology classes
yield actual geometric rational Tate cohomology classes in the
existing twist-one invariant module. No Picard or Chow comparison is
claimed here.

## First Chern classes of genuine scheme line bundles

[LineBundleChern.md](LineBundleChern.md) constructs the actual
multiplicative-group cohomology class of a Zariski locally free
rank-one scheme module via genuine frame transitions and native
Ext, with invariance under isomorphism and triviality on globally
trivial modules. The existing geometric HKR sheaf tensor has
product frames on common trivializing opens, via its native
pointwise restriction comparison, giving additivity of the class. Applying the
Kummer connecting maps gives integral, finite and rational first
Chern classes, finite reduction and actual geometric twist-one
Galois-invariant classes, including tensor additivity. Full Picard
comparison and descent from Chow groups are separate goals.

## What is not yet included

For general geometric cohomology, the classical finite-level inverse-system
comparison, rationalization, proper and smooth base change, Poincaré duality for smooth projective
varieties, continuity of higher geometric Galois actions, and the
l-adic cycle-class map remain separate goals.

## References

- J. S. Milne, *Étale Cohomology*, Ch. II, §1, §2 (II.2.18), and Ch. III, §§1, 4 (Prop. 4.9).
- The Stacks Project:
  - Tag 021L (Section 34.7), Tag 023Q (Lemma 35.13.7), Tag 03O4 (Remark 59.15.9),
    Tag 03PH (Lemma 59.27.2), Tag 03PI (Definition 59.27.3).
  - Tag 03PK (Section 59.28), Tag 03PL (Lemma 59.28.1).
  - Tag 03QU (Lemma 59.59.2), Tag 03QV (Example 59.59.3).

### First Chow classes and their zero schemes

[CartierChow.md](CartierChow.md) gives the zero-locus formula with actual
closed Chow pushforward and naturality under flat scheme-module pullback.

### Integral Chow groups and closed–open localization

`FieldChowLocalization.lean` proves Fulton's localization sequence
`CHₖ(Z) → CHₖ(X) → CHₖ(U) → 0` for every integer degree and every finite type
scheme over a field, including nonreduced and nonequidimensional schemes. No
dimension function is an input: the construction uses the transcendence
degree of the actual point residue field, and verifies its change by one at
every immediate specialization using Noether normalization, going-down and
the height-one hypersurface calculation. Closed and open restrictions agree
with their intrinsic gradings. The more general Noetherian version with a
chosen dimension function is `ChowLocalization.lean`. These groups quotient
native integral cycles by full principal divisors on integral closed
subschemes. No intersection product, cycle-class map or numerical quotient
is claimed here.

Two checks exercise different parts of this definition:
`chowPointEquivInt` computes CH₀(Spec K) as ℤ for every field, whereas
`dvr_chowZero_subsingleton` computes CH₀(Spec R) as zero for every discrete
valuation ring (so its closed pushforward is provably not injective): the true principal cycle of a uniformizer is the single
closed point with coefficient one. On a pure-dimensional field scheme,
`mem_degreeCycles_iff_codimension` identifies degree d−r with support in
actual Krull codimension r. `ChowGroup.existsUnique_factor_iff` gives the
precise principal-divisor condition for a cycle map to factor uniquely
through the quotient. The field localization maps use the source and
target's own residue-field gradings, without caller-supplied casts.

### Exterior products on integral Chow groups

For finite type schemes over any field, `chowExteriorTensor` in `ChowExterior.lean` constructs the integral
map `CH_i(X) ⊗ CH_j(Y) → CH_{i+j}(X × Y)`. On actual cycles it takes each
pair of closed integral subschemes to the full fundamental cycle of their
scheme product, counted with the lengths of its generic local rings. The
schemes need not be smooth, proper, reduced, equidimensional or geometrically
integral; their gradings use actual residue-field transcendence degrees.

The proof establishes the signed formula for orders and generic component
multiplicities in dimension one, identifies each actual closed-fibre local
ring, and proves that a principal divisor times an integral scheme is itself
the weighted sum of the principal divisors on all components of the product.
Closed pushforward and geometric interchange then handle arbitrary cycles and
both rational-equivalence subgroups. These are the exterior product and the
flat divisor identity in Fulton, *Intersection Theory*, §1.10 and Stacks,
[0FBV](https://stacks.math.columbia.edu/tag/0FBV) and
[0EPH](https://stacks.math.columbia.edu/tag/0EPH).

`exteriorCycle_base_field_unit` recovers the original cycle through the base
field projection. For a finite purely inseparable extension the exterior
square of its fundamental cycle is supported at a single point with
coefficient the extension degree. In contrast a finite separable extension
splits over a separably closed field into exactly its degree many points of
coefficient one; in particular the real product of two complex points has
two points. These checks use actual scheme points and local rings. Internal
intersections (diagonal Gysin), numerical equivalence and motives are not
asserted by this construction.

### Descent for Chow envelopes

Import [ChowEnvelopeDescent.lean](ChowEnvelopeDescent.lean) in the `ChowPush`
namespace. Let `f : Y ⟶ X` be proper between finite-type schemes over any
field. It is a Chow envelope if every point of `X` has a lift whose induced
residue-field map is an isomorphism; surjectivity alone is not the hypothesis.
In every integer dimension, `chow_envelope_exact` identifies the kernel of
`properChowPush f s k` with the image of the difference of the two proper
pushes from the ordinary scheme fiber square, and proves surjectivity.
`cycle_envelope_exact` gives the companion statement before quotienting.
Both statements have integral coefficients, including in positive characteristic.

The proof chooses split residue-field points on the base and on the fiber
square. Those choices act on cycles, not on Chow classes. Instead,
`IsChowEnvelope.exists_birational_lift` provides a closed integral
birational lift of every closed integral subscheme; its principal functions
have norm equal to the original downstairs function. Thus
`envelope_lifts_relations` lifts rational equivalences without division.
This is the field-base case of the [Stacks Project, Tag 0GU8](https://stacks.math.columbia.edu/tag/0GU8);
no claim is made for non-quasi-compact schemes or arbitrary dimension-function bases.

### Rational descent for any proper surjection

The [ordinary rational Chow descent theorem](RationalChowDescent.md) proves that
proper pushforward is onto and identifies its kernel with differences of the
two proper Čech projections, for Noetherian schemes locally of finite type
over any field and in every dimension.

### Proper pushforward and degree

Import [ProperChowPush.lean](ProperChowPush.lean) and open
`TruthMines.Core.AlgebraicGeometry.EtaleMotives.ChowPush`. For a proper morphism
`f : X ⟶ Y` over a field, `properChowPush f s k` acts on the actual
integer Chow groups in **every** dimension. For a commuting triangle with a
separately specified source structure map, use `properChowPushOver`.
`properChowPush_id` and `properChowPush_comp` give the functor laws.

On geometrically defined rational equivalences the proof factors through the
integral schematic image. In equal dimension the pushed divisor is the
divisor of the function-field norm; local orders are lengths, not DVR
valuations assumed on a singular scheme. In relative dimension one the
remaining coefficient is a principal-divisor degree on the integral proper
generic fiber. The proof of that degree formula passes through a graph over
the projective line and the actual divisor `[0] - [∞]`; it does not assume
that a rational function defines a morphism on the original curve.
Larger dimension drops give zero. Neither normality, smoothness, geometric
integrality nor separability is imposed on the morphism or its ambient schemes.

For `s : X ⟶ Spec K` proper, `chowDegree s : CH₀(X) →+ ℤ` evaluates a
cycle by weighting each multiplicity by its actual residue extension degree.
`chowDegree_eq_structural` identifies this with proper pushforward followed
by the canonical `CH₀(Spec K) ≃+ ℤ`, and `chowDegree_push` proves compatibility
with intermediate proper maps. `finite_residue_of_equal_dimension` and
`finite_generic_extension` prove that the degrees and the norm use genuinely
finite extensions whenever the dimension is preserved. The ambient schemes
may be nonreduced. This supplies the numerical degree map, not an internal
intersection product, a numerical-equivalence quotient, or a proof of a
standard conjecture.

References: Fulton, *Intersection Theory*, §§1.4, 1.7; Stacks Project
[02R3](https://stacks.math.columbia.edu/tag/02R3),
[02RS](https://stacks.math.columbia.edu/tag/02RS),
[02S2](https://stacks.math.columbia.edu/tag/02S2), and
[0AZ1](https://stacks.math.columbia.edu/tag/0AZ1).

### Cartier projection formulas and mixed intersection numbers

For finite-type schemes over any field, `ChowPush.proper_lineBundleCapCycles`
and `ChowPush.flat_lineBundleCapCycles` prove the two projection formulas
of [Stacks, §42.26](https://stacks.math.columbia.edu/tag/0AYA). The input
is any integral-coefficient cycle, not necessarily the fundamental cycle;
the equality takes place in the ordinary integral Chow group. The flat
map has pure relative dimension, but its source and fibres need not be
reduced or irreducible. The proper map may contract components;
inseparable degrees are included.

For a proper scheme, `ChowPush.curveIntersectionNumber` evaluates the
zero-dimensional cap by the structural degree. Under finite flat pullback
of both the curve and line bundle, this integer scales by the full
constant rank. Under arbitrary proper surjective pullback, a line bundle
is numerically trivial exactly when its pullback is, and
`ChowPush.isNefLineBundle_properSurjective_iff` gives the corresponding
nefness test (Lazarsfeld, *Positivity in Algebraic Geometry I*, Definition
1.4.1 and Example 1.4.4). These curve tests require neither generic
finiteness of the surjection nor an algebraically closed field.

On schemes in which every finite set of points lies in an affine open
(in particular all quasi-projective schemes), the formulas are equalities
of maps between Chow groups, not just evaluations on cycles:
`ChowPush.proper_affineNeighborhoodChowCap` and
`ChowPush.flat_affineNeighborhoodChowCap`. The line bundle is the actual
rank-one module sheaf; the ground field, dimension shift (flat case),
and residue-field factors are not specialized. For an ordered tuple of
line bundles on an integral class, `ChowPush.mixedChowIntersection` caps
successively and then takes the structural degree.
`ChowPush.mixedIntersectionNumber_genericDegree` shows that a dominant
proper map of integral schemes of the same dimension scales the resulting
number by the full degree of its function field extension. This does not
require the map to be finite, flat, or separable. No
higher-codimension numerical-equivalence quotient is asserted here.

### Proper-flat base change and exterior products

For every Cartesian square of finite-type schemes over any field with a
proper vertical map and a flat horizontal map of pure relative dimension
`r`, `ChowPush.properFlat_chow_square` identifies the two maps
`CH_p(X) → CH_(p+r)(Y')`. Purity after base change is proved, not
assumed. `ChowPush.finiteFlat_chow_trace` gives `f_* f^* = d` for
a finite flat map of constant rank `d`; at the cycle level the formula
uses the actual rank at each point. These are the field case of
[Stacks, Lemmas 42.15.1–2](https://stacks.math.columbia.edu/tag/02RF);
the Cartesian formula is also Fulton, *Intersection Theory*, 2nd ed.,
Proposition 1.7.

For proper maps in both factors, `ChowPush.chowExterior_proper_push`
is Fulton's Proposition 1.10(b)(i): pushing an exterior product along
the product morphism equals the exterior product of the two pushforwards.
It uses the integral Chow classes and actual scheme fibre products,
including nonreduced products over imperfect fields.

### Flat pullback and affine bundles

For a flat finite-type morphism of pure relative dimension `r`,
`chowFlatPull` maps the integral group `CH_p(Y)` to `CH_(p+r)(X)` by the
fundamental cycles of its actual scheme fibres. This includes nonreduced
fibres and nonnormal bases. It descends through the divisors of rational
functions on *all* integral closed subschemes. The comparison with the
existing exterior product is `fiberPullCycle_eq_exterior_fundamental`.
For composition and commutative diagrams, `fieldFlatChowPull` lets the
caller specify the target scheme's structure map and degree without casts.
It agrees with the existing open restriction and commutes with closed
pushforward in a Cartesian square.

Over an arbitrary field, `chowAffineBundlePull_surjective` proves that
every class on a Zariski-locally trivial affine-space bundle comes from
the base in the correct degree, with **integer** coefficients. Its charts
are Cartesian with actual relative affine schemes. They need not be global
or have linear transition maps, and the relative dimension is derived
from them. On ordinary affine space, `chowAffineSpaceTopEquivInt` gives
the integers in top dimension, and `chowAffineSpace_subsingleton`
gives zero in all other dimensions. For every separated finite-type base,
[affine homotopy and the projective cylinder](ChowHomotopy.md) additionally identify
all integral Chow groups of the constant affine-space bundle and of the relative projective line.
We do not assert injectivity on
arbitrary relative bundles, a zero-section or diagonal Gysin map, or an
internal intersection product.

References: Fulton, *Intersection Theory*, §1.7; Stacks Project,
[flat pullback](https://stacks.math.columbia.edu/tag/02S0) and
[affine bundles](https://stacks.math.columbia.edu/tag/02TS).

## First Chern operators without a projective embedding

[SeparatedChowCap](SeparatedChowCap.lean) and
[SeparatedChernCommutation](SeparatedChernCommutation.lean) give, for an
arbitrary separated finite-type scheme over a field, the integral first
Chern operator of an invertible scheme module in every degree. The
scheme can be reducible or nonreduced. There is no common-affine
neighborhood hypothesis. The operators of two sheaves commute on
arbitrary integral Chow classes, not only on fundamental classes or
after taking degrees.

- `separatedChowCap s k hM` maps `ChowGroup (.ofField s) (k+1)` to
  `ChowGroup (.ofField s) k`; `separatedChowCap_mk` computes on any
  cycle representative, and `separatedChowCap_eq_affineNeighborhood`
  identifies the earlier construction on its domain.
- `ChowPush.separatedChowCap_comm` is the full two-operator identity.
  `ChowPush.proper_separatedChowCap` and
  `ChowPush.flat_separatedChowCap` express compatibility with proper
  direct image and flat inverse image of a fixed pure fiber dimension.
- [ChowBirationalModel](ChowBirationalModel.lean) constructs
  `ChowPush.exists_proper_birational_AF_model`: an integral separated
  variety has an integral proper birational modification with common
  affine neighborhoods for finite sets of points. This is the particular
  consequence of Chow's lemma needed here. It is not a claim that all
  finite sets downstairs have affine neighborhoods or that a projective
  embedding of the modified scheme is constructed.

See [Stacks 42.28.2](https://stacks.math.columbia.edu/tag/02TI) and
[42.28.3](https://stacks.math.columbia.edu/tag/02TG) for the first
Chern assertions and [30.18.1](https://stacks.math.columbia.edu/tag/02O2)
for the proper graph construction. General bases and nonseparated
schemes are outside these statements.

## Integral projective bundle formula

For a Zariski-locally polarized projective-space bundle of relative
dimension `n` over a separated finite-type scheme over **any field**,
[ProjectiveBundleChowFormula](ProjectiveBundleChowFormula.lean) constructs
`ProjectiveSpace.projectiveBundleChowEquiv`. In each integer dimension
`p`, it identifies the finite sum of the base groups `CH_(p-j)`,
for `0 ≤ j ≤ n`, with `CH_p` of the total scheme, integrally. Its
[coordinate formula](ProjectiveBundleColumns.lean) sends each column
through flat pullback followed by exactly `n-j` applications of the first
Chern operator of the positive line. Proper pushforward kills smaller
powers and recovers the input for power `n`
([degreewise proper-push formula](ProjectiveBundleColumns.lean);
[graded normalization](ProjectiveBundleMoments.lean)).

The bundle is supplied as a morphism of schemes with a module sheaf.
Its charts are Cartesian identifications with the genuine
polynomial Proj construction, identifying the sheaf with the
[positive twisting sheaf](ProjectiveTwistingModule.lean). The line on
standard projective space is generated by the
[coordinate quotient](ProjectiveTautologicalQuotient.lean). Properness,
flatness, invertibility of the sheaf, fiber dimension, and the Chow
formulas follow from these charts; no global trivialization or Chow
descent axiom is an input. The [free bundle witness](ProjectiveBundleCharts.lean)
is defined in all ranks. For relative dimension one the [binary comparison](ProjectiveLineBundleComparison.lean)
identifies the established projective line, its structural map and positive
twist. Its marked-section ideal is instead the negative hyperplane line.
The chapter proves the formula for a **given** geometric bundle. It
does not construct relative Proj of a sheaf of symmetric algebras,
higher Chern classes, or homotopy invariance for a general vector bundle.

Source: [Stacks Project, §42.36, Lemmas 1–2](https://stacks.math.columbia.edu/tag/02TV).
Writing rank `r=n+1`, the source's indices are `k=p−n` and `i=n−j`.
The positive-line convention agrees with
[Stacks, §27.21](https://stacks.math.columbia.edu/tag/01OA).

## Projectivization of a locally free sheaf

Start with an actual sheaf of modules `E` on a scheme `X`, locally
isomorphic to a fixed finite direct sum of the structure sheaf. The
[relative construction](RelativeProjectivization.lean) glues the schemes
`Proj(Sym Γ(U,E))` on affine frame opens via the maps induced by
restriction of sections. The theorem `Relative.affineChart_isPullback`
identifies these charts as Cartesian squares over the base. This construction
does not require a preferred frame or a globally free sheaf. The
[frame comparison](NativeVectorFrames.lean) identifies fixed-rank frames
with native free sheaf isomorphisms, implies native local freeness, and
recovers the existing line-bundle predicate in rank one.

On a semi-separated base, the [twists](RelativeTwistingSheaf.lean)
restrict to the ordinary sheaves of homogeneous fractions in every
nonnegative degree (`Relative.twistOnChart`); all of them are
[invertible](RelativeProjectiveBundle.lean) (`Relative.twist_isLine`). In degree one they carry
the [tautological epimorphism](RelativeTautologicalEpimorphism.lean)
`Relative.tautologicalQuotient : π*E ⟶ O(1)`. On any affine frame open
the adjoint maps a section to its homogeneous linear function. The
epimorphism is local on the projective bundle; it does not assert
surjectivity on global sections.

For a separated finite-type scheme over any field and a locally free sheaf
of rank `n+1`, [`Relative.projectiveBundleFormula`](RelativeProjectiveBundleChow.lean)
gives the integral Chow equivalence in every dimension, with the column
formula described above. No projective-space bundle, chart-to-Chow
identification, or polarization is assumed as an additional input.
Over an affine base the [module version](AffineProjectiveBundleChow.lean)
takes any finite projective module of constant positive rank and uses its
symmetric-algebra Proj directly, without a global freeness hypothesis.

The construction follows [Stacks §27.15](https://stacks.math.columbia.edu/tag/01NM)
(gluing) and [§27.21](https://stacks.math.columbia.edu/tag/01OA)
(quotient convention). The Chow statement is the field-base case of
[Stacks Lemma 42.36.2](https://stacks.math.columbia.edu/tag/02TX) and
Fulton, *Intersection Theory*, Theorem 3.3(b). The full universal property
of relative Proj for arbitrary graded algebras, higher Chern classes, and
homotopy invariance for the total space of an arbitrary vector bundle
are not claims of this chapter.

## Vector-bundle homotopy on integral Chow groups

Let `X` be separated and of finite type over a field, and let `E` be a
locally free sheaf of constant rank `r`. In the quotient convention of
[Stacks §27.6](https://stacks.math.columbia.edu/tag/01M1), the total
space `V(E) = Spec_X Sym(E)` parametrizes linear forms on `E`. No
global frame, regularity or reducedness is required.

[VectorTotalSpace.chowHomotopy](VectorBundleHomotopy.lean) identifies
`CH_p(X)` with `CH_{p+r}(V(E))` for every integer `p`, including
rank zero. Its forward map is geometric flat pullback along the
bundle projection (`chowHomotopy_apply`). This is the field-base form of
[Stacks Lemma 42.36.3](https://stacks.math.columbia.edu/tag/02TY).

The [affine chart](VectorBundleOpenChart.lean) identifies the actual
total space with the complement of `P(E)` in `P(E ⊕ O)`. Localization
and projective pushforwards of successive powers of the hyperplane
class detect a class in the kernel, without a splitting of `E` or
injectivity of the hyperplane pushforward. In rank zero the projection
itself is an isomorphism. No Gysin maps are asserted here.

## Grothendieck’s integral Chern operations

For a finite locally free scheme module `E` of constant rank `r` on a separated finite-type scheme over any field, `Projectivization.Relative.chowChern` gives the integral homomorphism from `CH_p(X)` to `CH_{p-i}(X)` in every degree. These are the higher Chern operations on **ordinary** Chow groups, not Bloch’s higher Chow groups. The construction uses the unique coefficients of the signed projective relation for the quotient convention on the genuine `P(E)` and its tautological `O(1)`. Order zero is the identity even in rank zero, orders above the rank vanish, and for a line module the first Chern operation is its Cartier cap on every integral Chow dimension.

The arbitrary scheme base-change map gives a Cartesian square and identifies the actual pulled `O(1)` and quotient epimorphism. On frame charts the comparison is the homogeneous map sending a vector to its transported linear polynomial; preserving a common epimorphism rules out an undetected twist by a line from the base. Thus `chowChern_proper` and `chowChern_flat` use the actual proper push and flat pull without requiring a separate comparison square or a polarization isomorphism. The flat formula uses the specified pure relative dimension. See [Stacks Definition 42.37.1](https://stacks.math.columbia.edu/tag/02U0) and [§42.38, Lemmas 2–5](https://stacks.math.columbia.edu/tag/02U4). No Whitney formula, refined Gysin compatibility, or general bivariant Chern-class construction is asserted.

## Simultaneous splitting for actual vector sheaves

[SimultaneousChowSplitting](SimultaneousChowSplitting.lean) proves the geometric and homological clauses of [Stacks, Lemma 42.43.1](https://stacks.math.columbia.edu/tag/02UL) over a field. On any separated finite-type base, `Projectivization.simultaneous_chow_splitting` constructs **one** tower of projective bundles for any finite collection of finite locally free sheaves of specified ranks. Each pullback has a filtration by line quotients, and after **each** change of base to a separated finite-type scheme over the field, the ordinary integral Chow pullback in **every** integer dimension has an additive left inverse. The test morphism need not be flat. The allowed isomorphism and composition stages in `ProjectiveSheafTower` do not add arbitrary proper-flat morphisms.

The universal quotient on the genuine Grothendieck projectivization has a locally free kernel of rank one less. The local splittings preserve the actual short exact sequences under arbitrary pullback. Rank zero is the zero sheaf, rank one is already a line, and in rank two the universal sequence gives the two line factors on a single projectivization. At each projective stage the Chow retraction integrates the top power of the positive hyperplane class along the proper projection. No global direct-sum splitting, Whitney formula, general bivariant Chow ring, or additional projective-morphism predicate is asserted.

## Whitney sum on integral Chow groups

For a short exact sequence of finite locally free sheaves `0 → K → E → F → 0` of specified constant ranks on a separated finite-type scheme over any field, [ChowWhitneySum](ChowWhitneySum.lean) proves `totalChern_shortExact`: the total class of E acts as the product of the total classes of K and F. Its coefficient of order i is the genuine Grothendieck operator on ordinary integral Chow homology; all coefficients above the rank are zero. [WhitneyChowCoefficients](WhitneyChowCoefficients.lean) gives the formula on a single class in every integer dimension (`chowChern_shortExact`), commutation of the two total operators, and the formula for the inverse-image sequence on every separated finite-type test scheme. No flatness of the change of test scheme or global splitting of the sequence is required. This is the Chow-homological form over a field of [Stacks, Lemma 42.40.3](https://stacks.math.columbia.edu/tag/02UI), not a construction of the general bivariant Chow ring over arbitrary bases.

The closed immersion `P(F) → P(E)` is formed from the actual epimorphism. For a kernel line its equation is the zero of the tautological section; arbitrary change of base preserves the scheme-theoretic equation, including multiplicities. The resulting Cartier cap and the monic projective relation recover the line-kernel formula. Pullback to the actual projectivization of a higher-rank kernel is injective on Chow groups. Pushing out the inverse-image sequence along the tautological quotient line gives two extensions by the same smaller kernel, completing the induction.

## Chern character on rational Chow groups

For finite locally free sheaves of specified constant ranks on a separated finite-type scheme over any field, [HomogeneousChowCharacter](HomogeneousChowCharacter.lean) proves exact-sequence additivity (`chowCharacterAt_shortExact`) and tensor multiplicativity (`chowCharacterAt_tensor`) on ordinary rational Chow homology in every integer dimension. These are the Chow-homological statements of [Stacks, §42.45, Lemmas 2–3](https://stacks.math.columbia.edu/tag/02UM). The tensor is the actual sheaf tensor product; neither a global decomposition nor smoothness or reducedness is assumed. A simultaneous flag tower detects equality after pullback. [NewtonTensorDescent](NewtonTensorDescent.lean) first proves the binomial tensor formula integrally, before division by factorials; [RationalChowCharacter](RationalChowCharacter.lean) packages the normalized components as a series. [ChowCharacterNormalization](ChowCharacterNormalization.lean) gives the signed Newton recurrence, identifies the first two integral numerators with c₁ and c₁²−2c₂, and gives `chowNewtonAt_tensor` directly on the integral groups including torsion, and [ChowCharacterFunctoriality](ChowCharacterFunctoriality.lean) gives proper pushforward and flat pullback of pure relative dimension on the individual rational groups. This does not assert a comparison with Hochschild homology, a general bivariant Chow theory, or Riemann–Roch.

## Top Chern class of the zero scheme of a section

[TopChernExpectedZeros](TopChernExpectedZeros.lean) proves the integral Chow
homology form over a field of [Stacks, Lemma 42.44.1 (0FA9)](https://stacks.math.columbia.edu/tag/0FA9).
On a separated finite-type test scheme of dimension at most n, a section
of a rank-r bundle with zeros of dimension at most n−r computes the top
Chern operation on the n-dimensional fundamental cycle. The regular-sequence
condition is imposed only at generic points of the zero scheme of dimension
n−r. Lower-dimensional components, nilpotents, and characteristic are not
excluded. The result in the individual Chow group is
`chowChern_of_section_zeros`; the test morphism need not be flat. The zero
ideal is the image of evaluation by the dual, and its scheme-theoretic
formation commutes with arbitrary base change between Noetherian schemes.
Constant rank is needed only on the test scheme, including for the
individual-group proper-push formulation.

[VectorZeroSelfIntersection](VectorZeroSelfIntersection.lean) also gives
`VectorTotalSpace.zeroSection_selfIntersection` on every integral Chow
class and in every rank, including zero. Because the convention is
V(E) = Spec Sym(E), the normal fiber is dual to E, and the inverse
homotopy applied to the zero-section pushforward acts by (−1)ʳ cᵣ(E).
No general excess-intersection theorem or arbitrary-base bivariant
theory is asserted.

[VectorSubbundlePush](VectorSubbundlePush.lean) proves the nonzero subbundle
case as well: [Stacks, Lemma 42.44.2 (0FAA)](https://stacks.math.columbia.edu/tag/0FAA)
over every field on separated finite-type bases, with constant ranks but
without a splitting assumption. Given an exact sequence of locally free
sheaves K → E → F, the closed immersion i : V(F) → V(E) sends the flat
pullback of any integral Chow class to the flat pullback of its product
with (−1)ʳ cᵣ(K), where r is the kernel rank. In the total space convention
Spec Sym(E), the normal quotient is dual to K; see
[Stacks, Lemma 42.43.3 (0FA5)](https://stacks.math.columbia.edu/tag/0FA5).
The individual-group formula is `VectorTotalSpace.affineQuotient_push_chow`;
`affineQuotient_on_chart` identifies the immersion with Spec of the actual
induced map of symmetric algebras, not a chosen coordinate embedding.

[ProjectiveSegreMoments](ProjectiveSegreMoments.lean) implements the geometric
Segre operations of Fulton, *Intersection Theory*, §§3.1–3.2. In quotient
projectivization the unsigned moments compute the Segre classes of the dual.
Multiplication by (−1)ⁱ recovers the coefficients of Fulton’s s(E) = c(E)⁻¹. The completion formula
`totalSegre_coeff_completion` includes bundles of rank zero. For positive
quotient rank, `projectiveQuotientPush_of_exact` calculates the entire
projective direct image on every hyperplane column (Fulton, Example 3.2.17). Neither construction
assumes the general excess-intersection formula or a bivariant theory over
arbitrary bases.

### Finite étale direct image and the trace method

[FiniteEtaleLocalSplitting.lean](FiniteEtaleLocalSplitting.lean) realizes
[Stacks, Lemma 41.18.3](https://stacks.math.columbia.edu/tag/04HN) on actual
Mathlib schemes: every point has an étale neighborhood over which a finite
étale map is a coproduct of finitely many identities. The construction uses
Mathlib's finite-split algebra theorem after restricting to a neighborhood
of constant rank.

[EtaleSeparatedShriekDirect.lean](EtaleSeparatedShriekDirect.lean) builds
the canonical graph-extension comparison of Stacks, Lemma 59.70.6 using
the genuine slice presheaf, sheafification, and direct image. In
[FiniteEtaleTrace.lean](FiniteEtaleTrace.lean),
`extensionToDirectIso` proves [Stacks, Lemma 59.70.7 (03S7)](https://stacks.math.columbia.edu/tag/03S7)
for arbitrary finite étale morphisms and abelian étale sheaves. Its
`directImageGeometricStalkFormula` identifies the ordinary direct-image
stalk with the finite product of actual upstairs stalks. The direct-image
functor is exact. The natural trace `traceNatTrans` is the fold of the
extension presheaf; `trace_split` computes its value on any split
neighborhood, and `restrictionTrace_degree` gives the composition with the
actual restriction unit as multiplication by the common geometric degree.

[FiniteEtaleCohomologicalTrace.lean](FiniteEtaleCohomologicalTrace.lean) proves
the all-degree direct-image cohomology comparison `finiteCohomologyIso`,
the finite-étale case of [Stacks, Proposition 59.55.2 (03QP)](https://stacks.math.columbia.edu/tag/03QP)
(`higherFiniteDirectImageZero`), and the trace method
`cohomTrace_restriction` and `cohomRestriction_injective` from
[SGA 4, Exposé IX, §5; Stacks, Section 59.66 (03SH)](https://stacks.math.columbia.edu/tag/03SH).
The degree is the number of actual geometric lifts of each point, with
`splitLiftCard` relating it to the local splitting. The construction uses
native `Sheaf.H` and the existing Ext adjunction, not an auxiliary
cohomology theory. No connectedness, algebraic closure of the base, or
constant-coefficient assumption is imposed.

### The étale structure sheaf and strict henselization

[EtaleStructureSheaf.lean](EtaleStructureSheaf.lean) constructs the genuine
ring-valued structure sheaf on the small étale site (Stacks, Section 35.8):
its section ring is the actual global ring of the étale scheme, and its
underlying presheaf is represented on the big site by the affine line.
[EtaleStructureGerm.lean](EtaleStructureGerm.lean) defines the geometric
stalk as the native point colimit, proves that evaluation has kernel the
maximal ideal, and makes it a henselian local ring. A simple root on a
pointed neighborhood is lifted by the actual derivative-localized
standard étale pair. The finite polynomial coefficients in a germ lift
on a single pointed neighborhood.

[StrictHenselization.lean](StrictHenselization.lean) constructs the strict
henselization of every local ring (R) with respect to Mathlib's canonical
separable closure of its residue field, as in [Stacks, Algebra,
Lemma 10.155.2 (04GP)](https://stacks.math.columbia.edu/tag/04GP) and the
strict case of [Étale Cohomology, Theorem 59.32.8 (03QL)](https://stacks.math.columbia.edu/tag/03QL).
Here `strictHenselization R` is the actual étale structure stalk at the
canonical geometric closed point of the local spectrum. Theorems
`strictResidueEquiv`, `strictResidueEquiv_base`,
`baseMap_faithfullyFlat` and `baseMap_maximalIdeal` establish that the ring is strictly henselian, with separably closed
residue field and compatible residue extension,
faithfully flat local base map, and extended maximal ideal. The
equational flatness criterion is applied after refining a finite
relation to an affine étale neighborhood. The maximal-ideal formula
uses the reduced Artinian algebra in the residual étale fiber.
The `strictHenselization_universal` theorem gives the unique extension to
a henselian local target with a specified compatible residue map.

[StrictHenselizationColimit.lean](StrictHenselizationColimit.lean) shows
that affine pointed étale neighborhoods are cofinal in the true
point category, that each stage is an étale algebra over (R), and
that `affineAlgebraCoconeIsColimit` is an actual filtered colimit in
the category of commutative rings under (R). All definitions use
Mathlib schemes, ring homomorphisms, the small étale site, and the
native geometric point functor. No axiomatic strict henselization
ring, abstract replacement site, or arbitrary-scheme stalk-comparison
hypothesis is introduced.

[EtaleGeometricGerm.lean](EtaleGeometricGerm.lean) constructs the
canonical map `ordinaryGermMap` from the Zariski local ring to the
actual geometric étale structure germ and proves compatibility
with evaluation. Its `extendOverScheme` is the general lifting
construction for any scheme and any henselian local target with a
compatible residue point. The preceding local-spectrum strict
henselization uses this same construction.

[GeometricStrictHenselization.lean](GeometricStrictHenselization.lean)
proves [Stacks, Lemma 59.33.1 (04HX)](https://stacks.math.columbia.edu/tag/04HX).
For any scheme and any separably closed geometric point,
`geometricStrictHenselizationIso` identifies the actual geometric
structure stalk with the strict henselization of the ordinary local
ring, and `geometricStrictHenselizationIso_base` verifies the
ordinary local-ring map. The comparison preserves evaluation into
the original geometric point field
(`geometricStrictHenselizationIso_evaluation`).
`geometricEvaluation_range_iff` identifies the image of evaluation
as exactly the separable algebraic elements over the ordinary
residue field. The proof first gives inverse maps at the canonical
separable-closure point and then invokes the genuine point-fiber
bijection `extendFiberPoint_bijective`: arbitrary étale residue
extensions at points are separable, so extending the separably
closed field changes no actual pointed étale colimit. There is
no noetherian hypothesis.

### Finite algebras over henselian local rings

[HenselianFiniteAlgebra.lean](HenselianFiniteAlgebra.lean) proves
[Stacks, Lemma 59.32.5 (03QJ)](https://stacks.math.columbia.edu/tag/03QJ),
using the finite-algebra characterization in
[Algebra, Lemma 10.153.3 (04GG)](https://stacks.math.columbia.edu/tag/04GG) and
[Lemma 10.153.4 (04GH)](https://stacks.math.columbia.edu/tag/04GH).
Every module-finite algebra over an arbitrary henselian local ring
is a finite product of module-finite henselian local algebras
(`exists_finite_henselian_product`). The factors are actual
quotients by the complements of a complete orthogonal idempotent
family, and `finiteComponentEquiv` gives their actual algebra
product isomorphism. There is no étale, flatness, or noetherian
hypothesis on the finite algebra.

The proof uses Mathlib's étale neighborhood splitting of finite
fibers and the actual henselian-local residue-point lifting
(`exists_etale_retraction_at`, via the existing smooth lifting theorem)
to descend the complete idempotent family. The existing
`SingularTame.closedResidueModel` is shared with the prime-curve
module through `LocalResidueField.lean`. It then proves `finiteLocal_henselian`: for a monic
polynomial over a finite local algebra, the idempotent factor of
the actual monic root algebra containing a simple residual root
has bijective scalar map. Injectivity uses its unit coefficient
in the true power basis; surjectivity uses the residual simple
factor and Nakayama's lemma. The residue field also remains
separably closed when the base is strictly henselian
(`finiteLocal_residue_isSepClosed`).

### Finite morphisms: direct-image stalk formula

`FiniteDirectImage.lean` proves the abelian-sheaf case of the Stacks Project,
[Lemma 59.55.2 (03QP)](https://stacks.math.columbia.edu/tag/03QP).
For an arbitrary finite scheme morphism, `finiteGeometricLifts` proves that
the actual lifts of an algebraically closed geometric point form a finite
type; `finiteDirectImageStalkFormula` identifies the genuine small étale
direct-image stalk with the product of the upstairs stalks over those lifts.
The map is explicitly restriction on germs, and `finiteStalkMap_natural`
proves its naturality in the sheaf. The same package proves
`finiteDirectImage_shortExact` and `higherFiniteDirectImageZero` (every
positive right-derived small étale direct image vanishes). It assumes no
étaleness, no splitting of the finite morphism before strict localization,
and no proper-base-change axiom.

The affine-neighborhood colimit, Henselian finite-component lifting and
simultaneous pointed refinements in the supporting modules supply the
geometric proof. The earlier finite-étale vanishing result now refers to
this stronger theorem; finite-étale trace still uses its separate
finite-étale-specific construction.

### Higher multiplicative-group cohomology over C1 fields

`FieldGmCohomology.lean` identifies the actual small étale multiplicative
group under the finite Galois-site equivalence with the native discrete
representation on separable-closure units. Its all-degree comparison
`gmEtaleContinuousEquiv` uses the genuine Galois action, not just an
abstract group identification. The C1-field result
`gmEtaleH_subsingleton_of_C1` and the transcendence-degree-one result
`gmEtaleH_subsingleton_of_trdeg_one` prove vanishing in every positive
degree. The latter is Stacks Project
[Lemma 59.67.12 (03RG)](https://stacks.math.columbia.edu/tag/03RG),
with no finite-generation or characteristic restriction.
The proof uses the strict cohomological dimension bound and C1 unit
cohomology in the corresponding shared group-cohomology and field-theory
modules.

### Fundamental divisor sequence on the small étale site of a curve

`FundamentalDivisorSequence.lean` proves the Stacks Project
[Theorem 59.68.1 (03RI)](https://stacks.math.columbia.edu/tag/03RI).
For every regular integral Noetherian scheme of dimension one,
`fundamentalDivisorSequence_shortExact` gives the actual short exact
sequence of abelian sheaves
`Gm_X → j_* Gm_η → ⊕_(x closed) i_x* ℤ`.
Here `j` is the generic-point scheme morphism, each `i_x` is the actual
residue-field scheme morphism, and the coproduct is formed in sheaves
(the constants are universe-lifted integers).
The theorem `divisorMap_stalk_normalized` identifies the divisor morphism
at each closed geometric point with normalized order of vanishing on
units of the genuine generic stalk, with the constant section 1 fixing
the sign. The quotient's generic stalk is zero.

The supporting modules establish the DVR property for geometric germs
(`RegularCurveGerms.lean`), the fraction-ring identification for the
generic direct-image stalk even on nonaffine curves
(`EtaleGenericRingStalk.lean`), the order map's kernel and surjectivity
(`EtaleCurveDivisorStalk.lean`), and the global supported generators
obtained by gluing local prime equations
(`EtaleCurveDivisorSupport.lean`). The divisor map and its exactness are
constructed rather than assumed, using the existing small étale
topology and enough geometric points.

### Higher multiplicative-group cohomology of smooth curves

`EtaleCurveGmHigherVanishing.lean` proves Stacks Project
[Theorem 59.68.5](https://stacks.math.columbia.edu/tag/03RH).
For an integral smooth algebraic curve over an algebraically closed field,
`EtaleAlgebraicCurveGmVanishing.smoothFiniteTypeCurveHigherVanishing` establishes
vanishing of the actual small étale cohomology of Gm in every degree at least
two. The regular integral Noetherian curve variant takes the explicit C1
function-field and separably closed residue-field hypotheses; these are
proved from smoothness and the actual algebraic curve structure in the
algebraically closed field case.

`EtaleFieldGmDirectVanishing.lean` proves all positive higher direct images
and global higher cohomology of the direct image of Gm for a morphism from
the spectrum of a C1 field. `EtaleCompactCoproduct.lean`,
`EtaleCechResolution.lean` and `EtaleCompactCechAcyclicity.lean` establish
the finite-support description of sections on compact étale objects, actual
augmented Čech resolution and cochain exactness, and the vanishing of
positive cohomology of a coproduct of cohomologically acyclic sheaves on a
Noetherian scheme. The fundamental divisor sequence then proves the
curve theorem by the native cohomology long exact sequence.
