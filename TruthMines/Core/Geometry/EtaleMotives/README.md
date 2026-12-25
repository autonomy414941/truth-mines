# Étale cohomology, algebraic cycles, and integral Chow groups

Maintainer-approved Core foundation track: `padic-hodge-and-motives`
(Track 12, items 2–3 in [FOUNDATIONS.md](../../FOUNDATIONS.md)).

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

### Proper pushforward and degree

Import [ProperChowPush.lean](ProperChowPush.lean) and open
`TruthMines.Core.Geometry.EtaleMotives.ChowPush`. For a proper morphism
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
gives zero in all other dimensions. We do not assert injectivity on
arbitrary relative bundles, a zero-section or diagonal Gysin map, or an
internal intersection product.

References: Fulton, *Intersection Theory*, §1.7; Stacks Project,
[flat pullback](https://stacks.math.columbia.edu/tag/02S0) and
[affine bundles](https://stacks.math.columbia.edu/tag/02TS).

### Ringed-site cohomology and finite or adic coefficients

For a commutative ring sheaf on a site whose native abelian and
module sheaf categories have enough injectives, `moduleCohomologyEquiv`
identifies Ext from the
actual unit module with cohomology of the underlying abelian sheaf in
every nonnegative degree. No terminal object or torsion-freeness of
the coefficient ring is required. The site object, site morphism and
coefficient universes are independent; the native equivalence of
module-sheaf categories with a small model proves their Grothendieck
abelian property on essentially small sites. The existing dense
module-sheaf equivalence with the essentially small affine étale
basis proves the same for actual modules on the small étale site.
Forgetting commutative rings preserves any existing limit, irrespective
of the diagram object universe, so the actual ring-valued sheaf
also exists without raising the ordinary small étale coefficients.
The comparison is the exact forgetful functor on Ext
precomposed with the canonical integer-to-unit map. It is natural in
the coefficient module, commutes with connecting homomorphisms, and
agrees with global-section evaluation in degree zero.

The comparison over each site object U is also proved:
`moduleSectionsGeneratorHomEquiv` identifies the free module sheaf
on the universe-resized representable with the representing object
for actual sections over U. `moduleObjectCohomologyEquiv` identifies
its Ext with the Ext defining abelian cohomology over U. When
coefficients occupy the site hom universe,
`moduleObjectCohomologyEquiv_native` has exactly Mathlib's existing
`Sheaf.H'` as target, and the unlifted representable free module has
its actual section-representing universal property. These give both
global and object-local comparisons in Stacks Lemma 21.12.4.

The proof establishes `ext_forget_injective_vanishes`: positive Ext
from any pointwise torsion-free abelian sheaf to the underlying
abelian sheaf of an injective module sheaf vanishes. The canonical
comparison is deduced by dimension shifting. The induction uses the
native sheafification adjunction and the existing diagram scalar
extension, preserving a monomorphism whenever its quotient is
torsion-free. It does not require flatness of the coefficient rings.

`adicCommRingSheaf` is the actual ring sheaf of continuous functions on
the pro-étale site, whose underlying coefficient sheaf is the one
already used by the native cohomology groups.
`adicRingCohomologyEquiv` applies the comparison in every degree to
any topological commutative ring, including discrete `ZMod (ℓ^n)`,
integral and rational ℓ-adic coefficients.

References: Stacks Project, Cohomology on Sites,
[Stacks Lemma 21.12.4](https://stacks.math.columbia.edu/tag/03FD);
Bhatt–Scholze, *The pro-étale topology for schemes*, Lemma 4.2.12 and
Definition 6.8.1. No cup product, graded-commutativity, cycle-class or
duality theorem is claimed here.
