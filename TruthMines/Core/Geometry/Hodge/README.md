# Complex geometry and Hodge theory

Maintainer-approved Core foundation track: `hodge-abelian-geometry`.

## Smooth Chern–Weil character

[ChernWeil/](ChernWeil/README.md) develops genuine complex-valued de Rham
forms and cohomology on finite-dimensional real manifolds. It proves the
degreewise Chern-character formula for smooth idempotents, including
invariance under algebraic equivalence, block additivity, and tensor
multiplicativity. Smooth complex bundles with finite coordinate model
fiber on compact Hausdorff bases admit genuine finite projector
presentations. Their classes are invariant under smooth complex bundle
isomorphisms, their degree-zero component is the rank, and their native
tensor bundles satisfy the same character formula in every degree.
For a native holomorphic bundle on a compact complex manifold, its
degree-`2n` character has a genuine closed `(n,n)` representative.
These results use the same covector exterior product as the
complex-torus modules below and are not restricted to tori.

## The Chern character and generalized semiregularity

[Semiregularity/](Semiregularity/) proves the small-extension
obstruction assertion of Bandiera, Lepri and Manetti,
[*L-infinity liftings of semiregularity maps via Chern–Simons classes*](https://arxiv.org/abs/2111.12985),
Definitions 2.1, 2.2, 2.5 and 2.9 and the consequence of Corollary 2.10.
The proof uses direct polynomial transgression and exact linearization
over the small ideal. It does not construct the full L-infinity lifting.

* [Pair](Semiregularity/Pair.lean) uses an internally integer-graded
  associative algebra A over a characteristic-zero field, a degree-one
  derivation D, curvature F with D² = [F,−] and DF = 0, and a homogeneous
  D-stable Lie ideal I containing F. The graded commutator subspace is
  denoted by [A,A]. The map [sigma](Semiregularity/Cohomology.lean)
  sends [z] in H²(A/I) to [Fᵏz]/k! in degree 2k+2 of
  A/([A,A] + Iᵏ⁺¹A). These are quotient complexes, and I need not be
  an associative ideal.
* [Pair.small_extension](Semiregularity/SmallExtension.lean) constructs
  the obstruction in J ⊗ H²(A/I) for a surjection B → C of commutative
  coefficient algebras with kernel J. The preimage of the parameter
  ideal annihilates J. The class is independent of the cochain lift
  and representative modulo I. It vanishes exactly when the
  Maurer–Cartan representative lifts, and every sigma kills it.
  The proof needs no finiteness condition on J. The assertion is at
  the level of Maurer–Cartan elements, before quotienting by gauge.
* [WeightedBundleCharts.chern_semiregularity](Semiregularity/ChernConnection.lean)
  specializes the theorem to the actual Chern connection of a
  holomorphic bundle presented in weighted charts. The endomorphism
  algebra is a parallel projector corner of matrices of smooth forms.
  Its trace gives [Tr(Fᵏz)]/k! in H²ᵏ⁺²(Ω/Fᵏ⁺¹Ω), with holomorphic
  filtration on the full smooth de Rham complex. The uninserted power
  traces agree in cohomology with the projector forms in Chern–Weil
  theory. [Filtration](Semiregularity/Filtration.lean) proves
  multiplicativity and differential stability of this filtration
  using the circle action on covectors and actual chart derivatives.
* [Torus.sigma_one_injective](Semiregularity/TorusInjective.lean)
  uses the flat Kähler form as central curvature on the scalar smooth
  exterior algebra of a compact complex torus of dimension at least
  three. The first positive component is nonzero and injective on all
  of H²(A/I). The proof combines the Fourier contraction for smooth
  Dolbeault forms, Hard Lefschetz and the invariant representative of
  a smooth de Rham class. This scalar example assumes no integral
  polarization or realization by a line bundle.

These are fixed-manifold statements. Identification with sheaf
deformation functors, variation of the complex structure, and
algebraicity of Hodge classes remain separate questions.

## Complex tori

`ComplexTori/Periods.lean` proves the forward Riemann period relations for
principally symplectically marked complex tori in every finite dimension.
The first half of the marking is a complex basis. Its coordinates give a
symmetric period matrix with positive definite imaginary part, and the
complex-linear change of coordinates descends to a continuous additive
equivalence, with continuous inverse, on the actual Mathlib quotients.
The file also gives the quotient covering, its charts, and compactness.

`ComplexTori/Converse.lean` proves that any symmetric period matrix with
positive definite imaginary part gives the actual discrete full period
lattice and an integral Riemann form with the required principal marking.

`ComplexTori/Atlas.lean` shows that chart transitions on the same quotient
are locally lattice translations. This gives the analytic Mathlib
manifold structure and proves that the period normalizer and its inverse
are analytic for these structures.

`ComplexTori/GenusOne.lean` connects the normalized one-dimensional
period lattice with the pair of periods and exponential membership
criterion used by the BSD regulator. The previous period-set API is the
carrier of the native integer submodule.

`ComplexTori/Torsion.lean` proves that multiplication by any positive
integer `n` on the actual quotient is surjective and identifies its
native Mathlib kernel, `AddSubgroup.torsionBy (ComplexTorus L) n`, with
`(ZMod n) ^ ι` via the `1/n`-scaled coordinates of any integral basis.
Every fiber has `n ^ (2 * finrank ℂ V)` points.

This development states the period theorem for a marked lattice. It does
not assert the algebraicity of the torus, existence of a polarizing line
bundle, or any Hodge-cohomology theorem.

Reference: Birkenhake and Lange, *Complex Abelian Varieties*, Ch. 4, §2,
"The Riemann Relations."

## Hermitian polarizations

`ComplexTori/Hermitian.lean` proves that Riemann forms on a lattice
correspond bijectively to positive definite Hermitian sesquilinear forms
whose imaginary part is integral on the lattice, via
`H(u, v) = E(u, iv) + iE(u, v)` and `E(u, v) = Im H(u, v)`.
Both round trips are the identity
(`riemannFormEquivHermitianPolarization`). The Hermitian side uses Mathlib
sesquilinear forms with conjugate-linearity in the first argument.
On a full discrete lattice this is the Hermitian form attached to its
complex-torus polarization; the construction does not assert a
polarizing line bundle.

Reference: Birkenhake and Lange, *Complex Abelian Varieties*,
Ch. 2, §1 and Ch. 4, §1.

## Maps and polarized complements

`ComplexTori/Morphisms.lean` classifies every holomorphic map from a
compact complex torus to a complex lattice quotient as an affine map
induced from the covering vector spaces. The linear part is unique and
sends source periods into target periods; the converse constructs the
holomorphic map directly on the quotient.

`ComplexTori/Poincare.lean` proves Poincaré complete reducibility in
its analytic form. For any injective holomorphic group homomorphism
from a compact complex torus into a polarized one, the orthogonal
complement has a full lattice, a restricted Riemann form and a
holomorphic closed embedding. Addition is a surjective finite covering
of the original torus by the product. This does not assert algebraization
or comparison with scheme or sheaf cohomology.

Reference: Ribet and Stein, *Lectures on Modular Forms and Hecke
Operators*, Chapter 13, Theorem 13.3.8.

## Dual lattices and polarization isogenies

`ComplexTori/DualLattice.lean` identifies the dual lattice
`L̂ = {v | E(v, L) ⊆ ℤ}` of a Riemann form using Mathlib's
`BilinForm.dualSubmodule`. It proves nondegeneracy of the form,
`L ⊆ L̂`, the discrete full lattice structure on `L̂`, biduality,
some nonzero integer multiplier `d` with `d • L̂ ⊆ L`, and
`L̂ = L` for a principal marking. The proof chooses a Gram determinant
as the multiplier. The identity on the covering complex vector space
induces a surjective analytic map of the actual torus quotients
`V ⧸ L → V ⧸ L̂` with finite kernel.

This is the lattice-level polarization isogeny. Neither identification
with the conjugate-linear-functional dual torus nor with the Picard
variety is asserted. See Birkenhake and Lange, *Complex Abelian
Varieties*, Ch. 2, §4 and Ch. 4, §1 (1st ed.), and
[Snowden's analytic notes](https://public.websites.umich.edu/asnowden/teaching/2013/679/L03.html).

## The smooth de Rham complex of a compact torus

`ComplexTori/DeRhamForms.lean` uses the real tangent spaces of the same
quotient atlas. Smooth complex-valued forms pull back to the cover;
periodic smooth forms descend, and the pullback is faithful.

`ComplexTori/DeRham.lean` gives the ordinary exterior derivative in
these covering coordinates and its closed-modulo-exact cohomology.
The theorem `torusDeRhamEquiv` says that, in every degree, each class
on a compact torus has a unique translation-invariant representative.
The theorem `torusDeRham_unique_translationInvariant` states this using
the actual manifold pullback by every quotient translation; those
translations have identity derivative in the covering atlas.
`mem_torusExactForms_succ_iff` identifies exactness with existence of
a smooth primitive. The complex-linear map sends the constant alternating covector to
the class of the corresponding descended form. The proof averages
along an integral period basis and explicitly constructs a smooth
primitive for the difference. No polarization is needed.

Reference: [Meinrenken, *Group Actions on Manifolds*, Proposition 4.8](https://www.math.utoronto.ca/mein/teaching/LectureNotes/action.pdf#page=41)
for the compact-group result. This formalization computes the smooth
complex-valued de Rham groups; it does not prove a graded-ring or
singular, algebraic, Dolbeault, or sheaf cohomology comparison.

## Hodge decomposition on the smooth de Rham quotient

`ComplexTori/HodgeDecomposition.lean` identifies the `(p,k-p)` summand
with the classes admitting actual closed smooth forms of that type.
`torusDeRham_type_iff_constant` shows that the unique invariant
representative detects this condition. `torusHodgeDecomposition` is the
canonical complex-linear map from the internal direct sum of these
subspaces to the same degree-`k` quotient. `torusConjCohom_pure_iff`
proves Hodge symmetry for the conjugation induced by actual smooth forms.

At a real tangent space, the weight operator inserts its complex structure
into each slot and sums. After complexification these insertions count
the (+i) and (-i) directions separately, so its (i(2p-k))-eigenspace
is the usual type ((p,k-p)). The proof splits the individual slots
and projects using polynomials in the total action, which preserve
alternation. Continuous linearity of period averaging proves that this
pointwise condition passes to the invariant representative, without
having to choose a metric or identify a different cohomology theory.

References: [Kaloghiros, *Hodge Theory Lecture Notes*, Theorem 0.1 and §4.2](https://people.brunel.ac.uk/~mastaak/Hodge_lectures.pdf)
and [Birkenhake–Lange, *Complex Abelian Varieties*, §1.4](https://doi.org/10.1007/978-3-662-06307-1_3).

## Smooth Dolbeault cohomology on compact tori

`ComplexTori/DolbeaultDifferential.lean` projects the actual exterior
derivative to its antiholomorphic component on the existing smooth pure
forms. It proves the bidegree split and the square-zero identity.
`ComplexTori/Dolbeault.lean` computes the genuine quotient of smooth
closed forms by smooth boundaries: `torusDolbeaultEquiv` maps a constant
pure alternating covector to its class, and every class has exactly
one representative of this form.

The proof uses Mathlib's Fourier system on a product of real circles.
`FourierAnalysis.lean` and `FourierSynthesis.lean` justify the Fourier
analysis, rapid coefficient decay, and smooth synthesis on the actual
quotient. `DolbeaultSymbols.lean` and `DolbeaultHomotopy.lean` assemble
the bounded contraction of the nonzero modes, including the bottom
antiholomorphic degree. The invariant representative is independent of
the auxiliary lattice basis. No polarization, singular cohomology,
or sheaf or algebraic comparison is assumed or proved.

Reference: Mumford, *Abelian Varieties*, Ch. I, §1(E), pp. 4–8 (the
Fourier proof credited there to C. P. Ramanujam); see also
[Schnell, *Lecture 3*, Lemma 3.2](https://www.math.stonybrook.edu/~cschnell/mat615/lectures/lecture3.pdf#page=2).

## Hard Lefschetz for flat Hermitian metrics

[ComplexTori/Lefschetz.lean](ComplexTori/Lefschetz.lean) proves Hard Lefschetz on the same smooth complex
de Rham cohomology for every compact complex torus with a flat Hermitian
metric, in all degrees. For k ≤ n, the (n-k)-fold exterior multiplication
by the Kähler form gives a complex-linear equivalence from degree k to
degree 2n-k. The form is the imaginary part of the Hermitian inner product,
written in any orthonormal frame, and the action does not depend on the
choice of that frame.

For different flat metrics on one fixed torus, choose a complex frame
for each metric and use the basis-parametrized theorem
TorusLefschetz.torusHardLefschetz. Each frame determines the metric for
which it is orthonormal; the ambient norm, lattice, and cohomology type
stay fixed. Orthonormal-frame independence compares frames for the
same metric, not arbitrary Kähler classes.

The proof descends smooth wedge multiplication to the closed-modulo-exact
quotient, then uses the unique translation-invariant representatives and
Mathlib's basis of exterior powers. The product on smooth forms is the
ordinary two-form shuffle product. No comparison to singular or algebraic
cohomology, polarization of the torus, or extension to non-flat metrics is
assumed or asserted. The [primitive decomposition](#primitive-lefschetz-decomposition)
is proved in the following module.

Reference: [Arapura, Algebraic Geometry over the Complex Numbers,
Theorem 13.1.1](https://www.math.purdue.edu/~arapura/preprints/partII.pdf#page=49),
its complementary-degree isomorphism for compact complex tori with flat metrics. Related formal
linear algebra appears in [the Markman/Weil-classes development](https://github.com/vltanh/lean4-markman25-hodge-abelian-fourfolds/blob/main/WeilClasses/AbelianVariety/Lemmas.lean);
that work treats wedge powers in an exterior algebra model rather than the
smooth de Rham quotient used here.

## Primitive Lefschetz decomposition

[ComplexTori/PrimitiveDecomposition.lean](ComplexTori/PrimitiveDecomposition.lean)
uses the actual Kähler action on the same smooth complex de Rham quotient.
The primitive subspace in degree i ≤ n is the kernel of the power n-i+1
of that action, and is zero above the middle degree. It does not depend
on the choice of orthonormal frame. For every degree k ≤ n, the direct-sum map from the
primitive spaces in degrees k-2j is the literal sum of their j-fold
Kähler powers, and is an equivalence. For n ≤ k ≤ 2n, transport the
degree-(2n-k) decomposition by the complementary-degree isomorphism;
the formal evaluation formula also specifies the resulting powers.
Cohomology above degree 2n vanishes.

This uses the primitive decomposition part of
[Arapura, Theorem 13.1.1](https://www.math.purdue.edu/~arapura/preprints/partII.pdf#page=49)
for flat compact complex tori. The principal step is splitting the
kernel of L^(n-k+1) along the image of L from degree k-2 using the
already verified Hard Lefschetz isomorphism. The
[abstract rational Hodge-package formalization](https://github.com/Masa202611/hodge_conjecture_lean/blob/main/HodgeConjectureLean/Frontier/LefschetzSl2AndMotivatedCycles.lean)
proves related existence and uniqueness from abstract Hard Lefschetz
and vanishing hypotheses below the middle dimension. Here both inputs
are proved for the genuine smooth de Rham quotient, and the morphisms
and the high-degree formulas refer to that same quotient. No
Hodge–Riemann positivity or cohomology comparison is claimed.

## Hodge–Riemann bilinear relations

[ComplexTori/TopIntegration.lean](ComplexTori/TopIntegration.lean) constructs
oriented top-form integration on the actual smooth quotient as a Haar
integral times the positive lattice-cell volume. The genuine exterior
derivative has zero Fourier coefficient at zero frequency, which proves
the torus Stokes identity. Integration of a top-degree class agrees with
integration of every closed representative and is independent of both
the integral lattice basis and the complex frame.

[ComplexTori/HodgeRiemann.lean](ComplexTori/HodgeRiemann.lean) proves
the Hodge–Riemann relations on the same smooth complex de Rham
cohomology for every flat Hermitian metric. In each degree k ≤ n,
the signed geometric bilinear pairing vanishes on noncomplementary
types. For a nonzero primitive class of type (p,k-p), multiplying
its conjugate square by the Weil phase i^(2p-k) gives a real, strictly
positive number. In an orthonormal frame the exact formula is the
positive lattice-cell volume times (n-k)! times the sum of squared
absolute values of its invariant real-frame coefficients.

Orthogonality follows from the full rotation characters and the zero
Hodge weight in top degree. For positivity,
[ComplexTori/PrimitivePairCoefficients.lean](ComplexTori/PrimitivePairCoefficients.lean)
computes the complementary Kähler coefficient by lowering and
inclusion–exclusion, and
[ComplexTori/ExteriorShuffle.lean](ComplexTori/ExteriorShuffle.lean)
computes the native wedge and tangent-rotation signs. The sign,
factorial, conjugation, and Haar normalization all refer to the
same geometric pairing.

Reference: [Arapura, Algebraic Geometry over the Complex Numbers,
Theorem 13.1.3, p. 128](https://www.math.purdue.edu/~arapura/preprints/partII.pdf#page=50),
specialized to flat compact complex tori. No projectivity or integral
polarization hypothesis, sheaf comparison, or extension to general
compact Kähler manifolds is claimed.

## Polynomial Hochschild–Kostant–Rosenberg

Import `TruthMines.Core.Geometry.Hodge.HKR.PolynomialComparison`.
For any commutative base ring `R` and finite variable count `m`, put
`A = MvPolynomial (Fin m) R` and equip `A` with its multiplication action
over `A ⊗[R] A`. In every degree `n`, `PolynomialHKR.polynomialHKR` computes
the standard relative `Tor_n^{A ⊗[R] A}(A,A)` model of Hochschild homology
as `⋀[A]^n (KaehlerDifferential R A)` with the same restricted action.
`PolynomialHKR.polynomialHKR_on_basis` sends the class of the ordered
wedge of diagonal difference generators to the matching wedge of the
universal differentials `dXᵢ`.

The underlying construction is the projective resolution
`PolynomialHKR.diagonalResolution`. The finite-coordinate contraction
in centered coordinates is linear over the coefficient algebra of the
chart, not over the enveloping algebra. Its function-level exactness
implies exactness of the genuine enveloping modules. Tensoring along
multiplication kills all diagonal differences. The construction never
inverts an integer and includes positive characteristic and the zero
ring. It uses the actual exterior power and the actual Kähler differential
module. The general smooth affine comparison is described below. No
comparison to the bar complex or Hochschild contraction on Hodge
cohomology is asserted by this polynomial calculation.

Reference: J.-L. Loday, [*Cyclic Homology*](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/loday-book.pdf),
2nd ed., §§3.2.2, 3.4.4–3.4.6. For the diagonal method in the regular affine
setting, see [Hochschild, Kostant and Rosenberg (1962)](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/HKR62.pdf), §3.

## Étale base change for affine Hochschild Tor

[`HKR/EtaleBaseChange.lean`](HKR/EtaleBaseChange.lean) constructs a
specific base-change morphism and proves its invertibility in
`Hochschild.etaleBaseChange`. For a tower of commutative algebras
`R → A → B` with `Algebra.Etale A B`, in every degree `n` it gives
the `B`-linear comparison
$$
  B \otimes_A HH_n(A/R) \cong HH_n(B/R).
$$
Here `Hochschild.relative R A n` is the left derived scalar extension
along multiplication on the diagonal module.
`Hochschild.relativeToTor` identifies its restriction with native
`Tor_n^{A ⊗[R] A}(A,A)`. The polynomial entry above now uses these
definitions, and `PolynomialHKR.algebraValuedPolynomialHKR` gives a
polynomial HKR isomorphism in the same algebra-valued model.

The comparison is induced by multiplication on
`B ⊗[A] B`, after identifying it with the extension of the old
diagonal to `B ⊗[R] B`. Its coefficient-level map on `z ⊗ a` has
value `multiplication R B z * algebraMap A B a`. Naturality of the
derived extension comparison shows that localizing at a lift of the
étale diagonal idempotent makes this very map an isomorphism. No
choice of a lift occurs in the definition of the map.

See [Weibel–Geller (1991), Theorem 0.1 and §2](https://www.e-periodica.ch/cntmng?pid=com-001%3A1991%3A66%3A%3A27#page=7).
When `A` is flat over `R`, the ordinary enveloping-algebra Tor model
used here is the classical relative Hochschild homology. This
formalization does not identify the nonflat model with the paper's
ground-split relative Tor, identify its map with a bar-chain map, or
assert derived-enveloping-algebra or sheaf descent results.

## Smooth affine Hochschild–Kostant–Rosenberg

Import [`HKR/SmoothAffineHKR.lean`](HKR/SmoothAffineHKR.lean).
For every smooth commutative algebra `A` over a commutative ground ring
`R`, and every degree `n`, `Hochschild.smoothAffineHKR` is an
`A`-linear isomorphism
$$
  HH_n(A/R) \cong \bigwedge_A^n \Omega_{A/R}.
$$
Here `HH_n(A/R)` is the native ordinary Tor model above. Smoothness
implies ground flatness, so the ordinary Tor model is classical
relative Hochschild homology in this range. There is no restriction on
characteristic, relative dimension, or the existence of a global
polynomial chart. `Hochschild.smoothAffineHKR_on_wedge` evaluates the
comparison on the actual classes of exterior products of lifted
degree-one generators in the reduced Koszul resolution.

The diagonal ideal has the genuine Kähler module as its conormal
module. Projectivity lifts that conormal module to the diagonal ideal;
the determinant trick chooses a single principal open containing the
entire diagonal on which these projective generators generate the
ideal. On each maximal localization at the diagonal, the standard
étale polynomial chart gives a positively exact Koszul complex, and
Nakayama's lemma compares the two systems of generators. Away from
the diagonal, the covector hits one and wedge with a preimage
contracts the complex. The resulting ordinary projective resolution
has zero differential after multiplication of the two envelope
factors, giving the displayed comparison in all degrees.

This is the affine homological theorem in
[Loday, *Cyclic Homology*, 2nd ed., §§3.4.4–3.4.9](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/loday-book.pdf#page=119).
It reuses the existing polynomial diagonal resolution and the affine
étale-diagonal localization. The computation first uses a choice of
projective lift and denominator; the intrinsic comparison below
characterizes the resulting map without them. No bar-chain
comparison, product comparison, scheme-level decomposition, or
Hochschild contraction on Hodge cohomology is asserted.

## Smooth affine cohomological Hochschild–Kostant–Rosenberg

Import [`HKR/SmoothAffineCohomology.lean`](HKR/SmoothAffineCohomology.lean).
For a smooth commutative `R`-algebra `A`, the coefficient `M` is an
arbitrary `A`-module restricted along multiplication
`A ⊗[R] A → A`. In every degree, `Hochschild.relativeCohomology` is
Mathlib's derived-category `Ext` from the actual diagonal to this
symmetric bimodule. The two comparison forms give
$$
  \operatorname{Ext}^n_{A\otimes_R A}(A,M)
    \cong \operatorname{Hom}_A\bigl(\wedge_A^n\Omega_{A/R},M\bigr)
    \cong \bigl(\wedge_A^n\Omega_{A/R}^{\vee}\bigr)\otimes_A M.
$$
`Hochschild.smoothCohomologicalHKRHomIso` is natural in the coefficient
module. The comparison on actual Ext classes is specified by
`Hochschild.smoothCohomologicalHKRHom_on_class`: the input represented
by `ProjectiveResolution.extMk` on the localized Koszul resolution,
then transported by the derived scalar adjunction, returns the given
form-coordinate map.
`Hochschild.smoothCohomologicalHKR` is the polyvector form, with
explicit naturality. The determinant evaluation
`smoothCohomologicalHKR_inverse_wedge` describes duality between the
native exterior coordinates, and no factorial is inverted.
With coefficient `A` itself, `Hochschild.smoothAffineHKRDerivations`
gives the exterior power of Mathlib's relative derivation module.
When restating the linear equivalences, enable the
`ModuleCat.Algebra` scope for the restricted scalar action.

The proof uses the same projective diagonal resolution as the homological
comparison. Derived scalar adjunction localizes the enveloping Ext at
the chosen open containing the entire diagonal. Ordinary scalar
adjunction then sends the differentials on the localized Hom complex
to the zero differentials of its reduction. Mathlib's native
projective-resolution Ext classes compute the cohomology, and the
determinant pairing on exterior powers is perfect by finite projectivity.
No ground-module projectivity or characteristic restriction is imposed.

For the field case with diagonal coefficients and its Koszul proof, see
[D. Kaledin, Theorem 1.2](https://www.ms.u-tokyo.ac.jp/publication/docs/lecturenotes02-kaledin.pdf#page=6)
and the Ext statement of [Hochschild–Kostant–Rosenberg (1962),
Theorem 5.2](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/HKR62.pdf#page=13).
For the general-base regularity of the smooth diagonal underlying the
argument, see [Stacks, Lemma 31.23.8](https://stacks.math.columbia.edu/tag/067R).
The comparison uses the chosen smooth diagonal data from the previous
section. The standard comparison with bar cochain cohomology under
ground-module projectivity is not asserted here for the general smooth
case. This additive comparison alone does not establish a statement
about the cap action; see the later cap comparison.

### Multiplicative smooth affine cohomological HKR

[HKR/SmoothAffineYoneda.lean](HKR/SmoothAffineYoneda.lean) takes diagonal
coefficients and removes the final tensor factor with the tensor unitor.
The inverse identification from polyvectors to actual diagonal Ext is
`Hochschild.smoothAffineHKRClass`. Its inverse sends the native derived
Yoneda product to exterior multiplication in all degrees
(`Hochschild.smoothAffineHKR_yoneda`), and sends the identity extension to
the exterior unit (`Hochschild.smoothAffineHKR_yoneda_unit`). The order is
Mathlib's `x.comp y`: first `x`, then the shift of `y`, corresponding to
the wedge of their images in that order. The normalization is the same
determinant pairing as above; no factorial or additional sign appears.

This is the derived Yoneda-composition version of multiplicative HKR.
The cited classical results use cup multiplication; a separate comparison
of cup multiplication with this native composition is not included.
The proof computes Yoneda action using genuine contraction on the localized
Koszul resolution and transports it through the exact scalar adjunction.
It uses the same chosen smooth diagonal data as the additive comparison.
The intrinsic normalization below identifies its generators without
any of that data.

### Cap product and smooth affine HKR

[HKR/RelativeDiagonalCap.lean](HKR/RelativeDiagonalCap.lean) defines
`Hochschild.relativeCap` directly over the original enveloping algebra
of any commutative algebra, using native diagonal Ext and genuine
left-derived diagonal Tor. The Tor model is classical relative Hochschild
homology under the ground-flatness condition described above. It applies scalar extension to the shifted
morphism on a projective resolution in the homotopy category. The
operation is independent of the resolution, and the exact
change-of-rings comparison intertwines it with the localized
calculation. The operation is additive, and the identity extension acts
as the identity. Its composition order is the order of `Ext.comp`.

[HKR/SmoothAffineCap.lean](HKR/SmoothAffineCap.lean) proves
`Hochschild.smoothAffineHKR_cap`: in every degree, HKR carries this
action to ordinary interior product on the exterior Kähler module.
The operation `Hochschild.exteriorContraction` is defined using only
exterior multiplication and the perfect determinant pairing. Its bilinear form
is `Hochschild.exteriorContractionLinear`; in degree one it is the existing Koszul contraction on `ExteriorAlgebra`.
`Hochschild.smoothAffineHKR_cap_pairing` states the exact normalization:
pairing the result of acting by `x` against `y` is evaluation of
`x ∧ y` on the original form, with no degree sign or factorial.
The calculation uses ordinary evaluation in degree zero on the reduced
Koszul resolution together with the native Yoneda right-composition law.

[Armenta, Theorem 4.2 and Example 5.2](https://arxiv.org/abs/1908.02255v2)
compares an unshifted projective-resolution lift with the ordinary bar
cap, with the factor `(-1)^(i*k)` for a class of degree `i` acting from
degree `i+k` to `k`, and computes ordinary contraction for polynomial
algebras. The comparison here is for actual shifted derived morphisms
and uses the determinant normalization above. It does not formalize
the signed bar-chain comparison or the global Todd-corrected precalculus of
[Calaque–Rossi–Van den Bergh](https://annals.math.princeton.edu/2012/176-2/p04).


### Intrinsic normalization and independence of smooth diagonal data

[HKR/CanonicalAffineHKR.lean](HKR/CanonicalAffineHKR.lean) characterizes the
existing all-degree smooth affine isomorphisms on actual diagonal Ext and Tor.
Start from the short exact sequence of the diagonal ideal of multiplication,
and factor its degree-one coefficient morphisms through the actual Mathlib
Kähler module (`Hochschild.conormalExtOne`). For the native Koszul
cocycle orientation, the normalized degree-one class is the negative
of this connecting class (`Hochschild.smoothAffineHKRClass_one_intrinsic`):
Mathlib uses the negative first projection in the mapping-cone triangle.
`Hochschild.intrinsicSmoothAffineHKRClass_on_wedge` computes every decomposable
polyvector by taking the ordered Yoneda product of these degree-one classes.
The resulting exterior map is an $A$-linear equivalence in all degrees.

The scalar map in homological degree zero is independently the native
left-derived degree-zero isomorphism followed by the scalar-extension
counit. Using this map, `Hochschild.intrinsicHKRForm_eval` identifies evaluation
against each polyvector with the native cap scalar.
`Hochschild.intrinsicSmoothAffineHKR_unique` states that these evaluations
determine the form uniquely. These formulas refer only to the original
multiplication map, actual Ext and Tor, Kähler differentials, Yoneda
composition, and cap. The comparison theorems identify both formulas
with the earlier ones constructed using projective lifts and a principal
neighbourhood of the diagonal.

This is the intrinsic duality in [Hochschild–Kostant–Rosenberg, Section 4 and
Theorem 5.2](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/HKR62.pdf)
and the canonicity assertion following
[Kaledin, Theorem 1.2](https://www.ms.u-tokyo.ac.jp/publication/docs/lecturenotes02-kaledin.pdf).
The theorem is in the ordinary diagonal Ext–Tor model for smooth algebras
over any commutative base. Comparison with signed bar cochains and a
global scheme-level version are not asserted here.

### Étale naturality of affine HKR

For a commutative ground ring $R$ and an étale $R$-algebra map $A \to B$,
[EtaleHKRCohomology.lean](HKR/EtaleHKRCohomology.lean) constructs pullback
on the actual diagonal self-Ext groups. It extends along the flat ground
envelope map and projects onto the étale diagonal. The projection
characterizes the pullback uniquely; it preserves the unit and the
Yoneda product. When $A$ is smooth over $R$, the scalar-extended map is an
isomorphism in all degrees and agrees with the usual exterior base
change on Kähler covectors under intrinsic HKR.

[EtaleHKRCap.lean](HKR/EtaleHKRCap.lean) shows that this pullback and the
existing native Tor base-change map commute with cap in all degrees,
without requiring smoothness. With smoothness, this square, the native
degree-zero counit, and the determinant pairing identify the Tor map
with exterior base change on Kähler forms. The proof uses exact
postcomposition of the native derived action
([ResolvedCapPostExact.lean](HKR/ResolvedCapPostExact.lean)).

The underlying homology comparison is the ordinary-envelope version of
[Weibel–Geller, Theorem 0.1 and Section 2](https://www.e-periodica.ch/cntmng?pid=com-001%3A1991%3A66%3A%3A27#page=7).
Compare [Calaque–Rossi–Van den Bergh, Proposition 5.5 and Theorem 7.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v176-n2-p04-p.pdf)
for cap compatibility and HKR functoriality in the characteristic-zero
Lie-algebroid precalculus. Here the ground ring is arbitrary and the
comparison uses ordinary affine Ext and Tor. It does not identify
Yoneda composition with signed bar cup, or address sheaf gluing,
the Gerstenhaber bracket, the Connes operator, or Todd corrections.

### The explicit affine signed-bar HKR map

[ExplicitAffineHKR.lean](HKR/ExplicitAffineHKR.lean) identifies the
classical word evaluation on the actual signed Hochschild complex with
the intrinsic smooth diagonal isomorphism. For a smooth commutative
algebra over any field, the induced unscaled map is the intrinsic
comparison times `(-1)^n n!` in degree `n`. The sign is forced by the
left-minus-right bar boundary and right-minus-left conormal convention.
Over a characteristic-zero field the normalized chain map sends
`a₀ ⊗ … ⊗ aₙ` to `a₀ da₁ ∧ … ∧ daₙ / n!` and is a
quasi-isomorphism. The entry points are
`SignedBar.rawFormsHom_to_native`,
`SignedBar.explicitHKRChainMap_on_native`, and
`SignedBar.explicitHKRChainMap_quasiIso`.

The proof compares a small free Koszul complex with the localized
two-sided bar and smooth diagonal resolutions. It does not assert that
the small complex is itself a resolution. The classical normalization
and smooth comparison are [Weibel, Corollary 9.4.4 and Theorem 9.4.7](https://doi.org/10.1017/CBO9781139644136.010).
`SignedBar.explicitHKRChainMap_natural` gives the chain square for
every map of algebras over the same characteristic-zero field,
using actual extension of coefficients and exterior pullback.
No mixed-complex or global-derived splitting is claimed.

### Smooth Zariski Hochschild homology sheaves

For a smooth morphism of schemes to an affine base,
[ZariskiHKRPresheaf.lean](HKR/ZariskiHKRPresheaf.lean) constructs the
ordinary diagonal Tor presheaf on Mathlib's actual small affine
Zariski site. The restriction maps are the native Tor base-change
maps, defined independently of HKR. The intrinsic affine comparison
is a presheaf isomorphism with exterior powers of the universal
relative Kähler differentials.

[ZariskiHKRSheaf.lean](HKR/ZariskiHKRSheaf.lean) proves the sheaf
condition for native homology in every degree (`siteNativeIsSheaf`).
On every basic-open arrow, the native map exhibits scalar extension.
The proof extends finite free splittings of the affine finite
projective modules, so the sheaf condition on a covering sieve reduces
to gluing sections of the actual structure sheaf. The comparison
`zariskiHKRSheafIso` is an isomorphism of module sheaves on the small
affine site. The dense-subsite equivalence gives the corresponding
isomorphism of additive sheaves on the ordinary Zariski opens. This
compares the extensions from the affine site, not an independently
constructed differential sheaf on arbitrary opens.

This establishes the smooth Zariski homology-sheaf comparison in
[Weibel–Geller, Corollary 0.4 and Section 4](https://www.e-periodica.ch/cntmng?pid=com-001%3A1991%3A66%3A%3A27#page=4)
in the ordinary envelope model. This homology comparison alone does
not address scheme hypercohomology, the étale cohomology comparison,
sheaf cap, or a Todd correction.

### Smooth Zariski self-Ext and the HKR pairing squares

[ZariskiHKRCohomology.lean](HKR/ZariskiHKRCohomology.lean) assembles
ordinary diagonal self-Ext in each degree on the same small affine
Zariski site. The restrictions are the native étale Ext maps, not maps
defined using the forms. Finite projective descent gives the module
sheaf; `ZariskiHKR.siteExtHKRSheafIso` identifies it with the duals of
the exterior Kähler modules. Each such dual is identified with the
exterior power of the relative tangent module on its chart.

[ZariskiHKRCalculus.lean](HKR/ZariskiHKRCalculus.lean) shows that the
chart tensors in both pairings are already sheaves, using the strong
monoidal scalar-extension comparison and finite projective descent.
Their affine-chart sections are therefore the ordinary tensor modules.
`ZariskiHKR.siteCapSheaf` and `ZariskiHKR.siteYonedaSheaf` use the
native cap and Yoneda maps. The exterior counterparts are constructed
from the chartwise exterior algebra operations. The commuting squares
`ZariskiHKR.siteCapHKRSquare` and `ZariskiHKR.siteYonedaHKRSquare`
identify these binary pairings under HKR in all degrees, with no
extra sign or factorial in the native formulas.

This is the graded chartwise Ext/Tor comparison, with its module-sheaf
descent and compatibility, over an arbitrary affine base. These modules
provide the additive comparison on ordinary opens; the structure-sheaf
comparison and the corresponding operations are below. The chart-built
sheaf is not compared with the intrinsic Ext sheaf on
the scheme fiber product. No full graded module laws, signed bar cup,
global derived or Dolbeault hypercohomology, or Todd correction are
asserted.

For the affine normalization see [Hochschild–Kostant–Rosenberg,
Theorem 5.2](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/HKR62.pdf).
In the passage after Corollary 4.6 on p. 1334 of
[Yekutieli](https://doi.org/10.4153/CJM-2002-051-8), the identification
induced from his different derived comparison is stated to differ
from HKR by a factor of `q!`. For related functoriality and contraction,
see [Calaque–Rossi–Van den Bergh, Proposition 5.5 and Theorem 7.3,
p. 912](https://annals.math.princeton.edu/wp-content/uploads/annals-v176-n2-p04-p.pdf#page=48).
Their characteristic-zero homotopy and Todd-corrected comparison is
not the assertion proved here.

### Ordinary Zariski module-sheaf HKR and the native tensor pairings

[OrdinaryZariskiHKR.lean](HKR/OrdinaryZariskiHKR.lean) lifts the
chartwise constructions to the actual category `X.Modules` for every
smooth `X ⟶ S` with affine `S`. Restriction of the module sheaves to
the genuine affine Zariski basis gives back the chart models by
module isomorphisms over each affine section ring. The ordinary
forms and duals here are extensions of the existing chartwise
Kähler modules, not separately constructed sheaves on arbitrary
opens. The vertical HKR isomorphisms are linear for the usual
structure sheaf, not merely additive.

The sources of the cap and Yoneda maps are the sheafifications of
the actual presheaf tensors. Their comparison with the already
sheafy basis tensors is induced by the sheafification unit and
commutes with isomorphisms of both tensor factors, as needed for HKR.
Thus `ZariskiHKR.ordinaryZariskiHKRCapSquare` and
`ZariskiHKR.ordinaryZariskiHKRYonedaSquare` identify native cap and
Yoneda with exterior contraction and wedge in the usual module
category in every degree. Under the chart section isomorphisms,
`ordinaryCap_on_affine` and `ordinaryYoneda_on_affine` compute
the value of each pairing on the image of a pure tensor under the
sheafification unit: it is the original diagonal cap value or
Yoneda composite, respectively. No pointwise tensor formula on
general open sets is assumed.

For the comparison lemma, see [Stacks, Lemma 7.29.1, Tag
03A0](https://stacks.math.columbia.edu/tag/03A0) and SGA 4, Exp. III,
4.1. The opening discussion of [Stacks, §36.41, Tag
0GZY](https://stacks.math.columbia.edu/tag/0GZY) identifies the
affine and ordinary ringed Zariski topoi; [Stacks, Tag
01CA](https://stacks.math.columbia.edu/tag/01CA) gives the
ordinary module tensor by sheafification. General formal
comparisons also exist in
[StacksFrontier's module descent](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteModules.lean)
and [tensor restriction](https://github.com/AxiomMath/Stacks/blob/d759079eeb1f37f8ae49e7c725b6b6838ac64a9e/StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DenseSubsiteSheafTensor.lean).
The auxiliary comparison here only uses the pinned Mathlib and is
included to connect the existing chartwise diagonal algebra to
these two ordinary Zariski squares. This supplies linear maps of
the sheaves used as coefficients for derived global sections. A
comparison with the induced operations on Dolbeault/Hodge
cohomology remains separate. The result does not identify the
chart-built objects with derived internal Ext on the fiber product
or assert a global derived splitting or Todd-corrected comparison.

### The ordinary sheafified signed Hochschild complex

[ZariskiSignedBar.lean](HKR/ZariskiSignedBar.lean) takes actual signed
Hochschild chains on each affine section algebra, with the restriction
applying the algebra map to every tensor slot.
[ZariskiSignedComparison.lean](HKR/ZariskiSignedComparison.lean) glues
the affine map taking a word to
`(a₀ / n!) • (da₁ ∧ … ∧ daₙ)` before sheafification.

For a smooth morphism to an affine base with global sections a
characteristic-zero field,
[OrdinarySignedBarHKR.lean](HKR/OrdinarySignedBarHKR.lean) proves that
this map, after termwise ordinary module sheafification, is a
quasi-isomorphism in every degree (`ordinarySignedBarHKR_quasiIso`).
The target has zero differential. Its degree terms identify with
the existing `ordinaryForms` by the sheafification counit. The
genuine affine bar-resolution isomorphisms give
`ordinaryNativeToSignedBar` from the existing `ordinaryTor`.
Under these identifications, `ordinarySignedBarHKR_on_native`
identifies the induced homology map with `(-1)^n` times
`ordinaryHKRIso` in degree `n`. The sign is the convention of the
affine bar-resolution comparison, not a change to the native HKR map.

The sheafified chain model is in [Weibel, *Cyclic homology for
schemes*, §1](https://sites.math.rutgers.edu/~weibel/archive/papers-dir/hc-schemes.pdf).
See also [Weibel–Geller, §4 and the proof of Theorem 4.2](https://doi.org/10.1007/BF02566656)
for the definition and the exact-sheafification identification of its
homology sheaves. The affine factorial formula uses [Weibel,
Corollary 9.4.4 and Theorem 9.4.7](https://doi.org/10.1017/CBO9781139644136.010).
The chain sheaves are not required to be quasi-coherent. This
comparison does not identify a derived diagonal pullback, compute
global hypercohomology, or make a Todd-corrected claim.
