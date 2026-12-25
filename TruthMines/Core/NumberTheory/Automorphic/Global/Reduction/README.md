# Finite adelic covolume

The determinant-module-one quotient of the actual adelic general linear
group by the rational points has positive finite Haar measure, over every
number field and in every rank (rank zero is trivial). This is the finite-covolume
conclusion of Goldfeld–Jacquet, [*Automorphic Representations and
L-functions for GL(n)*](https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf#page=23),
§5, p. 23, immediately following Theorem 5.1 and in the context of
Theorem 5.2. This finite-volume argument is independent of the subsequent complete Siegel reduction theorem below.

The headline declarations in `TruthMines.Core.NumberTheory.Automorphic.Global.Reduction`
are:

* `exists_finite_normOneDomain`: a measurable finite-Haar domain with
  exactly one representative of each actual rational left orbit;
* `normOneAutomorphicMeasure_finite`: finiteness for the existing
  counting-fiber quotient measure for every ambient Haar normalization;
* `normOneAutomorphicMeasure_isFinite`: the ordinary finite-measure instance.

Positivity is supplied by the existing `Global.normOneAutomorphicMeasure_openPos` instance.

The proof uses induction in the rank. After the trivial rank-zero case, the rank-one case is the existing
compact idele class result. A uniformly bounded nonzero rational row
(Blichfeldt), followed by line-parabolic reduction at all places, gives a
closed reduction cut with bounded bottom-right idele module. The true
parabolic coordinates consist of a lower-rank norm-one matrix, an idele
and an additive column. The exact left Haar density is
`|a|^(n+1) dμ(h) d×a du` for a parabolic of rank `n+1`; the determinant
Jacobian of the unipotent column accounts for this exponent. Compact
norm-one idele representatives and a geometric series in the logarithmic
module direction yield a finite weighted idele cover. The inductive
lower-rank domain and compact additive quotient representatives give a
finite weighted parabolic cover. Applying compact-factorization integration
to the cut's exact rational fundamental domain, and using its countable
left translates at each compact factor, bounds its volume without assuming
a finite-volume Siegel set or an injective parabolic/compact product map.

Modules:

* `ParabolicCoordinates`, `AdelicCompact`, `LocalFactorization`:
  actual trailing line subgroup and compact factors, including the real
  and complex Iwasawa factorization.
* `NormOneParabolic`, `BoundedCut`: true module-one subgroup
  coordinates, compact intersection and bounded-row reduction.
* `ParabolicHaar`, `ParabolicMeasure`: determinant Jacobian,
  weighted product Haar and its integration law.
* `IdelicCover`, `ParabolicCover`, `Covolume`: finite weighted
  coverage, countable orbit integration and rank induction.

The general trailing matrix unit is in `GodementJacquet/TrailingBlock`. The real and complex upper-triangular/compact decomposition (`Iwasawa/Unitary`) uses a shared
Gram–Schmidt proof with the existing real Whittaker Iwasawa module.


## Full Siegel reduction and finite intersections

`SiegelIntersection` proves both conclusions of [Goldfeld–Jacquet,
*Automorphic Representations and L-functions for GL(n)*, §5, Theorem 5.1,
p. 23](https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf#page=23).
The declarations `adelic_siegel_reduction`, `exists_siegelSet_cover`,
and `finite_siegelSet_intersections` use the existing adelic GL and
actual determinant-module-one group in every positive rank over every
number field. Finiteness applies to arbitrary compact unipotent and
diagonal-coordinate families and arbitrary real logarithmic chamber
threshold. The latter is equivalent to an arbitrary positive simple
root module threshold. The diagonal coordinates use the actual
norm-one ideles; their order relative to the positive split diagonal
is immaterial because the torus is abelian.

For covering, the homogeneous module of a rational row multiplied by
an adelic matrix is the product of local maximum coordinate modules.
An idele realizing the local maxima exists by primitive local
integrality away from finitely many places. Compact distortion and
the product formula give an approximately shortest rational row.
Additive quotient recurrence uniformly shortens lifts of small
projected rows, so the last-row section and actual line-parabolic
factorization give adjacent module lower bounds by induction. Compact
idele-class normalization and the exact upper-unitriangular rational
domain give the genuine Siegel covering.

For intersections, a nonzero rational entry satisfies an archimedean
upper exponential estimate and a uniform finite-place height bound.
The product formula gives a lower bound on the cross-chamber exponent
difference. A nonzero determinant permutation compares the ordered
exponents, and their zero sums bound the reverse differences. Large
adjacent gaps then force the translating matrix to preserve a
coordinate flag. The intervening local unitary factor preserves both
the flag and its orthogonal complement, so all its nonzero entries
have uniformly bounded exponent differences. This gives uniform
full adelic height bounds for every translating matrix entry. Compact
height sublevels and the discrete principal-adele subgroup imply
finiteness of the actual rational translating matrices.

The supporting modules are `RowModule`, `AdditivePigeonhole`,
`ProjectionNormalization`, `SmallProjectedRow`, `LineSeparation`,
`TriangularReduction`, `SiegelCover`, `ChamberComparison`,
`ArchimedeanIntersection`, and `SiegelCoordinates`. The general
finite/infinite height comparison and rational-entry finiteness live
in `Arith/Thesis/HeightComparison`. The exact rational unipotent domain
is reused from `Global/ConstantTerm`, and the split-center evaluation
is in its existing `Global/NormOne` home. No assertion of global
cuspidal rapid decay, the trace formula, or automorphic induction is
included.

## Full adelic Iwasawa Haar integration and standard unipotent disintegration

Goldfeld–Jacquet, [*Automorphic Representations and L-functions for GL(n)*](https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf#page=32),
§5 (p. 22) and §8 (pp. 32–34), use the actual norm-one Iwasawa measure
$du\,\delta(b)^{-1}db\,dk$ and the standard decomposition
$N=N_\theta V_\theta$ into the Levi upper unipotent group and the unipotent radical. The equivalent radical-first chart $V_\theta N_\theta$ is used here.
Both integration structures now use the existing adelic group and
its actual Haar measures over every number field and positive rank.

* [BorelCoordinates](BorelCoordinates.lean) and [BorelHaar](BorelHaar.lean):
  `normOne_borel_factorization`, `normOneBorelHomeomorph`,
  `map_torusConjugation`, and `normOneBorelHaar_isHaar` give the actual
  Borel coordinates and the modular inverse density. The ordinary
  Borel and diagonal projection have been generalized to arbitrary
  commutative rings, without redefining the existing local groups.
* [IwasawaHaar](IwasawaHaar.lean): `normOne_iwasawa_measure` is the
  positive finite scalar equality of measures, for arbitrary genuine
  Haar choices on the norm-one group, diagonal group and compact group.
  It handles the real compact intersection, rather than claiming a
  unique Iwasawa product. Its integral forms are `iwasawa_integral`,
  `iwasawa_integrable`, and `iwasawa_lintegral`.
* [BlockHaar](../ConstantTerm/BlockHaar.lean) and [BlockQuotient](../ConstantTerm/BlockQuotient.lean):
  `blockRadicalHomeomorph_preserving`,
  `blockRationalDomain_fundamental`, `blockRationalDomain_preserving`,
  `blockRationalDomain_integral` and `blockRationalDomain_lintegral`
  express the actual full unitriangular Haar measure and its exact
  rational domain in the radical–Levi coordinates of every monotone
  standard block map. These formulas use normalized additive Haar;
  the triangular shear in the root-entry coordinates has Jacobian one.
  The genuine rational domain has exactly one representative for each
  left orbit, and Tonelli and Fubini hold with the actual restricted
  Haar measures, including the actual full normalized `constantTerm_full_eq_iterated` in the existing constant-term API. The algebraic decomposition is in
  [ParabolicBlocks](../../ParabolicBlocks.lean).
* The common coordinate-dilation Jacobian is in
  [CyclicBaseChange/CoordinateScale](../CyclicBaseChange/CoordinateScale.lean).
  It uses the established additive vector Haar measure, rather than a
  new normalization.

These are unconditional measure and quotient integration statements.
They do not assert cuspidal rapid decay or the global discrete spectral
decomposition.
