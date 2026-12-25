# Finite adelic covolume

The determinant-module-one quotient of the actual adelic general linear
group by the rational points has positive finite Haar measure, over every
number field and in every rank (rank zero is trivial). This is the finite-covolume
conclusion of Goldfeld–Jacquet, [*Automorphic Representations and
L-functions for GL(n)*](https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf#page=23),
§5, p. 23, immediately following Theorem 5.1 and in the context of
Theorem 5.2. No finite-intersection theorem for Siegel sets is claimed.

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
