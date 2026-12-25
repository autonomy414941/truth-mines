# Cuspidal spectrum, compact-test convolution and rapid decrease

**Classical reference.** D. Goldfeld and H. Jacquet,
[*Automorphic Representations and L-functions for GL(n)*](https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf#page=38),
§8, Theorem 8.3 and its proof (pp. 38–39): compact smooth convolution on
the norm-one cuspidal quotient has rapid decrease. The Siegel-set
estimate is obtained by removing the zero characters on a proper
standard parabolic radical, not by assuming tempered local parameters.

## Native spaces and conclusions

For every number field and all positive ranks the arguments are on
the actual adelic matrix group, the norm-one subgroup and its left
rational quotient equipped with the existing quotient Petersson measure.
`RestrictedGLTest` presents a pure tensor of the compact smooth
restricted-product test space: the archimedean factor is a smooth
Schwartz representative in all actual matrix coordinates, with compact
pullback to invertible matrices; each finite factor is genuinely
locally constant and compactly supported on the local GL group, and
the hyperspecial indicators occur at all but finitely many places.
The finite-linear-combination theorem directly treats the corresponding
ordinary restricted-product compact smooth functions. The actual archimedean
coordinate open embedding, compact pullback and identity-value-one witness are
proved in GLKernelBound.

* `RestrictedGLTest.corrected_unipotent_kernel_rapid`: the actual
  rationally periodized unipotent kernel after subtraction of the
  average on a proper maximal-parabolic radical has arbitrarily rapid
  uniform decay along the large simple-root gap on a Siegel chamber,
  for compact translation parameters. The proof uses the genuine
  full-coordinate Fourier transform and rational lattice,
  the product-formula scaling and uniform Schwartz seminorm estimates.
* `cuspConvolution_rapid_bound`: the full scalar convolution integral
  has weighted intrinsic quotient-matrix-height estimate by a constant
  times the Petersson L¹ norm. The nonunique Borel Iwasawa Haar law,
  standard unipotent block disintegration, and finite Siegel overlap
  estimates are imported from the existing Core; the parabolic
  subtraction is eliminated by the genuine cuspidal constant term.
* `quotientConvolution_rapid_higher` extends the estimate from the
  continuous cusp representatives to their entire closed L² span,
  with a constant times the original L² norm.
  `quotientConvolution_rapid_on_siegel` also gives the original chamber estimate
  uniformly on the whole closed L² space. The proof uses actual
  compact lift multiplicity and density, not a formal placeholder for
  an arbitrary cusp vector.
* `quotientConvolution_rapid` and
  `quotientConvolution_finiteSum_rapid`: all positive ranks (including
  rank one using compactness of the true norm-one idele class
  quotient), every compact smooth restricted tensor or finite sum,
  every vector of the closed Petersson cusp space, and every
  nonnegative integer power of the intrinsic quotient height, with one
  constant times the original L² norm uniformly over the cusp space.
* `closedCuspConvolution_cuspidal`: the continuous scalar representative's
  lift is the genuine cuspidal automorphic function.
  `GlobalRapidInput.ofClosedCuspConvolution` supplies all intrinsic
  quotient height moments to the existing global Rankin–Selberg
  integral, with no externally assumed moment bound.

* `integratedCuspTest_ae`: the genuine Hilbert-space Bochner integral of
  the strongly continuous unitary norm-one right regular action agrees
  almost everywhere, for every Petersson L² vector, with the scalar
  quotient convolution used above. `integratedCuspTest_mem_cuspHilbert`
  proves that the integrated operator preserves the actual closed
  cuspidal subspace, by its orthogonal projection and Bochner
  commutation. `integratedCuspTest_finiteSum_ae` treats finite sums.
  Thus the rapid continuous representative really is that
  action on the closed cusp space, not an unrelated pointwise model.

## Actual cuspidal discrete spectrum

Goldfeld–Jacquet, [§7 Lemma 7.2 (p. 31)](https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf#page=31)
and the spectral conclusion immediately after the proof of
[§8 Theorem 8.3 (p. 39)](https://www.math.columbia.edu/~goldfeld/LanglandsBookChapter.pdf#page=39).
The Hilbert–Schmidt lemma is also cited there from Lang, *SL2(R)*,
XII §3, Theorem 6.

* `exists_restrictedGLTest_nonneg_nhds` constructs an identity-value-one
  nonnegative restricted smooth test supported inside any prescribed
  actual adelic identity neighborhood. This chooses compact clopen
  local neighborhoods and a smooth bump in the invertible archimedean
  coordinates; there is no abstract test-density hypothesis.
* `cuspConvolutionBCF` is the bounded operator into genuine bounded
  continuous quotient functions. The finite-measure
  `boundedContinuous_toL2_summable_sq`,
  `boundedContinuous_toL2_tsum_sq_le` (explicit Hilbert–Schmidt bound), and
  `boundedContinuous_toL2_compact` prove the cited Hilbert–Schmidt
  implication by Hilbert-basis truncation. Thus
  `isCompactOperator_compactCuspTest` and `compactCuspTest_apply`
  give the actual compact integrated norm-one right regular action.
  `compactCuspTest_val` and `compactCuspTest_ae` expose the exact Petersson
  class and continuous representative.
* `exists_restrictedTest_approx_action` and
  `exists_compactCuspTest_approx` prove the actual approximate identity
  estimate using explicitly nonnegative tests with positive integral
  normalization (the exact integral identity is part of the conclusion),
  in arbitrary strongly continuous complex Banach representations for the
  first theorem, including separation
  on every nonzero invariant subspace.
* `mem_cuspidalHilbert_iff_test_cuspidal` proves both directions of the
  norm-one test-convolution characterization of the existing closed
  Petersson cusp space: a genuinely cuspidal continuous scalar
  convolution gives a class in the actual square-integrable cusp
  function range, and normalized convolutions approximate every
  original L² vector. No unproved equivalence of cusp conditions is
  used in the spectral theorem.
* `discreteCuspidalSpectrum` gives the actual full adelic representation
  with prescribed continuous split-center character as a countable Hilbert sum of genuine
  nonzero minimal invariant closed subspaces, with finite multiplicity
  of each unitary equivalence class. The general
  `discreteHilbertSum_of_compact_bicommutant` argument uses finite
  eigenspaces of a positive compact operator, the descending-chain
  intersection argument, and a maximal orthogonal family. The
  finite-multiplicity proof transports a nonzero eigenvector through
  actual unitary intertwiners to one finite-dimensional eigenspace. The
  unitary equivalence predicate requires invariance of both subspaces and agrees with actual restricted-action
  unitary intertwiners.
  Every full-action intertwiner commutes with the norm-one action by
  `cuspHilbertAction_normOne`, so the restricted integrated tests suffice
  for the full fixed-character spectral theorem. Countability comes from
  the separability of genuine quotient L².
* `cuspConstituent_cyclic` and
  `cuspConstituent_cofiniteReciprocalParameter` connect the actual irreducible
  constituents to the canonical unramified Satake theorem and its
  reciprocal on the genuine Hilbert contragredient at almost all finite places.
* `cuspConstituent_exists_rapidVector` supplies a nonzero integrated
  test vector in every nonzero invariant closed summand, with a
  genuine square-integrable cusp representative transforming by the
  prescribed continuous split-central character, equality to its actual
  Petersson vector, its exact pointwise norm-one representative, and all
  quotient height moments. This is an actual
  input to the global Rankin–Selberg pairing, not a separately stipulated moment bound.

The convolution characterization above uses smooth restricted norm-one
tests and the norm-one realization of the original closed cusp space.
A full adelic compact test involves positive split-center averaging,
not mere restriction. We have not yet identified arbitrary such full
test averages with this restricted-test interface, nor claimed the
full-group version of the test characterization or compactness for
every arbitrary full adelic compact test, nor an unsmoothed a.e.
constant-term characterization. The countable irreducible
decomposition and finite multiplicity are proved for the genuine
fixed split-center-character representation itself.

No all-rank global Whittaker unfolding, completed global
Rankin–Selberg pole/nonvanishing, Strong Multiplicity One, or
Arthur–Clozel base-change existence is asserted here.

## Global genericity and the Whittaker model

The global genericity/determination theorem of Piatetski-Shapiro and
Shalika, as described in
[Cogdell, *L-functions for GL(n)*, Lecture 1, §1.2, p.8](https://people.math.osu.edu/cogdell.1/ictp-www.pdf#page=11),
is proved for the genuine continuous cusp space over every number field
and in every positive rank.

* [`../Whittaker/CuspidalModel.lean`](../Whittaker/CuspidalModel.lean)
  defines the complex-linear, right-equivariant Whittaker transform using
  the existing normalized maximal-unipotent period. The target consists
  of actual continuous functions with the native generic-character
  covariance. `cuspidalWhittakerTransform_injective` proves determination
  by the periods, and `cuspidalWhittakerModel` is the actual image model.
* [`WhittakerGenericity.lean`](WhittakerGenericity.lean) connects this to
  the genuine discrete Hilbert spectrum: each nonzero invariant cusp
  summand contains a nonzero actual square-integrable cusp representative with
  every quotient height moment (weighted square integrability), detected
  by the global Whittaker coefficient. Right translation gives a
  representative in that same summand with nonzero period at identity;
  the translated conclusion does not additionally claim height moments.
  Neither conclusion asserts existence of a nonzero higher-rank cusp
  summand, pointwise rapid decay or smoothness.
* [`../Whittaker/ColumnParseval.lean`](../Whittaker/ColumnParseval.lean)
  proves the exact mixed compact-column Parseval stage in every rank,
  with absolute summability and common rational mirabolic-coset
  representatives, with actual representative-independent values and
  the corresponding Haar integral on the single-column unipotent group.
  The vector Fourier coefficients reuse the existing normalized domain,
  principal lattice, product measure and dot-product character. The
  mixed identity combines the exact rational orbit calculation of
  [Cogdell, Lecture 1, §1.1, Theorem 1.1](https://people.math.osu.edu/cogdell.1/ictp-www.pdf#page=8)
  with the normalized compact-group case of
  [Ramakrishnan--Valenza, *Fourier Analysis on Number Fields*, Theorem 3-26 (Plancherel)](https://webusers.imj-prg.fr/~julien.marche/Ref_GL_GT/Fourier_Analysis_on_Number_Fields.pdf#page=142).
  The actual character Hilbert basis and its mixed pairing are
  `Thesis.quotient_characterHilbertBasis` and
  `Thesis.quotient_characterParseval`. The all-rank identity is a
  representative-independent exact pairing for arbitrary continuous
  rational-periodic slices, with the constant mode removed by cuspidality
  of the first function. This supplies independently the integrated
  column identity, not an assumed pointwise Fourier series. The legacy
  rank-two mixed identity calls the same compact Plancherel theorem.

These are global genericity and the faithful Whittaker model; they do
not assume or assert the absolute locally uniform pointwise full
Fourier expansion, the restricted tensor-product factorization, local
or global uniqueness of Whittaker models, the full all-rank Whittaker
Rankin--Selberg unfolding, or strong multiplicity one.
