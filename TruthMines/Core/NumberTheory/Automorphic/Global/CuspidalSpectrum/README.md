# Cuspidal compact-test convolution and rapid decrease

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

This is the norm-one form, with the trivial split-central lift. Full adelic
tests require positive split-center averaging, not mere restriction; the
full-group comparison and converse cusp-space identification are not asserted.

In particular, the result is about the actual convolution on the
whole closed Petersson cusp space, with the original normalized
Petersson measure. It does not assert the complete discrete
decomposition or finite spectral multiplicity; those require the
compact regularizing-operator argument of §7 and §8.
It also does not assert the all-rank global Whittaker unfolding,
Euler factorization, Strong Multiplicity One, or the Arthur–Clozel
base-change existence theorem.
