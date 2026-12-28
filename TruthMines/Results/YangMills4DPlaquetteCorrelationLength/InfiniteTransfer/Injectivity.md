# Strict positivity of the infinite-volume Wilson transfer

For every rank `N ≥ 1`, fixed coupling `β > 0`, and `IsEvenTimePeriodicLimit N β μ`, the one-step transfer T on the completed gauge-invariant OS Hilbert space satisfies

* `wilson_limit_transfer_injective` gives `ker T = {0}` in the form of injectivity.
* `wilson_limit_transfer_strict` gives Re ⟨v,Tv⟩ > 0 for every nonzero physical vector v.
* `wilson_full_log_hamiltonian` gives `T.kerᗮ = ⊤` together with the [self-adjoint logarithm and its domain](Hamiltonian.md). Its domain is dense and may be proper.

The probability measure is an actual limit of the finite Wilson laws. Such limits exist for every coupling by [periodic compactness](../PeriodicInfiniteVolumeLimit.lean). There is no hypothesis about uniqueness of the limit, an infinite-volume Markov property, or a representation of all physical vectors by time-zero functions. There is also no claim of a uniform positive spectral lower bound, a gap below the vacuum eigenvalue 1, or control of a continuum scaling limit.

**Informal check at β = 0.** The product Haar law shows the need for the coupling restriction. For N ≥ 2, the trace of a spatial plaquette has nonconstant real part on the support of Haar, so its centered real part has positive variance. Two distinct time slices are independent. Hence this state has zero one-step form and is killed by the positive transfer. This observation is outside the Lean statements.

## Classical result and scope

[Fredenhagen, *On the existence of the real time evolution in Euclidean lattice gauge theories*, §§2–3](https://bib-pubdb1.desy.de/record/484609/files/8506261.pdf#page=4) ([Commun. Math. Phys. 101 (1985), 579–587](https://doi.org/10.1007/BF01210746)) derives the absence of a transfer-zero eigenvalue using the local Gibbs equations and local transfer operators. In [§2, just after Eq. (2.5), p. 6 of the preprint](https://bib-pubdb1.desy.de/record/484609/files/8506261.pdf#page=4), the local transfer has no zero eigenvalue precisely when every irreducible character has positive coefficient in the expansion of the plaquette weight. Here we specialize to the Wilson action and use the existing product-Haar kernel theorem for that step. We prove the required one-link Gibbs identity directly from periodic approximations. Our proof works on gauge-invariant windows using a temporary temporal gauge on just one layer.

[Lüscher's finite-lattice construction, Prop. 1](https://doi.org/10.1007/BF01614090) and the [finite Wilson kernel](../../../Core/MeasureTheory/GaugeTheory/WilsonTransferKernel.lean) supply the local analytic ingredient. Injectivity by itself need not survive a weak limit. [Osterwalder and Seiler](https://doi.org/10.1016/0003-4916(78)90039-8) give the underlying reflection-positivity construction.

## Proof on the completed space

1. **One link.** Choose a spatial edge based at time zero. Write X for its value parallel transported to the upper endpoints using the two time links, and Y for the spatial successor at time one. The [incident weight](IncidentWeight.lean) factors as W = K(X,Y)D, where K(x,y) = exp(−β(1 − Re Tr(xy⁻¹)/N)) and D depends only on times 1 and 2. D includes the other five incident plaquettes.
2. **Passage to the limit.** Dividing the finite law by W exactly cancels the six factors on every [torus](IncidentTorus.lean) with periods at least two. Thus the remaining measure is invariant under left multiplication at Y. Any finite test support eventually has no periodic alias of Y since all four periods diverge. [LocalResampling](LocalResampling.lean) passes the identity to all continuous tests by weak convergence and uniform approximation.
3. **OS pairings.** Denote by A the linear map sending F to W⁻¹ ∫ W(Y←v) F(Y←v) dv for normalized Haar measure dv. Integrating against a reflected future observation leaves the pairing unchanged, since that observation is independent of Y. [Gauge averaging](../../../Core/MeasureTheory/GaugeTheory/LocalWilson/GaugeAverage.lean) commutes with A on the relevant windows.
4. **Annihilators.** Fix a vector perpendicular to the range of T. Its pairing with gauge-averaged insertions defines a continuous functional ℓ at each window width b ≥ 2. Insertions supported after time zero have ℓ = 0 by backward translation. Temporal gauge and [compactness](../../../Core/MeasureTheory/GaugeTheory/LocalWilson/Geometry.lean) let us consider continuous functions of a finite set of transported initial links and all later layers through b. Induct on the size of this set.
5. **Remove X.** For fixed other links put H(z) = ∫ K(z,v) D(Y←v) F(X←z,Y←v) dv. For every u the insertion H(u⁻¹Y)/D depends on one fewer initial link, so it and its A-average have pairing zero. Substituting v = u g⁻¹ X gives

   `∫ K(g,u) ℓ(W⁻¹ H(g⁻¹X)) dg = 0.`

   By [strict positivity on one compact link](../../../Core/MeasureTheory/GaugeTheory/LocalWilson/Separation.lean), the continuous response vanishes at every g. At the identity this says ℓ(AF) = ℓ(F) = 0. This [elimination](../../../Core/MeasureTheory/GaugeTheory/LocalWilson/Average.lean) never needs a bounded inverse of the kinetic operator.
6. **Completion.** [StrictTransfer](../../../Core/MeasureTheory/GaugeTheory/LocalWilson/StrictTransfer.lean) uses density of actual window vectors and self-adjointness. [Injectivity](Injectivity.lean) applies the result to the original transfer and identifies the support of its logarithm.
