# Uniqueness and the mass gap at strong coupling

Fix a rank `N` and the Wilson weight `exp (β ∑ Re tr U_p / N)` on `ℤ⁴`. If `0 ≤ β` and
`18 tanh β < 1`, then [StrongCoupling.lean](StrongCoupling.lean) proves:

* `existsUnique_evenTimePeriodicLimit`: the periodic Wilson laws have exactly one
  infinite-volume limit. By `tendsto_wilsonPeriodicProbMeasure` they converge to it along
  every sequence of tori growing in all four directions, of any parity.
* `wilson_strong_coupling_vacuum_spectrum`: on the orthogonal complement of the vacuum, the
  spectrum of the actual one-step transfer operator lies in `[0, 18 tanh β]`. For `0 < β` the
  lattice mass is therefore at least `-log (18 tanh β) > 0`. For `β = 0` that spectrum is contained
  in `{0}`.
* `wilson_strong_coupling_connected_decay`: for `0 < β`, the connected correlation of any two
  continuous gauge-invariant observables `F`, `G` of bounded time windows is at most
  `C (18 tanh β) ^ n`, with `C` depending on `F` and `G`. They may depend on infinitely many spatial
  links. This is the [mixed form](SpectralGap.lean) of the spectral criterion.

The statements have no further hypothesis. In particular the decay, the uniqueness and the
single-link equations are proved for the limits, not assumed.

## Proof

1. **Single-link equations** ([SingleLinkGibbs.lean](SingleLinkGibbs.lean)). Divide a weak limit of
   periodic Wilson laws by the weight of the six plaquettes at a link. The result is invariant under
   left multiplication at that link. This is the [rotation identity](LocalResampling.lean) behind
   [strict positivity](Injectivity.md), stated for an arbitrary link and for tori of any parity.
   Averaging it over Haar measure gives the single-link Dobrushin–Lanford–Ruelle equation.
2. **Comparison** ([DobrushinComparison.lean](../../../Core/MeasureTheory/GaugeTheory/DobrushinComparison.lean)).
   A change of one neighbouring link changes the log-density by at most `2 β` for each shared
   plaquette. The total-variation distance of two densities whose logarithms differ by at most
   `2 b` is at most `tanh b`. A link has eighteen neighbours, counted with multiplicity. Hence one
   conditional average removes the oscillation of an observable at that link and passes on at
   most the fraction `18 tanh β`. Induction over finite sets of links gives uniqueness and the
   decay of covariances in any integer gauge that is 1-Lipschitz along neighbours.
3. **Decay in time.** The gauge is the positive part of the base time. The time coordinates of
   two links of a plaquette differ by at most one, a reflected observable lives at times at most
   zero, and a translated one at times at least `n`.
4. **Density** ([LocalObservables.lean](../../../Core/MeasureTheory/GaugeTheory/LocalObservables.lean)).
   Integrating the links outside a finite set against Haar measure preserves gauge invariance
   and converges uniformly. Finite-range observables are therefore dense in the physical space, and
   `wilson_spectral_gap_iff_connected_decay_of_denseRange` turns their decay into the spectral bound.

## Scope

This is the classical strong-coupling regime of [Osterwalder and Seiler, *Gauge field theories on
a lattice*, Ann. Phys. 110 (1978), 440–471](https://doi.org/10.1016/0003-4916(78)90039-8), reached by
the uniqueness criterion of [Dobrushin, *Prescribing a system of random variables by conditional
distributions*, Theory Probab. Appl. 15 (1970), 458–486](https://doi.org/10.1137/1115049) instead of
a cluster expansion. The condition means `β < 0.0556…`. It is not optimal: preprints reach larger
couplings with Wasserstein distances, gauge fixing, or blocks. Nothing is claimed for intermediate
or weak coupling, for uniformity as `β` grows, or for a continuum limit.

An independent Lean development, [LGT](https://github.com/mrdouglasny/LGT), also uses Dobrushin's
method: it proves exponential decay of plaquette correlations for `U(n)` on finite periodic tori of
dimension `d ≥ 2` if `β < 1 / (32 n (d - 1))`. No code is shared. The statements here concern the
infinite-volume limit and the spectrum of its transfer operator.

## Complex analyticity of local Wilson expectations

[StrongCouplingAnalyticity.lean](StrongCouplingAnalyticity.lean)
uses the preceding verified real weak-convergence theorem without
reproving it. The genuine finite-volume Wilson expectation of any
continuous finite-link observable possesses a holomorphic thermodynamic
limit on one common nonzero complex disk, independently of the rank
and finite link support, with locally uniform convergence along the
full four-parameter net of positive periods. On the nonnegative real
segment the limit is exactly the expectation in the unique physical
real strong-coupling law. The proof uses the marked source expansion in
[Core/WilsonPolymer](../../../Core/MeasureTheory/GaugeTheory/WilsonPolymer/README.md)
and the classical Vitali–Porter mechanism. This is the local
analyticity portion of the classical Osterwalder–Seiler strong-coupling
theory, not a continuum limit or a physical mass gap.
