# Physical-scale continuum limit of Wilson OS data

The entry point is `wilson_lattice_scaling_to_OS_and_same_physical_gap` in
[ContinuumSchwingerBridge.lean](ContinuumSchwingerBridge.lean). It checks a
conditional passage from actual even-periodic infinite-volume Wilson laws
to scalar Schwinger axioms and the physical Hilbert-space gap. It does not
prove that such a continuum limit exists or is nontrivial.

## Inputs that a scaling construction must verify

- A nontrivial filter of cutoffs, strictly positive mesh spacings tending to
  zero, and genuine pointwise convergence in the tempered dual of every
  labelled Schwartz space on `(ℝ⁴)ⁿ`. Weak convergence of a few projected
  correlations is insufficient.
- Degree-zero normalization, labelled permutation symmetry, the explicit
  asymptotic translation and **all proper continuum rotation** defects,
  and a joint linear-order/factorial-growth estimate in the weighted
  coordinate derivative norm of OS II, equations (2.1) and (4.1). Rotation
  by every proper orthogonal matrix is an input to be established, not a
  consequence of the hypercubic group. Use scalar gauge-invariant labels;
  tensor or spin labels with nontrivial rotation representations are not
  covered.
- For every pair of smeared blocks, a common vanishing envelope of the
  separated connected moments. This implies the stated cluster axiom,
  including its spatial specialization. An exponential envelope is not
  required for arbitrary Schwartz tails.
- Actual future Wilson observables approximating every reflected Schwartz
  product with a defect tending to zero. A Schwartz test need not have
  compact support; the defect allows genuine finite-window approximants.
- A limiting measured realization with its actual geometric reflection
  and measure-preserving time action on L², and convergence of those same
  reflected Wilson Gram entries to the limiting measured Gram entries.
  The measured reflection-positive data can itself be assembled by
  `PhysicalScaleLimit.measured_limit_OS` from convergence of the reflected
  measure forms. The positive-time test shifts agree with the action. Their polynomial
  realizations must be dense in the measured physical space.
- A physical OS-norm transport defect tending to zero when comparing
  `floor(t / a)` Wilson steps with the sample of the same Schwinger
  polynomial shifted by physical time `t`. Fixed-test distributional
  convergence does not by itself control moving tests or this norm
  defect. Each polynomial's connected lattice autocorrelation is bounded
  by `C_f exp(-m a n)`, with one positive rate `m` and `C_f`
  independent of the cutoff eventually.

## Output

The limit satisfies the all-order scalar Schwinger axioms, including actual
reflected Gram positivity. Its positive-time test form quantizes into the
same pre-existing OS construction: the canonical test completion is linearly
isometric **onto** the measured physical Hilbert space. The result includes
both mixed connected matrix-element convergence at every real nonnegative
physical time and centered physical norm convergence. The zero-degree
Schwinger test is the normalized invariant vacuum.

For every `t ≥ 0`, the vacuum-orthogonal transfer has real spectrum in
`[0, exp(-m t)]`. In physical units the corresponding lower bound is
`gap ≥ m`, with no assertion that `m` is the spectral edge.
`WilsonContinuumOSResult.energy_form_lower_bound` also verifies the lower
bound `m ‖x‖² ≤ Re ⟨x,Hx⟩` whenever the strong right-derivative
characterizing `Hx` exists. The
strongly continuous continuum transfer is injective; this removes the
zero eigenvalue (not necessarily zero from its spectrum), unlike a transfer
only specified on a fixed grid.

[OS I, §§3–4](https://doi.org/10.1007/BF01645738) gives the scalar
Schwinger axioms and the test-form Hilbert construction.
[OS II, §§II and IV.1](https://doi.org/10.1007/BF01608978) corrects the
original reconstruction theorem and gives the added growth condition.
The existing measured OS construction implements the Hilbert/time-flow
part of [Neeb–Ólafsson, §2](https://arxiv.org/abs/1312.6161).
The formalized theorem does not construct the analytic continuation to all
Wightman distributions. The fixed-grid Stieltjes/Hankel package in
[#504](https://github.com/tomato414941/truth-mines/pull/504) has a different
scope: it does not itself supply the true Schwartz/distribution-level limit
or the continuous time, full rotation, and time-transport hypotheses here.
