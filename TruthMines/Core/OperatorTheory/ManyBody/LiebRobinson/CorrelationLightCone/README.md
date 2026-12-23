# Finite-volume generation of connected correlations

**Foundation track:** quantum-many-body-info, k-local Hamiltonian spectral
and locality theorems.

[CorrelationLightCone.lean](../CorrelationLightCone.lean) proves the
finite-volume correlation bound of
[Bravyi, Hastings and Verstraete](https://arxiv.org/pdf/quant-ph/0603121#page=3),
including the localization estimate (2), separately available as
`exists_propagator_localization`, and the
optimization of the localization radius. These are classical results;
no infinite-volume or optimal-velocity claim is made.

Given an initial density matrix whose connected correlations decay as
\(q_0\exp(-R/\chi)\) for normalized observables, the connected correlation
after evolution from \(s\) to \(t\) is bounded by a support-size prefactor
times the two operator norms and
\[
 \exp\!\left(-\frac{R-2q}{\chi+2/\eta}\right),
 \qquad
 q=\frac{2C}{\eta}\int_{\min(s,t)}^{\max(s,t)}\!\Phi.\mathrm{finiteRate}(K,r)\,dr.
\]
Here \(K(x,y)=e^{-\eta\,d(x,y)}K_0(x,y)\), \(C\) bounds its convolution,
and \(K_0\) has a uniform row-sum bound. The evolution is the actual
two-time unitary Schrödinger propagator of the continuous spin
interaction, constructed in the conclusion.

The nearest-neighbor theorem supplies the kernel and uses
\(q\le 24eJ_0D|t-s|\) with \(\eta=1\). The velocity depends only on the
degree bound \(D\) and the per-site interaction budget \(J_0\), not the
number of sites, the local Hilbert-space dimensions, or graph volume
growth. To obtain a uniform correlation bound for a family of volumes,
the initial clustering parameters must themselves be uniform. The metric can be a finite graph shortest-path metric or any
metric giving edges length at most one.

## Proof route

1. Use the physical [finite-volume Lieb–Robinson theorem](../FiniteRate.lean).
   [Kernel.lean](Kernel.lean) constructs a positive symmetric kernel
   with a volume-independent convolution bound and estimates the actual
   finite interaction rate from nearest-neighbor locality and the budget.
2. Localize each evolved operator by the actual normalized partial trace
   over its neighborhood's complement. [ComplementTwirl.lean](../../../../InformationTheory/Quantum/ComplementTwirl.lean) proves
   that this is the uniform average of conjugations by the entire
   complementary signed-permutation family. Sign invariance kills
   off-diagonal complementary entries, permutation invariance equalizes
   the diagonal entries, and preservation of the partial trace fixes the
   normalization. [Localization.lean](Localization.lean) uses the existing
   spin splitting and partial trace to turn this identity into norm
   contraction and a bound by commutators with complementary unitaries.
3. Outside the effective cone, the two neighborhoods have separation
   at least \(R-2r\). Use the initial clustering estimate on the localized
   operators and the covariance perturbation estimate to handle the two
   approximation errors. [Balance.lean](Balance.lean) equalizes the two
   exponential factors, using the elementary covariance bound inside the
   cone.

## Related implementations

[QICLean GraphPropagation.lean](https://github.com/LionSR/QICLean/blob/9589affe9143f826d118469c772c744adbbfd29e/QICLean/ManyBody/Dynamics/GraphPropagation.lean)
proves time-independent finite-graph propagation.
[QICLean Twirl.lean](https://github.com/LionSR/QICLean/blob/9589affe9143f826d118469c772c744adbbfd29e/QICLean/ManyBody/Sites/Twirl.lean)
bounds localized expectations from on-site commutators. Neither result is
the connected-correlation bound proved here for a physical density
operator and a nonautonomous interaction. The existing spin and
partial-trace interfaces are used directly.
