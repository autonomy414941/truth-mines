# Time-dependent finite-volume Lieb–Robinson bound

**Foundation track:** quantum-many-body-info, k-local Hamiltonian spectral and
locality theorems.

[FiniteRate.lean](FiniteRate.lean) proves the finite-dimensional finite-volume
form of [Nachtergaele, Sims, and Young, Theorem 3.1](https://arxiv.org/abs/1810.02428)
for a finite ambient spin system (the volume is the ambient system).
The Hilbert space at each site has arbitrary positive finite dimension.
Each norm-continuous Hermitian term is supported on its actual tensor factors:
it acts as the identity on all spectators. No commutativity in time is assumed.

For a positive symmetric spatial kernel \(K\), let \(C>0\) be a convolution
bound \(\sum_z K(x,z)K(z,y)\le C K(x,y)\). The formal interaction rate is
\[
p(r)=\max_{x,y}\frac{1}{K(x,y)}\sum_{Z\ni x,y}\|\Phi(Z,r)\|.
\]
The maximum is zero for an empty site set. With \(K(x,y)=F(d(x,y))\) and
\(C=C_F\), this is (3.18) on the finite system. For disjoint supports
\(X,Y\), the true Heisenberg evolution satisfies
\[
\|[\tau_{t,s}(A),B]\|
\le \frac{2\|A\|\|B\|}{C}
     \left(\exp\left(2C\int_{\min(s,t)}^{\max(s,t)}p(r)\,dr\right)-1\right)
     \min\{W(\partial_\Phi X,Y), W(X,\partial_\Phi Y)\},
\]
where \(W(S,T)=\sum_{x\in S,y\in T}K(x,y)\).
The boundary detects precisely the sites that meet a crossing term nonzero
at some time in the interval, as in (3.20). This gives the constants and both
boundary weights in (3.21), (3.23), and (3.24). The interval can be any compact
real interval; the result does not construct infinite-volume dynamics or
cover infinite-dimensional site spaces.

## Importable results

- `Interaction.finite_volume_lieb_robinson` in [FiniteRate.lean](FiniteRate.lean)
  constructs the unitary propagator and proves the bound with the finite
  interaction norm above. The rate's continuity is proved, not assumed.
- `timeDependent_commutator_bound` in [TimeDependent.lean](TimeDependent.lean)
  is the underlying version for a nonnegative symmetric kernel and any
  continuous dominating rate.
- `Interaction.exists_propagator` in
  [ContinuousPropagator.lean](ContinuousPropagator.lean) constructs the
  two-time unitary cocycle satisfying the actual Schrödinger ODE. The tensor
  embeddings in [SpinSupport.lean](SpinSupport.lean) use the existing physical
  Kitaev tensor lift, agreeing definitionally in the qubit case. Matrix norms,
  Hermiticity, and unitary groups are from Mathlib.
- [ImaginaryTime.lean](ImaginaryTime.lean) specializes this physical bound to
  prove [finite-volume exponential clustering](ImaginaryTime/README.md) over
  the full nonnegative imaginary-time window for a gapped Hamiltonian.
- [CorrelationLightCone.lean](CorrelationLightCone.lean) proves the
  [generation bound for connected correlations](CorrelationLightCone/README.md),
  with a volume-uniform nearest-neighbor specialization.
- [OverlapDecomposition.lean](OverlapDecomposition.lean) proves the
  [overlap decomposition of local evolution](OverlapDecomposition/README.md)
  with an explicit boundary-only error for time-dependent interactions.

The [CslibFrontier bound](https://www.cslib.io/cslib-frontier/CslibFrontier/Foundations/Quantum/LiebRobinson.html)
and [QICLean graph bound](https://github.com/LionSR/QICLean/blob/9589affe9143f826d118469c772c744adbbfd29e/QICLean/ManyBody/Dynamics/GraphPropagation.lean)
use time-independent generators. QICLean separately constructs a
[one-time unitary evolution](https://github.com/LionSR/QICLean/blob/9589affe9143f826d118469c772c744adbbfd29e/QICLean/Analysis/Exponential/UnitaryEvolution.lean)
for a bounded continuously differentiable generator. These do not give the
two-time finite F-norm bound for arbitrary continuous interactions proved
here. The mathematical estimate is classical.

## Proof route

1. For the Volterra operator on continuous matrix-valued paths on a compact
   interval of length \(L\), the \(n\)-th iterate has Lipschitz constant at
   most \((ML)^n/n!\), where \(M\) bounds the generator norm. A contracting
   iterate gives a fixed point. Differentiate the integral equation and
   \(U^\dagger U\) to establish the ODE and unitarity.
2. Remove the dynamics wholly inside the first support. Its commutator
   satisfies a forced equation whose inhomogeneity contains only crossing
   interactions. Unitary conjugation removes the homogeneous part and
   yields a norm bound by the integrated forcing.
3. Each continuation sums over interactions crossing the current support.
   Pair counting and convolution bound the overlap contribution by \(pW\) and
   the propagated weight by \(pCW\). Iteration gives the accumulated
   exponential, with a factorial remainder tending to zero.
4. The crossing-only first step yields the first interaction-boundary weight.
   Time reflection handles both orders of the time arguments, and swapping
   the observables in the unitarily conjugated commutator gives the minimum.
