# Continuous Hochschild–Serre spectral sequence

**Reference:** J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of
Number Fields*, second edition, Chapter II §4, Theorem 2.4.1,
[page 112](https://www.mathi.uni-heidelberg.de/~schmidt/NSW2e/NSW2.3.pdf#page=125).

## Main result

For every profinite group `G : Type` (compact Hausdorff
zero-dimensional topological group), every closed normal subgroup
`N`, and every discrete continuous integral representation `A`,
the canonical first-quadrant spectral sequence is

\[
E_2^{p,q}=H^p_{\mathrm{cts}}(G/N,H^q_{\mathrm{cts}}(N,A))
\Longrightarrow H^{p+q}_{\mathrm{cts}}(G,A).
\]

There is no open-subgroup, finite-index, torsion, finite-module, or
continuous-global-section assumption. The ambient universe is the
same as that of the adopted native continuous derived-invariants
comparison. Cohomology modules are Mathlib's actual
`continuousCohomology`, with their topology forgotten as integral
modules, not a replacement cochain construction.

The public declarations in `ContinuousHochschildSerre.lean` give:

* `continuousHochschildSerreSpectralObject`: the actual spectral
  object of the two successive invariant functors;
* `continuousHochschildSerreE₂Iso`, in every bidegree, and
  `continuousHochschildSerreAbutmentIso`, in every total degree;
* `continuousHochschildSerreFiltration_finite`, the zero and full
  stages of the increasing filtration on the native abutment,
  with actual monomorphisms and their commuting inclusions;
* `continuousHochschildSerrePageGradedIso`: the actual successive
  filtration quotient at every sufficiently late page, with an
  explicit stabilization bound and vanishing incoming/outgoing
  differentials.

The quotient action in the E2 term is the derived action of the
actual quotient-invariants functor. It is an orbit-locally-constant
representation on the native subgroup cohomology itself.
`continuousNormalSubgroupStandardResolutionIso` identifies it with
the cohomology of the normal-invariant subcomplex of the genuine
standard continuous homogeneous G-resolution (the resolution
used in the reference), and `continuousNormalSubgroupResolutionIso`
does the same for any injective G-resolution. In both cases the
termwise action is the existing native quotient action on the actual
N-invariant submodule. The coefficient natural isomorphisms
`continuousNormalSubgroupForgetNativeIso_natural` and
`continuousNormalSubgroupCohomologyFunctor_map` identify the
underlying maps with Mathlib's actual continuous cohomology maps.

## Proof structure

1. **Closed subgroup restriction of coinduction.**
   `ClosedCoinducedAcyclic.lean` proves contraction in every positive
   degree of continuously coinduced coefficients, after restriction
   to any compact subgroup of the compact zero-dimensional group.
   A locally constant homogeneous cocycle factors under right
   multiplication by an open normal subgroup of the subgroup.
   Choose a smaller ambient open normal subgroup whose intersection
   is contained there. The existing algebraic coset-coordinate
   construction on this finite ambient quotient gives a continuous
   subgroup coordinate equivariant modulo the prescribed subgroup.
   Inserting this coordinate into the actual cocycle yields the
   continuous primitive; exact equivariance follows from the
   cocycle's right-invariance. No global section is posited.
2. **Genuine derived acyclicity.**
   `DerivedAcyclicVanishing.lean` proves the equivalence of the
   actual total-derived localization comparison with vanishing of
   every positive ordinary right derived functor when the functor is
   left exact. The proof uses the actual injective resolution,
   preservation of its augmentation kernel and extension by zero.
   `DerivedAcyclicPrecomposition.lean` extends the existing exact
   precomposition comparison from injective-preserving to merely
   acyclic-image exact functors, via the existing canonical derived
   composition comparison and the native single-complex functor.
3. **Actual continuous quotient invariants.**
   `DiscreteContinuousQuotientInvariants.lean` restricts the native
   representation restriction and inflation/quotient-invariants
   adjunction to the established abelian full categories of discrete
   continuous modules. Restriction and inflation are exact; quotient
   invariants preserve injectives. The actual twofold invariant
   functor is canonically the original invariant functor.
4. **Subgroup comparison.**
   `DiscreteContinuousSubgroupAcyclic.lean` uses the split monic
   coinduction unit of an injective G-module to show its restricted
   subgroup invariants are acyclic, then the exact-precomposition
   comparison identifies the underlying quotient-derived groups
   with subgroup cohomology. The native standard resolution's terms
   are also acyclic for quotient invariants, by the existing
   diagonal untwist and this closed-subgroup vanishing.
5. **Convergence.** Apply the adopted native Grothendieck spectral
   sequence and its finite first-quadrant convergence to the
   actual quotient and whole-group invariants. The adopted natural
   continuous cohomology comparison identifies E2 and the abutment.

This extends—not duplicates—the ordinary group Hochschild–Serre
theorem and the continuous derived-invariants comparison already
present in Core. It proves NSW Theorem 2.4.1. Explicit identification
of the transgression with an inhomogeneous cocycle formula (NSW
Theorem 2.4.3) and nondiscrete topological coefficient theories are not
claimed here.
