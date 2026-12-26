# The ordinary Hochschild–Serre spectral sequence

**Source.** G. Hochschild and J.-P. Serre, *Cohomology of Group Extensions*,
Transactions of the American Mathematical Society **74** (1953), 110–134,
Chapter I, §7, Proposition 7 (p. 117).
[Original article](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/hochschild-serre.pdf#page=8).
The proposition states the existence of the spectral sequence with
second page H^p(G/N,H^q(N,A)) and graded abutment H^{p+q}(G,A).
Here it is proved through the standard derived-functor construction.

Import `TruthMines.Core.NumberTheory.EllipticArithmetic.Cohomology.HochschildSerre`.
For any group G, normal subgroup N, and integral G-representation A, the
following are now available.

* `hochschildSerreSpectralObject` is the actual native Grothendieck
  spectral object. Its first-quadrant sequence uses the existing native
  cohomological page and differential, not a separately axiomatised sequence.
* `hochschildSerreE₂Iso` identifies every bidegree of its second page
  with the actual Mathlib `groupCohomology` of the quotient group. The
  coefficient representation `normalSubgroupCohomologyRep` has literally
  the ordinary subgroup-cohomology carrier, with the canonical derived
  quotient-invariants action transported onto it.
* `normalSubgroupCohomologyForgetIso` is a natural isomorphism, in
  every degree, with the ordinary subgroup-cochain cohomology after
  forgetting the quotient action.
  `normalSubgroupCohomologyRepIso` is an isomorphism of actual quotient
  representations; `normalSubgroupCohomologyResolutionIso` computes it
  from the homology of the normal-subgroup-invariant subcomplex of
  **any** injective G-resolution.
  `normalSubgroupInvariants_action_mk` identifies the degreewise
  quotient action with the action of a lift in G on the invariant
  submodule.
* `hochschildSerreAbutmentIso` is the abutment isomorphism to the actual
  ordinary group cohomology H^n(G,A) in every degree. The genuine
  increasing filtration on that module is
  `hochschildSerreFiltration`, with actual monomorphisms and compatible
  inclusions (`hochschildSerreFiltrationMono`,
  `hochschildSerreFiltration_eq_mk`,
  `hochschildSerreFiltrationMono_comm`). It starts at zero and ends at
  the full subobject at n+1 (`hochschildSerreFiltration_finite`).
* `hochschildSerrePageGradedIso` gives the cokernel of the actual
  filtration inclusion at bidegree (p,q) whenever r is at least p+2 and
  q+2; `hochschildSerreStableDifferentials` proves both differential
  directions vanish there. These are the strong first-quadrant
  convergence and associated graded conclusions.

## Proof and reuse

The proof uses the genuine Mathlib induction construction
`Rep.indFunctor`, its coinvariant-tensor-product model, and its
adjunction with `Rep.resFunctor`. In `InductionCosetDecomposition`
the explicit linear equivalence `inductionCosetEquiv` writes its
underlying module as the direct sum of coefficient modules indexed by
actual right cosets. Its two inverses and coefficient naturality prove
that induction preserves monomorphisms, so restriction preserves
injectives. No finite index, finite group or coefficient divisibility
is assumed.

`QuotientDerivedInvariants` uses the actual Mathlib
`Rep.quotientToInvariantsFunctor`. Inflation is its left adjoint
(`quotientInvariantsAdjunction`); inflation preserves monomorphisms, so
the quotient-invariants functor preserves injectives. The natural
isomorphisms `quotientInvariantsForgetIso` and `totalInvariantsIso`
identify the underlying subgroup invariants and iterated invariants
respectively. Enough injectives are transported from modules over the
genuine group algebra using the existing representation equivalence.

`DerivedExactPrecomposition` maps real injective resolutions along
an exact, injective-preserving functor, reusing the existing
`mapInjectiveResolution` and `mapInjectiveResolution_commutes_zero`
declarations originally in `EtaleClosedSupport`. These are extracted
unchanged (including their original fully qualified names) into
`InjectiveResolutionTransport` and re-imported by the existing
étale module, avoiding a dependency from generic category theory on
scheme-specific geometry. The bar comparison uses the existing
`ChainComplex.linearYonedaObj`; evaluation at one uses
`ModuleCat.homAddEquiv` and `LinearMap.ringLmapEquivSelf`. The right
coset representative is Mathlib’s `Quotient.out`. Its ordinary derived comparison is combined with the
existing exact-postcomposition comparison to establish the subgroup
cohomology identification.

`OrdinaryDerivedGroupCohomology` proves the all-degree comparison
`ordinaryDerivedGroupCohomologyIso`: in degree zero it uses the native
H0-invariants isomorphism. In positive degrees both models are
naturally compared to the actual derived-category Ext of the trivial
integral representation. The existing represented-right-derived Ext
comparison computes the injective side; `ProjectiveExtComparison`
computes the projective side using native
`ProjectiveResolution.extMk`, the actual cycle and cokernel maps,
and the native Ext boundary and surjectivity theorems.
The real Mathlib bar resolution and its inhomogeneous cochain
isomorphism are used, including naturality in coefficient maps.
The existing Mathlib `groupCohomology.functor ℤ G n` is used directly,
including its action on coefficients. No independent definition of group
cohomology or its functor is introduced.
With these comparisons, the adopted
`DerivedGrothendieckSpectralSequence` and
`SpectralObjectPagesConvergence` supply the sequence, differentials,
and strong convergence.

The quotient action is the standard derived action on invariants of
a normal subgroup: it is induced on the cohomology of the actual
quotient-representation complex obtained from an injective
G-resolution. The code uses this formulation, not a chosen trivial
action. It does not separately establish the explicit bar-cochain
conjugation formula following Proposition 7, nor identify this
spectral sequence with the different cochain filtration in Chapter II
of the article. It proves the existence and E2/graded-abutment
statements of Proposition 7 with the standard derived action.
