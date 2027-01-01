# Bounded Hölder Banach spaces

For real normed vector spaces `E` and `F`, the space `BoundedHolder E F m α` consists of actual globally $C^m$ functions $f:E\to F$ with all Fréchet derivatives through order $m$ bounded and the highest derivative Hölder continuous with exponent $\alpha$. Its norm is

$$
  \max\left\{ \max_{0\le j\le m}\sup_{x\in E}\|D^jf(x)\|,
              [D^mf]_{\alpha}\right\},
\qquad
  [g]_{\alpha}=\sup_{x\ne y}\frac{\|g(x)-g(y)\|}{\|x-y\|^{\alpha}} .
$$

For $0<\alpha\le1$ this is the classical **big** bounded Hölder space. The implementation also permits any nonnegative exponent through the same quotient formula; at exponent zero the difference term measures oscillation, rather than being the usual convention for the $C_b^m$ norm. For exponents above one, subdivision on line segments forces the top derivative to be constant; boundedness of the lower derivatives then leaves only constant functions. This is a degenerate extension, not higher differentiability in another notation. No approximation by smooth functions in the big Hölder norm is assumed.

## Main interface

- [JetGraph.lean](JetGraph.lean): represents bounded Hölder functions by a closed submodule of a finite product of Mathlib bounded continuous function spaces and the space of bounded continuous difference quotients on the off-diagonal. Adjacent jets are constrained by actual `HasFDerivAt`. Uniform convergence of the jets preserves these constraints by Mathlib's uniform-limit differentiation theorem. If `F` is complete, this is a Banach space, without a completeness or finite-dimensionality assumption on `E`.
- [Basic.lean](Basic.lean): `HasBoundedHolder` is the function-level condition using native `ContDiff`, `iteratedFDeriv`, and `HolderWith`. The `BoundedHolder.functionEquiv` identifies the graph with exactly these functions; the `FunLike` interface makes equality pointwise. `BoundedHolder.norm_eq_max` gives the classical norm, with the native least constant `nnHolderNorm`. Point evaluation is a bounded linear map of norm at most one.
- [Derivative.lean](Derivative.lean): `BoundedHolder.fderivCLM` is actual differentiation from order $m+1$ to order $m$ at the same Hölder exponent, with operator norm at most one. `postcompCLM` and `directionalCLM` provide bounded linear maps for linear postcomposition and directional differentiation.
- [Inclusion.lean](Inclusion.lean): `lowerCLM` is the whole-space lower-order Hölder inclusion for `α ≤ 1`, with norm at most two; bounded Lipschitz regularity supplies the lower-order Hölder estimates used in the Schauder chapter.
- [Invariant.lean](Invariant.lean): arbitrary families of source symmetries define closed linear subspaces with inherited completeness for complete codomain. This covers periodicity and evenness as particular invariance constraints; no separately chosen coordinate system, dimension or period is built into the API.

### Calculus and compact even periodic subspaces

The weighted angular Schauder chapter adds native bounded pointwise multiplication
(`Product`, `TameProduct`), affine pullback and pointwise probability averaging
(`AffinePullback`, `Averaging`, `AffineAverage`), bounded jet composition and
local estimates (`Composition`, `LocalBounds`, `CompactExtension`), and explicit
smooth radial coefficient and lift estimates. They use actual derivatives at
every point, not merely the jets on a finite sampling set.

`Periodic` constructs `EvenPeriodic2 m α` as the closed submodule for the two
genuine translations and two separate reflections, of period 2π. `PeriodicDerivatives`
provides the actual angular partial derivatives and vanishing of their first
normal derivative at the reflection axes. `UniformJetLimit`, `CompactJets` and
`PeriodicCompact` give sequential compactness of bounded balls in the topology
of every uniform derivative jet; the limit retains its given top Hölder bound.
`LowerCompact` and `CompactSupportEhrling` give lower-order compactness
and interpolation at 0 < α < 1. `PeriodicUniformNorm` provides the
ordinary function supremum norm of the even periodic spaces.
`CompactSupportJets` gives bounded-jet compactness on a common compact support;
`PeriodicCompactInclusion` gives actual compact operators for every strict
order-lowering inclusion of the even periodic spaces. No top-order smooth
density is used. These tools support the [actual round-product Schauder estimate
and zonal Fredholm theorem](../EllipticRegularity/Schauder/README.md).

## Scope and references

The Hölder-space modules provide the global Banach construction and its actual calculus and compact interpolation. The elliptic PDE estimates and Fredholm solvability statements belong to the independent Schauder chapter. It uses the existing Mathlib bounded continuous function norm and native Hölder and Fréchet differentiation APIs.

- D. Nenning and A. Rainer, *On groups of Hölder diffeomorphisms and their regularity*, §2.1, printed p. 4, [author's PDF](https://www.tuwien.at/mg/arainer/wp-content/uploads/2025/03/hoelder-ode.pdf#page=4). The global max-norm construction above specializes their open-domain definition to the whole domain $U=E$.
- L. C. Evans, *Partial Differential Equations*, 2nd ed., §5.1, Theorem 1 and equation (3): completeness of classical Hölder spaces, with a sum-of-partial-derivatives norm convention in finite dimension. The classical whole-space case in finite dimension has an equivalent norm; this construction uses the max-norm convention and works for a normed source and Banach codomain.

## Related formalizations

The external Apache-2.0 TauCeti library has a closely related [global space](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Holder/Iterated.lean) (`CkHolderSpace`) and an [open-set space](https://github.com/TauCetiProject/TauCeti/blob/main/TauCeti/Analysis/Holder/OpenSet/Basic.lean) (`CkHolderSpaceOn`). They use a sum norm. The present independently implemented construction uses a max norm and native bounded continuous off-diagonal quotient; it is limited to the whole source space. No TauCeti code or documentation has been copied or imported. The construction is missing from the pinned Mathlib and TruthMines Core, not from all public Lean libraries.

All Lean files are MIT licensed.
