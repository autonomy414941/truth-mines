# Zero density with varying conductor and archimedean parameters

[Statement](Statement.lean) and [proof](Solution.lean) of
`TruthMines.Results.CuspidalDensity.cuspidalDensity`.

Fix $\sigma_0>1/2$, an exponent cap $A\ge1$ and $\varepsilon>0$.
For a family with positive semidefinite Euler logarithms, suppose that its
targets $f_i$ are entire and the pair functions $D_{ij}$ have only possible
simple poles at one on the diagonal. Use $T^{e/2}$ and $T^p$ for the
growth budgets for targets and pairs on the left of the critical strip,
with $0\le e,p\le A$. The precise hypotheses in `Family.Valid` allow
small power losses, polynomial growth outside the height range, and
require right-hand absolute convergence bounds and a bound on the
diagonal residues. `Family.Reflects` requires the weighted functional
equations of the targets with polynomial growth in the shift and
conductor cost $T^{e\Re w/2}$ for each transformed weight. The family, height $H$, auxiliary row and coefficients
can all vary with $T$.

The sum of the analytic orders of the $f_i$ at **all** points with
$\sigma\le\Re s\le1$ and $|\Im s|\le H$, tested on arbitrary finite
sets of row and point pairs, is at most
$$
 T^{(1-\sigma)(2p/(2\sigma-1)+e)+\varepsilon}
 \qquad(\sigma_0\le\sigma\le1)
$$
for sufficiently large $T$. There is no cardinality or spacing hypothesis
on the samples and no zero-free hypothesis on any other family.

## Application and comparison

For a fixed number field of degree $d$, take all unitary cuspidal
$\mathrm{GL}_n$ representations, $n\ge2$, with analytic conductor
at most $Q$ and central character trivial on the diagonal positive reals.
Set $T=QH$, $T^p=Q^n H^{dn^2/2}$, $T^e=Q H^{dn}$. The resulting bound
for the completed standard functions includes nonholomorphic Maass forms,
changing archimedean parameters, changing levels and ramified primes.
The [paper](../../../papers/cuspidal-density/main.tex) explains the
classical automorphic input and the extension to an auxiliary
representation when the target is entire. The Lean theorem proves
the analytic estimate. The independent [model check](../../../papers/cuspidal-density/Witness.lean)
realizes every hypothesis for all primitive nonprincipal Dirichlet
characters at a common, varying modulus. It checks nonemptiness at
modulus three and applies the theorem at growing modulus and height in
`CharacterTest.density_test`. Its exponents are chosen only to test
the model. The higher-rank ramified calculation, the negative-shift
gamma argument and the literature comparison are on paper.

[Pascadi and Thorner, Theorem 1.3](https://arxiv.org/abs/2508.14888v3)
already allows selection of just the rows with a zero. If $R$ is the
count and $\Delta=1-\sigma$, the selected set has size at most $R$.
Moving $R^{4\Delta}$ to the left after raising to $1+2\Delta$ gives
$(Q^{2n+1}H^{dn(n+1)+4})^{\Delta/(1-2\Delta)}(QH)^{o(1)}$.
Over the rationals for $n=2$, $H=Q$ and $\sigma=9/10$, (2) of our
paper gives the exponent $13/10$ of $Q$. Selection in their Theorem 1.3
gives $15/8$. Combining their detector with the central moment estimates
prior to the choice of integer moment on p. 27 gives $45/26$ at $k=3$.
Section 1 gives the optimization for that specific combination.
At bounded height the exponent $3/5$ obtained here also follows from
their inputs, although selection in their Theorem 1.3 alone gives $5/8$.
We claim no improvement there. On a sufficiently thin prescribed
subfamily the direct subset estimate can be stronger.
The saving in the logarithm relative to selection in Theorem 1.3,
before the additive losses, is
$\Delta(2\Delta e\log T+4\log H)/(2\sigma-1)$.
At the edge the additive loss matters. The result can allow zeros
arbitrarily close to one.

## Proof map

* `Modes`, `Mask` and `Inverse` exponentiate the given Gram
  coordinates of the logarithms and prove exact cancellation through
  the truncation length. Repeated sizes are allowed.
* `Series`, `Kernel`, `Detector`, `PairShift` and `PairBound` invert
  the series and move the contours. A divided difference removes the
  origin pole from every pair integral.
* `Jensen` and `Rows` bound the weighted sum from the pole, using
  actual analytic orders throughout.
* `Gram` and `Dual` put a common column against all rows.
  `Joint`, `InverseColumn` and `InverseMean` use the same rows for the
  short inverse and for both products on the central line. The frequency
  is common and cancels in all pair heights.
* `Mirror`, `Tail`, `PolyShift` and `Approximate` move the completed
  integral and derive a common cutoff from the functional equation.
  Conjugating the negative line puts the same coefficients on both sides.
* `Critical`, `TargetMean` and `ShiftMean` sum before integrating, with
  no uniform value assumption on the products at the zero ordinates.
* `Absorb`, `Exponents` and `Lengths` absorb both off-diagonal
  contributions and optimize the two lengths.

The shared Core [Riesz polynomials](../../Core/NumberTheory/Analytic/DirichletZeros/Ingham/RieszPolynomials.lean) and [vertical-contour bounds](../../Core/NumberTheory/Analytic/DirichletAFE/VerticalContourBounds.lean), together with the existing elementary first-moment lemmas from `HybridDensity.FirstMoment`, are reused. The argument has no dependency
on Dirichlet GRH.
