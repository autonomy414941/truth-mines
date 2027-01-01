# Log-free hybrid zero density

The [statement](Statement.lean) and [solution](Solution.lean) specify and prove
`TruthMines.Results.HybridDensity.logFreeDensity`. Fix a family of entire
completed twists by primitive Dirichlet characters, with common coefficients
of Euler degree at most $d$ and the analytic assumptions in `Family.Admissible`.
Assume a logarithmically weighted second moment for both coefficients and their
Dirichlet inverses on prime powers, as in `PrimeBound`.

For $T\ge2$ and $\sigma_0\le\sigma\le1$, with $\sigma_0>3/4$,
sum the analytic orders of **all** the completed functions over
$\sigma\le\Re\rho\le1$ and $q_\chi(1+|\Im\rho|)\le T$.
For every $\varepsilon>0$ this sum is
$$
 O_{\mathcal F,\sigma_0,\varepsilon}
 \big(T^{(d+\varepsilon)(1-\sigma)}\big).
$$
No characters or zeros are discarded. At $\sigma=1-H/\log T$ the
bound is independent of $T$ for bounded $H$. At $\sigma=1$ this implies
finiteness across the entire family. The estimate allows isolated zeros.

For the full rational twist family the power beats the elementary
$O(T^2\log T)$ count for fixed $\sigma>\max(3/4,1-2/d)$ with
sufficiently small loss. For one function the comparison with
$O(T\log T)$ needs $\sigma>\max(3/4,1-1/d)$.
The degree-one Dirichlet case is already zero-free in this range.

The proof uses GRH for Dirichlet characters to control character quotients,
via `poleFreeLFunction_ne_zero` from
`TruthMines.Core.NumberTheory.Analytic.PrimeProgressions.ZeroFree`
and ultimately `TruthMines.Core.NumberTheory.ExtendedRiemannHypothesis.Main`.
There is no zero-location hypothesis on the target family.

The [paper](../../../papers/hybrid-density/main.tex) gives the proof and
the external comparisons. It includes the classical Rankin–Selberg verification
for all primitive Dirichlet twists of a fixed unitary cuspidal representation
of degree at least two over the rationals, including ramified twists and Maass
forms. Those identifications are on paper. A separate
[Lean check](../../../papers/hybrid-density/Witness.lean) instantiates the
hypotheses for actual Dirichlet functions and their squares, testing the
conventions independently of the proof.

The generic Riesz weights and finite Dirichlet-polynomial inversion now use
[Core RieszPolynomials](../../Core/NumberTheory/Analytic/DirichletZeros/Ingham/RieszPolynomials.lean) and [Core RieszSmoothing](../../Core/NumberTheory/Analytic/DirichletZeros/Ingham/RieszSmoothing.lean); the shifted-pole and L¹ contour bounds use
[Core VerticalContourBounds](../../Core/NumberTheory/Analytic/DirichletAFE/VerticalContourBounds.lean).
The fixed-margin input in [Density](Density.lean) uses a reflected first
moment. The proof near one matches the Fourier frequencies to a
multiplicative weight and averages a common scale before bounding the
residue. [Scaled](Scaled.lean) controls coincident ordinates,
[Spacing](Spacing.lean) counts with multiplicity, [Edge](Edge.lean) absorbs
the resulting spacing loss, and [Combined](Combined.lean) joins the two ranges.
