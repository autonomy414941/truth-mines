# Sampled shifted-block tables and curve-period precision

The established shifted-table construction from Cobham's proof is shared
by the existing BetaExpansions, BetaDistance, IndependentBases,
PadicDynamics, DigitIndependence and LowComplexityNumbers proofs. It is
independent of the problem-specific morphism, digit or orbit vocabulary.

The canonical free-natural-ultrafilter exponential scale is
[`ExpScale.samplingScale`](../../Shared/SamplingScale.lean).
[`Moderate`](Sequences.lean) is the actual shared `ExpScale.HeightO`
specialized to that scale; `moderate_iff` gives exactly the original
positive eventual linear-height bound. The existing native height-growth
operations supply addition, multiplication, constants, negation and
inversion, without separate estimates in the Result packages.
The existing natural-sequence constructor `Arith.natScale` belongs to
the older complex-algebra scale model in `Arith/Scale/Basic`. Importing
that model together with the generic residue scale causes a pre-existing
`ExpScale.mildRing` declaration collision. The sampling specialization
therefore retains its original lightweight `ExpScale` constructor
instead of importing the unrelated older model.

* [Sequences](Sequences.lean): sampling germs, S-unit shifts, common marks
  and finite total height bounds.
* [ShiftSpace](ShiftSpace.lean) and [GermBasis](GermBasis.lean): shifted
  submodules, finite shift extraction, independent germ bases and stable
  product rank using the shared [polynomial-growth lemma](../../../../Analysis/PolynomialGrowth.lean).
* [Tables](Tables.lean): actual multiplication tables with bounded rank
  ratio and finite shifts.
* [Adelic](Adelic.lean) and [Restrictions](Restrictions.lean): the
  single-place bounds and independence of threshold restrictions.
* [Precision](Precision.lean) and [Transfer](Transfer.lean): uniform
  precision and the existing `relation_bound` via an actual projection
  of period coefficients.

The final relation theorem is unchanged: fixed blocks of linear height,
one unit block and shifted approximants with a nonzero projected limit
give the established height- and rank-controlled exponential precision
bound. No new transcendence claim is made here. The problem-specific
Statement and Solution entry points remain in their Results packages.
