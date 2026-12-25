# Chronological and causal relations

The global smooth-spacetime causal topology from [Kunzinger and Steinbauer,
Lorentzian Geometry, §3.1, Propositions 3.1.8, 3.1.14 and
3.1.17](https://www.mat.univie.ac.at/~mike/teaching/ss23/lorentzian.pdf)
is expressed on the existing native Lorentzian manifold types.

- [Basic](Basic.lean): smooth finite curve pieces, their native future cone
  conditions, finite concatenations via the usual reflexive/transitive
  closures, chronology and causal precedence.
- [ChartControl](ChartControl.lean), [ChartCurves](ChartCurves.lean):
  actual transported chart metric, native future timelike axis, local
  cone-speed and Lipschitz control, true derivative and curve-lifting
  identities.
- [AffinePerturbation](AffinePerturbation.lean), [LocalCausal](LocalCausal.lean):
  strictly timelike approximations of either endpoint of a sufficiently
  short future causal piece, using linear shifts and a true metric-error
  bound.
- [LocalTimelike](LocalTimelike.lean), [ChronologicalOpen](ChronologicalOpen.lean):
  arbitrary endpoint perturbations of short timelike pieces, openness of
  chronology globally on the product manifold, openness of chronological
  futures and pasts of arbitrary subsets, and approximation of each point
  by points strictly to its future and past.
- [PushUp](PushUp.lean): both global mixed transitivity implications for
  arbitrary finite piecewise smooth curves, by compact parameter-interval
  propagation and concatenation.
- [Boundary](Boundary.lean): for any subset of spacetime, the chronological
  future and past are the interiors of the corresponding causal sets; their
  closures and boundaries agree, and each such boundary is achronal.

The smooth pieces have actual smooth extensions at their finite ends; the
causal relation includes the reflexive path but each nontrivial causal piece
has nonzero tangent vectors. This is the piecewise smooth convention; no
equivalence with a locally Lipschitz curve formulation or claim of the
global-hyperbolicity/maximal-development theorem is asserted here. The
proofs are valid in arbitrary finite dimension with the stated native
index-one metric and continuous timelike time orientation.
