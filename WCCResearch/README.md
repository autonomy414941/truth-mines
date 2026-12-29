# Vacuum data in the critical weighted smooth topology

Research branch for the generic-data part of four-dimensional vacuum weak cosmic censorship. The global evolution assertion is open here. No result directory or final statement is being proposed.

## What Lean checks

The specification is the unchanged [draft at 3dd0deae0](https://github.com/autonomy414941/truth-mines/blob/3dd0deae0e0b35eb6d4beb056ba453212b2854a8/TruthMines/Results/WeakCosmicCensorship/Statement.lean). All new results are in `TruthMines.Results.WeakCosmicCensorship.Weighted`. The main theorem in [DataBaire.lean](DataBaire.lean) gives a compatible complete metric on the actual marked vacuum constraint data. No separability of the full space is assumed. The same file identifies the precise censorship claim with membership of the set of censored data in the residual filter. This equivalence does not prove that membership.

1. [WeightedJets.lean](WeightedJets.lean) proves that the map taking all weighted derivatives of the metric deviation and second form to pairs of bounded continuous functions is a topological embedding. The finite maximum argument keeps the strict uniform margin in the specification.
2. [JetLimits.lean](JetLimits.lean) and [JetConvergence.lean](JetConvergence.lean) identify the limits of derivative coordinates with derivatives of the recovered fields, using uniform convergence of the derivatives. They prove smoothness, the weighted bounds and pointwise convergence of the actual linear maps.
3. [PositiveJets.lean](PositiveJets.lean) and [PositiveLimit.lean](PositiveLimit.lean) test positivity on compact subsets of position and vector space. For a positive point of the closure they recover a smooth nondegenerate metric and symmetric second form on the tangent bundle.
4. [Christoffel.lean](Christoffel.lean), [ConnectionLimits.lean](ConnectionLimits.lean), [SecondLimits.lean](SecondLimits.lean) and [RicciLimits.lean](RicciLimits.lean) derive the connection from the intrinsic Koszul identity, differentiate it, and pass the native Ricci tensor, inverse Gram entries and covariant derivative of the second form to the limit.
5. [FixedContractions.lean](FixedContractions.lean) and [ConstraintLimits.lean](ConstraintLimits.lean) evaluate the two constraints in one fixed basis for the sequence and the limit. A basis orthonormal at the limit need not be orthonormal at any approximating datum. The two contractions are compared with the intrinsic equations in every orthonormal frame.
6. [DataBaire.lean](DataBaire.lean) proves that the image equals its closure intersected with the positivity locus. [GDeltaEmbedding.lean](GDeltaEmbedding.lean) supplies a closed embedding for a general embedded Gδ by adjoining reciprocals of functions vanishing on the excluded closed sets.

## Reproduction

The worktree is based on upstream `559a5c3964c23aee5019894080ae7b1d8bd1148b`. The Git object for the draft above must be present locally. In a fresh clone, fetch branch `wcc-deformation-741e` from the research fork to get it. No source file in the result tree needs to be installed or edited.

Run `bash WCCResearch/check_lean.sh` from the repository root. It checks the SHA-256 of the Git blob, loads the draft under the generated build directory, compiles the research modules with warnings as errors and checks the axiom output of the listed declarations. It uses the project toolchain and dependencies. Run `python3 -B WCCResearch/check_critical_ends.py` with SymPy for the separate algebra checks.

## Paper argument

[critical-ends.md](critical-ends.md) studies gluing an assigned exact exterior at the critical weights, the category reduction to tail classes and the remaining fixed-reference affine tests. [check_critical_ends.py](check_critical_ends.py) tests specific algebraic identities and degeneracies. These checks do not certify the nonlinear estimates, the category reduction, or any conclusion about the future null boundary.
