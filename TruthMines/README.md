# TruthMines Lean 4 Formalizations

Every Lean 4 module under `TruthMines/` is discovered automatically by `lakefile.toml` (`globs = ["TruthMines.+"]`) and audited in CI by `tools/verify_lean.py` for zero `sorry` warnings, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Each problem lives in its own topic-named directory (`TruthMines/<Topic>/`) with its own `README.md` and optional `Questions.lean` (`@[open_question]` declarations inspected via `python3 -B -m frontier --lean`). No central package list or root import file is maintained manually.

## Shared theory foundations

| Module | Role |
| --- | --- |
| [Core/AntipodalShattering.lean](Core/AntipodalShattering.lean) | Counting antipodal sign families via VC-shattering (Cover's bound $2 V(n - 1, d)$) and Hamming-ball avoidance |
| [Core/ArcMatrix.lean](Core/ArcMatrix.lean) | Finite arcs, Chowdhury's determinant matrix, and the projective Vandermonde formula |
| [Core/BetaIntegral.lean](Core/BetaIntegral.lean) | Real beta integrals and the fundamental theorem of calculus on open intervals |
| [Core/BipartiteListColoring.lean](Core/BipartiteListColoring.lean) | König edge coloring and Galvin list edge coloring for finite bipartite multigraphs |
| [Core/ChvatalHanson.lean](Core/ChvatalHanson.lean) | Edge bound for a graph with bounded maximum degree and matching number |
| [Core/EuclideanPeriodization.lean](Core/EuclideanPeriodization.lean) | Dimension-generic unit-distance-avoiding sets, upper cube density, measurable chromatic-number obstructions, explicit periodic box colorings, and torus periodization in $\mathbb{R}^d$ |
| [Core/FiniteAbelianTwoTorsion.lean](Core/FiniteAbelianTwoTorsion.lean) | Two-torsion and the sum of all elements in finite abelian groups |
| [Core/HarmonicTensors.lean](Core/HarmonicTensors.lean) | Explicit symmetric traceless tensor feature maps and integration-free Gegenbauer spherical harmonic PSD kernels (degrees $1$ to $5$, all $d \ge 1$) |
| [Core/IntervalBnB.lean](Core/IntervalBnB.lean) | Exact rational interval arithmetic, box squared-distance enclosures, and adaptive branch-and-bound certificate trees |
| [Core/Jung.lean](Core/Jung.lean) | Jung's enclosing-ball theorem in $\mathbb{R}^d$ with sharp radius $\sqrt{\frac{d}{2(d+1)}} \operatorname{diam}(S)$ via Helly's theorem |
| [Core/KernelFixedPoint.lean](Core/KernelFixedPoint.lean) | Zero-Mathlib sign-magnitude fixed-point arithmetic (`SInt`), interval predicates, and range-reduced `2^31`-scale `(sin, cos)` Horner evaluator for fast kernel reduction (`decide +kernel`) |
| [Core/NeymanPearson.lean](Core/NeymanPearson.lean) | Randomized likelihood-ratio threshold tests attaining Neyman–Pearson oracle power and pointwise monotonicity across levels |
| [Core/Permanent.lean](Core/Permanent.lean) | Shared `Matrix.permanent` identities (permutation invariance, conjugation, scaling, block-diagonal multiplicativity) |
| [Core/RegularMatrixDecomposition.lean](Core/RegularMatrixDecomposition.lean) | Regular nonnegative integer matrices as sums of permutation matrices |
| [Core/Resolvent.lean](Core/Resolvent.lean) | Shared bounded-operator resolvent, isometric conjugation, finite-dimensional invariant restriction, and analytic inverse lemmas |
| [Core/TolerantPartition.lean](Core/TolerantPartition.lean) | Tolerant Tverberg partitions of finite point sets in $\mathbb{R}^d$ and exact `ENat` threshold definitions |
| [Core/TorusSpectralDual.lean](Core/TorusSpectralDual.lean) | Multidimensional torus Parseval autocorrelation, scale-derivative Bessel-ladder transfer, isotropic planar rotation frames, planar hypermetric cuts, and spectral/radial dual density upper bounds in $\mathbb{R}^d$ |
| [Core/TrigHornerSoundness.lean](Core/TrigHornerSoundness.lean) | Real-analytic soundness bridge for `Core/KernelFixedPoint`: `SInt` semantics, Lagrange Taylor remainders, and certified `evalSinCosNat` Horner enclosures |
| [Core/Unitary.lean](Core/Unitary.lean) | Shared complex Hilbert–Schmidt inner product, orthonormal Hermitian basis, commuting real-symmetric eigenbasis, and smooth unitary exponential curves |
| [Core/WeightedVariance.lean](Core/WeightedVariance.lean) | Weighted Cauchy–Schwarz inequality and weighted-mean equality characterization on finite sets |
| [KroneckerSDP](KroneckerSDP/README.md) | Rational Kronecker-product PSD certificate engine |
| [Frontier.lean](Frontier.lean) | Kernel-checked `@[open_question]` and `#frontier` metadata |

New general domain theories extracted on demand belong in shared modules under `Core/` or alongside `KroneckerSDP` rather than duplicated inside single-problem folders.
