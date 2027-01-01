# Hypercube graph, flag, and averaging infrastructure

The common C6/C10 Turán machinery retains the native finite `SimpleGraph`
on Boolean coordinates and the original ordered edge-mask convention.

* [Basic](Basic.lean): vertices, coordinate flips, hypercube adjacency, edge density.
* [Subcube](Subcube.lean): oriented subcube embeddings, cardinalities, pullbacks,
  edge bijection and composition.
* [Geometry](Geometry.lean): mask/graph equality, facet/face/edge incidences,
  extension masks, and the coordinate automorphism action.
* [Automorphisms](Automorphisms.lean): three-cube generators and their induction
  principle, exact permutation-table correspondence, facet relocation and side masks.
* [Averaging](Averaging.lean): marked four-cube incidence equivalences,
  exact edge multiplicity, and shared diagonal-loss inequalities
  `sum_squareFlags_ge` and `sum_edgeFlags_ge` for finite Gram kernels.

The pure mask recursions, automorphism tables, and flag-table checks are in
[Core/Verification](../../Verification/HypercubeMask.lean); their exact bit,
sum, and stabilizer soundness is in
[HypercubeMaskSoundness](../../Verification/HypercubeMaskSoundness.lean).
[KroneckerPacking](../../Verification/KroneckerPacking.lean) retains the
zero-Mathlib integer packing/checker engine and
[KroneckerPackingSoundness](../../Verification/KroneckerPackingSoundness.lean)
its established arithmetic and Gram theorems, including the finite-index all-ones
Gram sum used by both averaging proofs. The original C₆ Statement vocabulary is
exported only from its existing Statement/Defs module so the four C₆/C₁₀ headline
Statement and Solution files remain byte-identical; the proofs import the
shared Core directly.

The actual C6 and C10 clean-mask sets, numerical Gram coefficients, integer
scales, local pruning and complete certificate shards remain in their
respective Result packages. The hypotheses of the shared averaging lemmas
are discharged by those packages' certified matrix rows, not assumed in
the frozen headline claims.
