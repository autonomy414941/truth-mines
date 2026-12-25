# Algebraic and Proof-Complexity P vs NP Barriers (`TruthMines.Results.PvsNPBarriers`)

Lean 4 formalization of six all-characteristic algebraic and proof-complexity barrier theorems:

1. **All-Characteristic Kernel-Degree Determinantal Gap and `(2d - 1)` ABP Sharpness**
   (`Claim.allCharacteristicKernelDegreeDeterminantalGapAndSharpness` /
   `allCharacteristicKernelDegreeDeterminantalGapAndSharpness`):
   generalizes Sheshadri's kernel-degree determinantal complexity bound (`arXiv:2611.03554v1`,
   Theorem 3.1 & Corollary 3.2) to arbitrary integral domains of arbitrary characteristic and
   proves universal `(2d - 1) × (2d - 1)` two-path ABP sharpness.
2. **GCT Odd-Skew Border Limit, Padded `(k + 7) × (k + 7)` Representation, and Orbit-Closure
   Invariant Blindness** (`Claim.gctOddSkewBorderLimitAndOrbitClosureInvariantBlindness` /
   `gctOddSkewBorderLimitAndOrbitClosureInvariantBlindness`):
   formalizes the `3 × 3` odd-skew border-determinant identity, Sheshadri's general
   `(k + 7) × (k + 7)` padded odd-skew affine representation, and GCT homogeneous `3 × 3`
   determinant orbit-closure invariant blindness to `Q_{3,0}`.
3. **Krajíček Lemma 5.1 Labeling-Universal Column Separation**
   (`Claim.krajicekLemma5_1LabelingUniversalColumnSeparation` /
   `krajicekLemma5_1LabelingUniversalColumnSeparation`):
   separates actual Lemma 5.1 pseudo-solution error from the uniform-path Equation (3) count across
   every leaf labeling of `readOnceColumnTree` (`arXiv:2609.35927`, §§5–6).
4. **Krajíček Lemma 4.4 Mandatory Query Retention and Equation (3) Collapse**
   (`Claim.krajicekLemma4QueryRetentionAndOmega1Obstruction` /
   `krajicekLemma4QueryRetentionAndOmega1Obstruction`):
   proves `n - 3 ≤ |Fq|^e` for every Lemma 4.4 tree on `(phpHoleSum j₀, phpHoleSum j₁)` and
   analyzes the literal unpadded `(2, 2k + 1)` binary-search tree `lemma4HoleSumTree`.
5. **Compressed Depth-`(b + 1)` Bisection Equivalence and Optimal-Depth Decay**
   (`Claim.krajicekCompressedLemma4BisectionEquivalenceAndOptimalDepthCollapse` /
   `krajicekCompressedLemma4BisectionEquivalenceAndOptimalDepthCollapse`):
   compresses `lemma4HoleSumTree` to depth `b + 1` via `U(S₁ - v₁)` with exact leaf equivalence,
   identical Lemma 5.1 expected error, and scalar-collapse Equation (3) decay.
6. **Bounded-Support Zero-Evaluation-Path Equation (3) Lower Bound**
   (`Claim.krajicekPhpDegree2BoundedSupportEquation3LowerBound` /
   `krajicekPhpDegree2BoundedSupportEquation3LowerBound`):
   establishes all-prime degree-2 bounded-support Equation (3) lower bounds and the two-sided
   sandwich on `readOnceColumnTree`.

## Module Structure

- [`Statement/Gct.lean`](Statement/Gct.lean) — GCT and determinantal complexity vocabulary.
- [`Statement/Krajicek.lean`](Statement/Krajicek.lean) — Krajíček `¬PHP_n` search-tree, design,
  and Lemma 4.4 / 5.1 vocabulary.
- [`Statement.lean`](Statement.lean) — All six formal claims (`Claim.*`).
- [`GctDeterminantalBarriers.lean`](GctDeterminantalBarriers.lean) — Proofs of the two GCT and
  determinantal complexity claims.
- [`KrajicekLemma4Obstructions.lean`](KrajicekLemma4Obstructions.lean) — Proofs of the three
  Krajíček Lemma 4.4 / 5.1 / bisection compression claims.
- [`KrajicekPhpSearchTrees.lean`](KrajicekPhpSearchTrees.lean) — Proof of the bounded-support
  zero-evaluation-path Equation (3) lower bound.
- [`Solution.lean`](Solution.lean) — Verified public theorem exports matching `Claim.*`.

## Verification

```sh
lake build TruthMines.Results.PvsNPBarriers.Solution
python3 tools/verify_lean.py --compiled --require-compiled TruthMines/Results/PvsNPBarriers/*.lean TruthMines/Results/PvsNPBarriers/Statement/*.lean
```
