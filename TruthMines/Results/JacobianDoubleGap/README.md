# Total degrees just above a ratio of two

Let $P, Q \in K[x, y]$ be a plane Keller pair over a field $K$ of characteristic
zero (`IsPlanarKellerPair P Q` from
[Core planar Jacobian vocabulary](../../Core/Algebra/Polynomial/PlanarJacobian/Basic.lean)).
Suppose their ordinary total degrees satisfy $\deg P = a$ and $\deg Q = 2a + t$
with $0 < t$ and $2t^2 < a$. Then $t \mid a$, and there exists a prime $p$ such
that $p \mid a / t$ and $3p \le t$.

## Package Layout

- [Statement.lean](Statement.lean) — canonical specification defining `Claim.small_remainder`.
- [Solution.lean](Solution.lean) — proof entry point exposing `small_remainder : Claim.small_remainder`.
- [Main.lean](Main.lean) — reduces the problem via `terminal_divisor` and `rational_gap` from
  [JacobianDegreeSparsity/Main.lean](../JacobianDegreeSparsity/Main.lean) to reduced degrees
  $(m, 2m + 1)$ with $a = t m$ and $2t < m$, then passes to an algebraic closure.

## Proof Structure

1. **Degree reduction** ([Main.lean](Main.lean), [Input.lean](Input.lean)):
   The rational-gap and terminal-divisor theorems force $t \mid a$, placing the
   pair at reduced degrees $(m, 2m + 1)$ over an algebraically closed field.
2. **Simultaneous fits** ([Strict.lean](Strict.lean), [Quotients.lean](Quotients.lean),
   [Simultaneous.lean](Simultaneous.lean), [Matching.lean](Matching.lean)):
   Constructs and transports a pair of univariate polynomial fits for the first
   two successive quotients by the transverse derivative across every strict face.
3. **Obstruction** ([Comparison.lean](Comparison.lean), [FiberBounds.lean](FiberBounds.lean),
   [FeedbackTree.lean](FeedbackTree.lean), [Contradiction.lean](Contradiction.lean)):
   Compares local quotients with their polynomial parts, transports bounds to all
   powers on each fiber, and uses a constant product to rule out the second
   commutation.

Uses helper modules from [JacobianConsecutive](../JacobianConsecutive/README.md)
and [JacobianDegreeSparsity](../JacobianDegreeSparsity/README.md).

## Verification

```sh
lake build TruthMines.Results.JacobianDoubleGap.Statement TruthMines.Results.JacobianDoubleGap.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/JacobianDoubleGap/*.lean
```
