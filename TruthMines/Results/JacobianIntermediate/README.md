# No proper rational intermediate field over one Keller coordinate

Let $P, Q \in K[x, y]$ be a plane Keller pair over a field $K$ of characteristic
zero (`IsPlanarKellerPair P Q` from
[Core planar Jacobian vocabulary](../../Core/Algebra/Polynomial/PlanarJacobian/Basic.lean)),
and let $K(x, y)$ be the function field of the plane (`Plane K`). If $H \in K(x, y)$
satisfies $Q \in K(P, H)$, then $H \in K(P, Q)$. In particular, no proper
intermediate extension of $K(P, Q)$ inside $K(x, y)$ is rational over $K(P)$.

## Package Layout

- [Statement.lean](Statement.lean) — defines the shared function-field abbreviations
  `Plane`, `inc`, and `ground` (in `TruthMines.JacobianIntermediate`) together with
  the canonical claim `Claim.no_rational_intermediate`.
- [Solution.lean](Solution.lean) — proof entry point exposing
  `no_rational_intermediate : Claim.no_rational_intermediate`.
- [Main.lean](Main.lean) — extends scalars to `AlgebraicClosure K`, invokes the
  algebraically closed result in [Complete.lean](Complete.lean), and descends
  membership back to $K$ via [Descend.lean](Descend.lean).

## Proof Structure

1. **Field setup and scalar change** ([Field.lean](Field.lean), [Change.lean](Change.lean),
   [Descend.lean](Descend.lean)):
   Frames a putative strictly larger simple extension over $K(P)$ (`Larger P Q x`),
   moves it to an algebraic closure, and descends `H ∈ K(P, Q)` from the cleared
   identity using a linear functional on a nonzero denominator coefficient.
2. **Degree lowering and pole exclusions** ([Lower.lean](Lower.lean),
   [Reduced.lean](Reduced.lean), [Closed.lean](Closed.lean),
   [OnePole.lean](OnePole.lean), [TwoPoles.lean](TwoPoles.lean),
   [Affine.lean](Affine.lean)):
   Reduces $\deg Q$ by base shears in $P$ and rules out the affine, single-pole,
   and two-pole cases over an algebraically closed field.

Uses the shared planar Jacobian algebra in [Core](../../Core/Algebra/Polynomial/PlanarJacobian/README.md)
and helper modules from [JacobianConsecutive](../JacobianConsecutive/README.md) and
[JacobianDoubleGap](../JacobianDoubleGap/README.md).

## Verification

```sh
lake build TruthMines.Results.JacobianIntermediate.Statement TruthMines.Results.JacobianIntermediate.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/JacobianIntermediate/*.lean
```
