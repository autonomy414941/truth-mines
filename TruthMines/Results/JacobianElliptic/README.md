# Reduced degrees of a Keller pair with an elliptic generic fiber

Let $P, Q \in K[x, y]$ be a plane Keller pair over a field $K$ of characteristic
zero (`IsPlanarKellerPair P Q` from
[Core planar Jacobian vocabulary](../../Core/Algebra/Polynomial/PlanarJacobian/Basic.lean)),
and suppose $K(x, y)$ over $K(P)$ (`ground P` from
[JacobianIntermediate/Statement.lean](../JacobianIntermediate/Statement.lean))
is presented by a nonsingular Weierstrass cubic
$y^2 = x^3 + ax + b$ with $a, b \in K(P)$, $4a^3 + 27b^2 \ne 0$, and
$K(P, x, y) = K(x, y)$.

Then there exists a polynomial $B \in K[T]$ (with $B = 0$ whenever
$\deg P \nmid \deg Q$) such that $\deg(Q - B(P)) \le \deg Q$ and, writing
$\deg P = gm$ and $\deg(Q - B(P)) = gn$ with $g > 0$ and $\gcd(m, n) = 1$,
we have $m \in \{2, 3\}$ and there exists $k > 0$ with $1 + km \mid n$.

## Package Layout

- [Statement.lean](Statement.lean) — canonical specification defining `Claim.reduced_degree`.
- [Solution.lean](Solution.lean) — proof entry point exposing `reduced_degree : Claim.reduced_degree`.
- [Main.lean](Main.lean) — passes to `AlgebraicClosure K`, lowers the mate by a
  polynomial in $P$ when $\deg P \mid \deg Q$, extracts coprime reduced degrees,
  and applies the algebraically closed restriction in [Closed.lean](Closed.lean).

## Proof Structure

1. **Weierstrass presentation and scalar extension** ([Model.lean](Model.lean),
   [Change.lean](Change.lean), [Scaling.lean](Scaling.lean),
   [Smooth.lean](Smooth.lean), [Translate.lean](Translate.lean)):
   Tracks the generating cubic, nonsingularity, and weights trivial on $K(P)$
   under coordinate changes and scalar extension.
2. **Mate reduction and coprime degrees** ([Shear.lean](Shear.lean),
   [Closed.lean](Closed.lean)):
   Excludes linear $P$ over an algebraic closure, lowers $Q$ by a polynomial in
   $P$ using `reduced_mate`, and cancels the degree gcd.
3. **Contact restriction** ([Contact.lean](Contact.lean), [Small.lean](Small.lean),
   [Arithmetic.lean](Arithmetic.lean), [Size.lean](Size.lean)):
   Derives the contact inequality bounding the reduced first degree to $2$ or $3$
   and forcing a nontrivial divisor of $n$ congruent to $1$ modulo $m$.

Uses helper modules from [JacobianConsecutive](../JacobianConsecutive/README.md)
and [JacobianIntermediate](../JacobianIntermediate/README.md).

## Verification

```sh
lake build TruthMines.Results.JacobianElliptic.Statement TruthMines.Results.JacobianElliptic.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/JacobianElliptic/*.lean
```
