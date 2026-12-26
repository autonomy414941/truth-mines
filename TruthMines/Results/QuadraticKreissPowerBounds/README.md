# The sharp quadratic Kreiss power bound

This directory formalizes
[`experiments/quadratic-kreiss-power-bounds`](../../experiments/quadratic-kreiss-power-bounds/README.md)
in Lean 4 over Mathlib's `ContinuousLinearMap`, `resolvent`, `resolventSet`, `spectrum`,
`EuclideanSpace ℂ (Fin 2)`, `InnerProductSpace`, and `Polynomial.aeval`.

For a bounded complex linear operator $A$, let $M(A) = \sup_{k \ge 0} \|A^k\|$ and let
$$\mathcal K(A) = \sup_{|z| > 1} (|z| - 1)\|(zI - A)^{-1}\|$$
(with $\mathcal K(A) = \infty$ if $\sigma(A)$ meets $\{|z| > 1\}$). We prove the exact
fixed-$K$ two-dimensional Euclidean envelope
$$P_2(2, K) = 2\bigl(K + \sqrt{K^2 - 1}\bigr) \qquad (1 \le K < \infty),$$
attained at $k = 1$ by the square-zero matrix $J_{P_2(2, K)}$, the exact Euclidean Kreiss
multiplier $C_2(2) = 4$ (strictly unattained for every finite-Kreiss-constant operator), the
same sharp fixed-$K$ bound for quadratic operators in arbitrary Hilbert dimension, and the
arbitrary induced-norm quadratic bound $4 \le C(2) \le \frac{128599}{25920} < 5 < 2e$.

## Results

All Hilbert-space and Banach-space theorems in `FirstPower.lean` and `Main.lean` hold
universe-polymorphically over `Type u`:

- **Exact fixed-$K$ Euclidean envelope** (`norm_pow_le_sharpKreissBound_dim2`,
  `euclideanFixedKEnvelope_eq`): for every $1 \le K$,
  `euclideanFixedKEnvelope K = ENNReal.ofReal (sharpKreissBound K)`, attained at $k = 1$ by
  `squareZeroOp (sharpKreissBound K)` with exact Kreiss constant
  `kreissConstant_squareZeroOp_eq`.
- **Sharp Euclidean Kreiss multiplier** (`powerSup_div_kreissConstant_lt_four`,
  `euclideanKreissMultiplier_eq_four`): `powerSup A / kreissConstant A < 4` for every
  finite-Kreiss-constant operator on `EuclideanSpace ℂ (Fin 2)`, and
  `euclideanKreissMultiplier = 4`.
- **All-dimension first-power bounds** (`norm_le_sharpKreissBound_of_hilbert`,
  `norm_le_four_mul_of_banach`): on any complex Hilbert space $\|A\| \le 2(K + \sqrt{K^2 - 1})$,
  and on any complex Banach space $\|A\| \le 4K$.
- **Arbitrary-dimension Hilbert quadratic theorem**
  (`norm_pow_le_sharpKreissBound_hilbert_quadratic`): if $A$ is annihilated by a nonzero polynomial
  of degree at most $2$ and satisfies `IsKreissBounded A K` ($1 \le K$), then
  $\|A^k\| \le 2(K + \sqrt{K^2 - 1})$ for every $k \in \mathbb N$.
- **Arbitrary-dimension Banach quadratic theorem and 2D induced-norm corollary**
  (`norm_pow_le_banach_quadratic`, `powerSup_div_kreissConstant_le_arbitrary_norm_dim2`): for any
  quadratic operator on a complex Banach space with `IsKreissBounded A K` ($1 \le K$),
  $\|A^k\| \le \frac{128599}{25920} K < 5K$, hence $M(A)/\mathcal K(A) \le \frac{128599}{25920} < 5 < 2e$
  on every two-dimensional complex normed space.

`Statement.lean` declares these results as transparent `Claim.*` propositions (universe-polymorphic
over `Type u` for the Hilbert and Banach theorems), and `Solution.lean` proves them in exact 1-to-1
correspondence.

## Proof structure

1. **Shared resolvent toolkit** (`TruthMines/Core/OperatorTheory/Resolvent.lean`):
   isometric conjugation invariance of norms, powers, and resolvents; finite-dimensional
   invariant-subspace restriction of resolvents; scalar resolvent scaling; analyticity and
   zero-derivative of $w \mapsto (1 - wA)^{-1}$; and eigenvector spectral inclusion.
2. **All-dimension first-power bounds** (`FirstPower.lean`):
   for Hilbert spaces, the operator Möbius transform $G(w) = (F(w) - tI)(I - tF(w))^{-1}$ of
   $F(w) = t(I - rwA)^{-1}$ is contractive on the unit disk via the direct norm-squared identity
   $\|y - t F y\|^2 - \|F y - t y\|^2 = (1 - t^2)(\|y\|^2 - \|F y\|^2)$, and Schwarz's lemma at
   $w = 0$ yields $tr\|A\| \le 1 - t^2$. For Banach spaces, the Cauchy integral formula for the
   first derivative of $w \mapsto (1 - (w/2)A)^{-1}$ on $|w| = 1$ yields $\|A\| \le 4K$.
3. **2D upper-triangular operators & square-zero extremizers** (`Triangular2x2.lean`):
   explicit `upperTriOp u v w` algebra, powers via `dividedDiff`, explicit resolvent, exact
   Euclidean operator-norm characterization Eq. (1) via a sum-of-squares identity, explicit
   unitary Schur triangularization ordered with $|c| \le |a|$, and exact `powerSup` and
   `kreissConstant` for `squareZeroOp b`.
4. **Scalar inequalities** (`ScalarBounds.lean`):
   radial resolvent parameter optimizations (Euclidean and Banach), divided-difference crossover
   at $D = 2\rho/k$, binomial inequality $\rho^k \le (1 + u/2)^{-2}$ for $k \ge 2$, affine
   endpoint inequalities in $\ell = \sqrt{1 - K^{-2}}$ via polynomial factorizations, and the
   rational envelope $\frac{128599}{25920} < 5 < 2e$.
5. **Main synthesis** (`Main.lean`):
   combines radial resolvent evaluation, divided-difference crossover, scalar envelopes, and
   $\eta \uparrow 1$ scaling for 2D Euclidean operators; lifts to arbitrary Hilbert dimension via
   invariant 2D cyclic subspaces with an explicit orthonormal basis; and proves the Banach
   quadratic theorem directly via $A - cI = (z - a)(z - c)(zI - A)^{-1} - (z - a)I$ and
   $A^k = c^k I + q_k(A - cI)$.

## Files

- `TruthMines/Core/OperatorTheory/Resolvent.lean`: shared operator resolvent, conjugation, invariant-subspace
  restriction, and analytic inverse lemmas.
- `Defs.lean`: `IsKreissBounded`, `kreissConstant`, `powerSup`, `sharpKreissBound`,
  `IsAnnihilatedByQuadratic`, `euclideanFixedKEnvelope`, `euclideanKreissMultiplier`,
  `dividedDiff`, and basic structural properties.
- `ScalarBounds.lean`: real algebraic radial, crossover, binomial, and endpoint inequalities.
- `FirstPower.lean`: all-dimension Hilbert (`sharpKreissBound K`) and Banach (`4 * K`)
  first-power bounds.
- `Triangular2x2.lean`: `upperTriOp`, `squareZeroOp`, exact $2 \times 2$ Euclidean operator norm
  (Eq. (1)), explicit $2 \times 2$ unitary Schur form, and exact extremizer constants.
- `Main.lean`: main 2D Euclidean, arbitrary-dimension Hilbert quadratic, and arbitrary-dimension
  Banach quadratic theorems.
- `Statement.lean` and `Solution.lean`: `#frontier` declarations.

## Verification

From the repository root:

```bash
lake build TruthMines.Core.OperatorTheory.Resolvent TruthMines.Results.QuadraticKreissPowerBounds.Questions
python3 tools/verify_lean.py --compiled --jobs 2 --timeout 900 --json TruthMines/Core/OperatorTheory/Resolvent.lean TruthMines/Results/QuadraticKreissPowerBounds/*.lean
```

The proofs use no `sorry` and no `native_decide`, and depend only on the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`.
