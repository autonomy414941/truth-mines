# Optimal Two-Dimensional Arbitrary-Norm Kreiss Matrix Constant (`C(2) = 4`)

This directory formalizes an unconditional resolution of the optimal two-dimensional arbitrary-norm
Kreiss matrix constant problem originating from R. J. LeVeque and L. N. Trefethen (*BIT* 24, 1984,
584–591) and M. N. Spijker (*BIT* 31, 1991, 551–555):

$$C(2) = 4, \qquad C_{\|\cdot\|}(E) = 4 \quad \text{for every } 2\text{-dimensional complex normed space } (E, \|\cdot\|).$$

## Problem Background

For a bounded linear operator $A : E \to E$ on a complex normed space $(E, \|\cdot\|)$, let
$M(A) = \sup_{k \ge 0} \|A^k\|$ and let

$$\mathcal{K}(A) = \sup_{|z| > 1} (|z| - 1)\,\|(zI - A)^{-1}\|$$

be its Kreiss constant (with $\mathcal{K}(A) = \infty$ if $\sigma(A)$ meets $\{|z| > 1\}$). The
norm-specific Kreiss multiplier (`normKreissMultiplier E`) and the universal $d$-dimensional
arbitrary-norm Kreiss constant (`arbitraryNormKreissConstant d`) are defined as the suprema

$$C_{\|\cdot\|}(E) := \sup_{\mathcal{K}(A) < \infty} \frac{M(A)}{\mathcal{K}(A)}, \qquad
C(d) := \sup_{\dim_{\mathbb{C}} E = d} C_{\|\cdot\|}(E).$$

- **LeVeque and Trefethen (1984)** proved $C(d) \le 2 e d$ across arbitrary operator norms,
  exhibited $d \times d$ Jordan-shift families showing $\lim_{d \to \infty} C(d)/d \ge e$, and
  conjectured $C(d) \le e d$.
- **Spijker (1991)** proved $C(d) \le e d$ across all norms on $d$-dimensional spaces via his
  rational-curve arc-length theorem (`2e ≈ 5.436564` at $d = 2$), leaving the exact finite-$d$
  constants $C(d)$ open for $d \ge 2$.
- **`TruthMines.Results.QuadraticKreissPowerBounds`** determined the two-dimensional **Euclidean** ($\ell_2$)
  multiplier $C_2(2) = 4$ using Hilbert-space unitary Schur triangularization and Möbius–Schwarz
  contractivity, and established the arbitrary-norm bounds $4 \le C(2) \le \frac{128599}{25920} \approx 4.96138$.

## Main Results

All operator-norm and finite-dimensional theorems hold universe-polymorphically over `Type u` (and
are instantiated at `Type 0` in `Statement.lean` / `Solution.lean` as a closed `Prop`):

- **Sharp arbitrary-dimension Banach quadratic power bound** (`norm_pow_le_four_mul_banach_quadratic`):
  on any complete complex normed space $E$, every operator $A$ annihilated by a nonzero polynomial
  of degree at most $2$ and satisfying `IsKreissBounded A K` ($1 \le K$) obeys
  $$\|A^k\| \le 4 K \qquad \text{for all } k \in \mathbb{N}.$$
- **Norm-independent asymptotic nilpotent-shift lower bound**
  (`four_le_normKreissMultiplier_of_two_le_finrank`): on every complex normed space $E$ with
  $\dim_{\mathbb{C}} E \ge 2$, choosing a nonzero operator $N$ with $N^2 = 0$ and rescaling
  $A_b = b N$ gives $\|A_b^1\| = b\|N\|$ and $\mathcal{K}(A_b) \le \|I\| + \frac{b}{4}\|N\|$ (via
  $\sup_{r > 1} (r - 1) r^{-2} = \frac{1}{4}$), so $\lim_{b \to \infty} M(A_b)/\mathcal{K}(A_b) \ge 4$
  and therefore $4 \le C_{\|\cdot\|}(E)$ as a lower bound on the supremum.
- **Complete norm-independence in dimension `2`** (`normKreissMultiplier_eq_four_of_finrank_eq_two`):
  for every two-dimensional complex normed space $E$, the supremum satisfies
  $$C_{\|\cdot\|}(E) = 4.$$
- **Universal 2D arbitrary-norm constant and strict improvement over Spijker's `2e` bound**
  (`arbitraryNormKreissConstant_two`, `arbitraryNormKreissConstant_two_lt_spijker`):
  $$C(2) = 4 < 2e.$$

## Proof Mechanism

Applying the triangle inequality term-by-term to the Newton–Blaschke decomposition
$A^k = c^k I + q_k(A - cI)$ loses the relative complex phase between the identity term and the
resolvent integral, peaking above $4$ ($\approx 4.062$) near $k = 2$, $|a| = |c| = 3/4$,
$|a - c| = 1/2$.

`QuadraticSharpBanach.lean` keeps the scalar rational interpolant intact inside the contour
integral before taking the Banach operator norm:

1. **Analytic exterior regions**: For $k = 0$ and $k = 1$, $\|A^0\| \le 1 \le 4K$ and the
   all-dimension Banach first-power Cauchy bound $\|A^1\| \le 4K$ apply directly. For $k \ge 2$ and
   ordered roots $|c| \le |a| = \rho < 1$, scaling to $(u, v, d) = \frac{k}{\rho}(1 - \rho,\ \rho - |c|,\ |a - c|)$
   discharges the unbounded regions $u \ge 3$ and $d \ge 4$ analytically.
2. **Pure-kernel dyadic branch-and-bound on the compact core** (`QuadraticSharpBanachCert.lean`):
   On the remaining compact boxes $[0, 3] \times [0, 2] \times [0, 4]$ ($k = 2$, `quadStream2`,
   $3{,}317$ nodes) and $[0, 3] \times [0, 4] \times [0, 4]$ ($k \ge 3$, `quadStream3`, $4{,}803$
   nodes), phase-preserving Möbius–Poisson and Cauchy–Schwarz contour witnesses are verified in
   exact `Nat` arithmetic at scale $S = 2^{14} = 16{,}384$ by the Lean 4 kernel (`decide +kernel`).

## Files

- `Defs.lean`: `normKreissMultiplier` and `arbitraryNormKreissConstant`.
- `NilpotentLowerBounds.lean`: universal asymptotic lower bound `4 ≤ normKreissMultiplier E` for
  $\dim_{\mathbb{C}} E \ge 2$.
- `QuadraticSharpBanachCert.lean`: zero-import pure-`Nat` bit-stream certificates verified by
  `decide +kernel`.
- `QuadraticSharpBanach.lean`: soundness of the stream leaf inequalities, analytic exterior bounds
  ($u \ge 3$, $d \ge 4$), `norm_pow_le_four_mul_banach_quadratic`, and
  `normKreissMultiplier_eq_four_of_finrank_eq_two`.
- `Main.lean`: `arbitraryNormKreissConstant_two` and `arbitraryNormKreissConstant_two_lt_spijker`.
- `Statement.lean` / `Solution.lean`: `Claim.exactArbitraryNormQuadraticKreissConstant_proved` (`ExactArbitraryNormQuadraticKreissConstant`) and
  `exactArbitraryNormQuadraticKreissConstant_proved`.

## Verification

From the repository root:

```bash
lake build TruthMines.Results.ArbitraryNormQuadraticKreiss.Questions
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/ArbitraryNormQuadraticKreiss/*.lean
```

The proofs use no `sorry`, no `native_decide`, and no external certificate scripts, depending only
on the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`.
