# Determinant Degree of the Weak Lefschetz Matrix Family

This directory contains a complete, machine-checked Lean 4 formalization resolving Conjecture 3.7 (`\label{degree-conj}`) of Matthew Davidson Booth and Adela Vraciu, *A family of matrices detecting the weak Lefschetz property for monomial almost complete intersections in three variables* (`arXiv:2612.00554v1`).

## Problem Statement

For positive integers $K, a_3 \ge 1$ and $L$ satisfying the $(K, L)$-conditions
$$K + a_3 \le L \le 2K, \qquad \delta := L - K,$$
a characteristic-zero field $F$, and parity $\varepsilon \in \{0, 1\}$, Booth and Vraciu define a $2L \times 2L$ polynomial matrix $A^{(\varepsilon)}(t) \in M_{2L}(F[t])$ (Equations `left-side-entries` and `right-side-entries` in `arXiv:2612.00554v1`) whose determinant vanishing ($\det A^{(\varepsilon)}(t) = 0$) at integers $t \ge L$ with $t \equiv \varepsilon \pmod 2$ detects failure of the weak Lefschetz property for the corresponding monomial almost complete intersection in three variables.

Conjecture 3.7 (`\label{degree-conj}`) predicted that
$$\deg \det\bigl(A^{(\varepsilon)}(t)\bigr) = L^2 - a_3 \delta + \max\{0,\, \delta - K + 2 a_3 - 3\}.$$

## Main Results

All core claims in [`Statement.lean`](Statement.lean) (`Claim.*`) and [`Solution.lean`](Solution.lean) are proved universe-polymorphically over every characteristic-zero field `F : Type u`, every triple `(boundK, boundL, tailCount)` satisfying `1 ≤ boundK`, `1 ≤ tailCount`, `boundK + tailCount ≤ boundL ≤ 2 * boundK`, and every parity `parity : Bool`:

1. **Exact Universal Degree Formula** (`lefschetzMatrix_det_nonvanishing`, `lefschetzMatrix_det_natDegree`, `exactDetDegree_eq_sup`):
   $$\det\bigl(A^{(\varepsilon)}(t)\bigr) \neq 0, \qquad \deg \det\bigl(A^{(\varepsilon)}(t)\bigr) = \max_{0 \le k \le a_3} \Bigl(L^2 - a_3 \delta + k\bigl(L - 2K + 2a_3 - 3k\bigr)\Bigr).$$
   In particular, the degree is independent of the parity $\varepsilon$ and of the characteristic-zero field $F$.
2. **Exact Classification of Conjecture 3.7** (`boothVraciuConjecture_holds_iff`):
   Conjecture 3.7 holds if and only if
   $$L - 2K + 2a_3 \le 9.$$
   Whenever $L - 2K + 2a_3 \ge 10$, the shift $k \ge 2$ strictly beats the linear regime $k \in \{0, 1\}$ that Conjecture 3.7 captures.
3. **Smallest Counterexample and Quadratic Discrepancy** (`boothVraciuConjecture_counterexample_smallest`, `boothVraciuConjecture_quadratic_discrepancy`):
   - At $(K, L, a_3) = (5, 10, 5)$ (where $L - 2K + 2a_3 = 10$), the true determinant degree is $83$, while Conjecture 3.7 predicts $82$.
   - Along the diagonal family $(K, L, a_3) = (3m, 6m, 3m)$ ($m \ge 1$), the discrepancy between the true degree and the conjectured degree is identically $3(m - 1)^2$.

## Proof Architecture

- [`Statement.lean`](Statement.lean): Definitions of `polyChoose`, `lefschetzMatrix`, `gapDelta`, `linearSlope`, `quadTerm`, `optimalShift`, `exactDetDegree`, and `conjecturedDetDegree`, together with all headline `Claim.*` propositions.
- [`Defs.lean`](Defs.lean): Pascal recurrence, iterated forward-difference, and Vandermonde-shift identities on `polyChoose`.
- [`PascalReduction.lean`](PascalReduction.lean): Unimodular double Pascal reduction `leftPascalTransform * lefschetzMatrix * rightPascalTransform = reducedLefschetzMatrix` (both transforms are unit triangular with determinant `1`), reducing every entry to a single signed `polyChoose` or binomial constant with explicit degree `entryDegree` and leading coefficient `entryLeadCoeff`.
- [`FactorialToeplitz.lean`](FactorialToeplitz.lean): Closed-form evaluation `det_factorialToeplitz` of the `size × size` factorial-Toeplitz determinant via row factorial scaling and `Matrix.det_vandermonde`, together with `blockDetRat_lt_succ`, which proves the strict increase `blockDetRat shift < blockDetRat (shift + 1)` at every tie point `L - 2K + 2a_3 = 6 * shift + 3` by pairing the factorial ratio into `a_3 - 1 - 2 * shift` factors with common pair sum `L`.
- [`DegreeTheorem.lean`](DegreeTheorem.lean): General weighted polynomial-matrix determinant degree extractor coupled with `X ↦ X ^ scale` substitution (`scale = 8` in non-tie regimes, `scale = 1` at tie points) and the `QuadBlock` four-block decomposition. In non-tie regimes, explicit rational dual weights make the leading matrix block-diagonal with determinant `± blockDetRat shift ≠ 0`. At tie points `S = 6 * shift + 3`, splitting column `2L - a_3 + shift` by linearity decomposes the leading determinant into a lower block-triangular matrix at `shift` plus an upper block-triangular matrix at `shift + 1`, giving `± blockDetRat shift ± blockDetRat (shift + 1) ≠ 0`.
- [`Main.lean`](Main.lean): Proofs of the universe-polymorphic degree formula, classification, smallest counterexample, and quadratic discrepancy theorems.
- [`Solution.lean`](Solution.lean): Public theorem wrappers proving every `Claim.*` declaration in `Statement.lean` (`exactDetDegree_eq_sup`, `lefschetzMatrix_det_nonvanishing`, `lefschetzMatrix_det_natDegree`, `boothVraciuConjecture_holds_iff`, `boothVraciuConjecture_counterexample_smallest`, `boothVraciuConjecture_quadratic_discrepancy`, `boothVraciuDeterminantDegreeConjecture_refuted`, and `lefschetzMatrixExactDegreeAndClassification_proved`).
