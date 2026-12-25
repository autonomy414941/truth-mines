# Improved Dyadic Quartic Artin Bound $v_4(2) \le 2653$

Every homogeneous quartic polynomial $F \in \mathbb{Q}_2[x_1, \dots, x_n]$ in $n > 2653$ variables over the $2$-adic rationals $\mathbb{Q}_2$ admits a nontrivial zero $x \ne 0$. This establishes
$$v_4(2) \le 2653,$$
improving Jan H. Dumke's standing bound $v_4(2) \le 3191$ ([Dumke 2014](https://arxiv.org/abs/1405.7064), Theorem 1; improving [Heath-Brown 2010](https://doi.org/10.1112/plms/pdp043), Theorem 3) by **$538$ variables**. (For odd primes $p \ge 3$, Heath-Brown 2010 Theorem 2 gives $v_4(p) \le 312$, while [Terjanian 1980](https://doi.org/10.1515/crll.1980.313.217) gives the lower bound $v_4(2) \ge 20$.)

## Main Formally Verified Result

* **`dyadic_quartic_artin_bound`** ([`Statement.lean`](Statement.lean) / [`Solution.lean`](Solution.lean), proof in [`DyadicQuarticBound.lean`](DyadicQuarticBound.lean)):
  ```lean
  theorem dyadic_quartic_artin_bound {n : ℕ} (hn : 2653 < n)
      (F : MvPolynomial (Fin n) ℚ_[2]) (hF : F.IsHomogeneous 4) :
      ∃ x : Fin n → ℚ_[2], x ≠ 0 ∧ MvPolynomial.eval x F = 0
  ```
  The proof is completely unconditional and self-contained on standard Mathlib `MvPolynomial (Fin n) ℚ_[2]`, with zero auxiliary assumptions on multi-quadratic systems.

## Quantitative Comparison with Dumke (2014)

In [Dumke (2014)](https://arxiv.org/abs/1405.7064), Lemma 5 reduces dyadic quartic forms to
$$v_4(2) \le \max\{V(4, 10, 20; 2),\; V(3, 18, 56; 2)\}.$$
Applying Dumke's Lemma 6 ($V(r_3, r_2, r_1; 2) \le V(r_3 - 1, 3 r_3 + r_2, 3 r_3 + 3 r_2 + r_1; 2)$) down to $r_3 = 1$, Zahid's single-cubic elimination Lemma 2 ($V(1, r_2, r_1; 2) \le V(0, r_2, 9 + 6 r_2 + r_1; 2)$), and Heath-Brown's quadratic bound Lemma 1 ($V(0, r, 0; 2) \le 2r^2 - 14$ for odd $r \ge 7$) yields:
* $V(4, 10, 20; 2) \to V(3, 22, 62; 2) \to V(2, 31, 137; 2) \to V(1, 37, 236; 2) \to V(0, 37, 467; 2) = 2724 + 467 = 3191$,
* $V(3, 18, 56; 2) \to V(2, 27, 119; 2) \to V(1, 33, 206; 2) \to V(0, 33, 413; 2) = 2164 + 413 = 2577$.

Thus Dumke's bound is bottlenecked at $3191$ by the $4$-cubic branch $V(4, 10, 20; 2)$, which enters both to extract a base triple of distinct levels $(0, 1, 2)$ and to eliminate a 4-tuple of levels $(0, 1, 2, 3)$ via a 5th completely orthogonal vector (Dumke Equation (3)).

Our proof eliminates $r_3 = 4$ entirely, capping cubic constraints at $r_3 = 3$ across every branch:
1. **Stage 1 (`exists_base_triple_012`)**: extracts a base triple of levels $(0, 1, 2)$ using at most $4$ completely orthogonal vectors ($V(3, 6, 10; 2)$) together with a 5th *skew-orthogonal* vector at cost $V(3, 10, 20; 2)$ that retains its cross-cubic term and resolves the equal-level configurations $(0, 1, 1)$ and $(0, 0, 2, 2)$ via a fourth-power master prefix-pivot lemma (`master_prefix_pivot_zero`) and quadratic-Newton Hensel lifting (`dumke_hensel_lemma`).
2. **Stage 2A (`exists_tuple_0123_of_base012`)**: when no completely orthogonal vector of level $3$ exists above $(0, 1, 2)$, descends through maximal-level subspaces at cost $V(3, 18, 52; 2)$ (trimming $4$ redundant linear constraints from $V(3, 18, 56; 2)$). Using only the unconditional single-quadratic Hasse–Minkowski bound $V(0, 1, 0; 2) \le 4$ (`exists_dyadic_single_quad_zero`), $V(0, r, 0; 2) \le 2r(r + 1)$ evaluates $V(3, 18, 52; 2) \to V(1, 33, 202; 2) \to 2 \cdot 33 \cdot 34 + 409 = 2653$.
3. **Stage 2B (`false_of_tuple_0123`)**: when four completely orthogonal vectors of levels $(0, 1, 2, 3)$ exist, adjoins a minimal-level skew-orthogonal pair $(e_4, e_5)$ retaining the cross-cubics $(C_3(e_4), C_3(e_5), C_4(e_5))$ at cost $V(3, 15, 35; 2)$ (`dyadicCQLBound 3 15 35 = 2216 ≤ 2653`) and eliminates all $10$ level pairs $0 \le l_4 \le l_5 \le 3$.

## Architecture

| Module | Contents |
| --- | --- |
| [`QuadraticSystemInduction.lean`](QuadraticSystemInduction.lean) | Characteristic-free `PolarizedQuadForm`, totally isotropic subspace induction, and `quadraticSystemBound_of_single` ($V(0, r, 0) \le 2r(r + 1)$ from $V(0, 1, 0) \le 4$) |
| [`PadicHenselNewton.lean`](PadicHenselNewton.lean) | Quadratic-Newton boundary Hensel lemma `dumke_hensel_lemma` over $\mathbb{Z}_p$ and dyadic fourth-power criterion `exists_pow_four_eq_of_norm_sub_one_le` |
| [`DyadicSingleQuadratic.lean`](DyadicSingleQuadratic.lean) | Unconditional proof of $V(0, 1, 0; 2) \le 4$ (`quadraticSystemBound_one_padic_two`) over $\mathbb{Q}_2$ and corollary `quadraticSystemBound_padic_two` |
| [`DyadicCubicElimination.lean`](DyadicCubicElimination.lean) | Trilinear cubic forms, Dumke Lemma 6 (`cubicQuadLinBound_step_padic_two`), Zahid single-cubic elimination (`cubicQuadLinBound_one_padic_two`), `dyadicCQLBound`, and `exists_quadrilinear_of_isHomogeneous_four` |
| [`DyadicQuarticBound.lean`](DyadicQuarticBound.lean) | Symmetrized quartic shift algebra, `master_prefix_pivot_zero`, Stage 1 (`exists_base_triple_012`), Stage 2A (`exists_tuple_0123_of_base012`), Stage 2B (`false_of_tuple_0123`), and `dyadic_quartic_artin_bound` |
| [`Statement.lean`](Statement.lean) | Closed claim specification `Claim.dyadic_quartic_artin_bound` |
| [`Solution.lean`](Solution.lean) | Public theorem `dyadic_quartic_artin_bound : Claim.dyadic_quartic_artin_bound` |
