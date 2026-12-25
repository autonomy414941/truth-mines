# Higher Mahler Measures: Universal Lower Bounds and Non-Reciprocal Separation

This package establishes an explicit lower bound $c_* > 0.252 > \pi^2 / 48$ on the $2$-higher
Mahler measure $m_2(P)$ of every non-monomial integer polynomial $P \in \mathbb{Z}[X]$ (together
with the even-moment bound $c_*^h \le m_{2h}(P)$ for all $h \ge 1$), improving the non-reciprocal
branch $(\pi^2 / 48)^h$ of Lalín and Sinha (*Ramanujan J.* 26, 2011, Theorem 4), and proves the
strict separation $m_2(X^2 - X - 1) < 309 / 1000 < 314 / 1000 < m_2(X^3 + X + 1)$.

## Main Results

- [`Statement.lean`](Statement.lean): defines `higherMahlerMeasure`, `intHigherMahlerMeasure`,
  `IsMonomialPoly`, `IsReciprocalPoly`, `realDilog`, `sStar`, `cStar`, and the `Claim.*`
  propositions.
- [`Solution.lean`](Solution.lean): proves `pi_sq_div_48_lt_cStar`,
  `cStar_add_sq_le_higherMahlerMeasure_two`, `cStar_le_higherMahlerMeasure_two`,
  `cStar_le_intHigherMahlerMeasure_two`, `pi_sq_div_48_lt_intHigherMahlerMeasure_two`,
  `cStar_pow_le_intHigherMahlerMeasure_even`, `not_isMonomialPoly_X_sq_sub_X_sub_one`,
  `not_isReciprocalPoly_X_sq_sub_X_sub_one`, `intHigherMahlerMeasure_two_X_sq_sub_X_sub_one`,
  `intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_rational`,
  `intHigherMahlerMeasure_two_X_cube_add_X_add_one_gt_rational`, and
  `intHigherMahlerMeasure_two_X_sq_sub_X_sub_one_lt_X_cube_add_X_add_one`.

## Proof Architecture

- [`Defs.lean`](Defs.lean): quadratic coercivity of the dilogarithm envelope and `π^2 / 48 < c_*`.
- [`OuterPolynomialRigidity.lean`](OuterPolynomialRigidity.lean),
  [`OuterBoundaryExclusion.lean`](OuterBoundaryExclusion.lean), and
  [`OuterDilogBound.lean`](OuterDilogBound.lean): variational minimization showing that the outer
  power-sum energy is minimized on pure binomial outer polynomials by `Li_2(ρ^2)`.
- [`CircleFourierVariance.lean`](CircleFourierVariance.lean): Parseval identity decomposing
  $m_2(p)$ into $(\log M(p))^2$ plus half the outer power-sum energy.
- [`NonReciprocalLowerBound.lean`](NonReciprocalLowerBound.lean): combines the Parseval and
  dilogarithm bounds for all non-monomial integer polynomials and evaluates $m_2(X^2 - X - 1)$
  versus $m_2(X^3 + X + 1)$.
