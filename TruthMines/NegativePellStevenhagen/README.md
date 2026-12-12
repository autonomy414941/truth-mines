# Negative Pell Equation and Stevenhagen's Density Conjecture

Pure-kernel Lean 4 formalization (`TruthMines.NegativePellStevenhagen`) of the arithmetic obstructions, Rédei matrix `4`-rank theory, symmetric binary matrix full-rank density, and Stevenhagen's constant for the negative Pell equation $x^2 - d y^2 = -1$.

## Verified Modules

- `PellNormAndParityCore.lean`:
  - Multiplicativity of the Pell norm `pellNorm d (x, y) = x^2 - d * y^2` and odd/even power closure (`pellNorm_odd_pow_of_neg_one`, `pellNorm_even_pow_of_neg_one`).
  - Unconditional modular obstructions: `d ≡ 3 [MOD 4]`, `4 ∣ d`, and any prime `p ≡ 3 [MOD 4]` dividing `d`.
  - Infinite solvable family `d = m^2 + 1` (`hasNegativePellSolution_succ_sq`), concrete solutions (`2, 5, 10, 13, 17, 29`), and an infinite-descent proof that `d = 34 = 2 * 17` has no negative Pell solution (`not_hasNegativePellSolution_thirty_four`).
  - Exact square-class fundamental-unit criterion (`pell_square_class_iff`) and index-three order norm invariance (`neg_one_norm_cube_iff`).
- `RedeiMatrixAndFourRankObstruction.lean`:
  - `RedeiMatrix n` over `𝔽₂ = ZMod 2` (symmetric with zero row sums), all-ones kernel vector (`mulVec_allOnes`, `vecMul_allOnes`), zero trace (`trace_eq_zero`), and `rank ≤ n - 1` (`rank_le_pred`).
  - Complete `4`-rank classification of `2 × 2` (`redeiTwoByTwo_fourRank_one`, `redeiTwoByTwo_fourRank_zero`) and `3 × 3` Rédei matrices (`redeiThreeByThree_fourRank_eq_zero_iff`: `4/8 = 1/2` with `r_4 = 0`).
  - Abstract narrow-vs-wide `2`-group parity theorem (`fourRank_zero_forces_trivial_obstruction`, `nontrivial_obstruction_forces_order_four_element`).
- `SymmetricBinaryMatrixDensity.lean`:
  - MacWilliams / Carlitz–Hodges full-rank ratio `symInvertibleRatio n` for symmetric `n × n` matrices over `𝔽₂`, with exact small-dimension counts (`symTwo_invertible_count = 4/8`, `symThree_invertible_count = 28/64`).
  - Exact finite Euler odd-distinct partition identity (`euler_odd_distinct_finite_identity`) linking `∏_{j=1}^{2M} (1 + q^j)⁻¹` and `∏_{m=0}^{M-1} (1 - q^{2m+1})`.
  - Weierstrass product tail bound (`oddMinusPartial_sandwich`), rigorous rational sandwich `58057/100000 < stevenhagenPartial (9 + k) < 58058/100000` (`stevenhagenPartial_bounds`), and strict separation hierarchy (`density_threshold_hierarchy`) across `α_FK`, Fouvry–Klüners (`5/4 · α_FK`), Chan–Koymans–Milovic–Pagano (`> 0.538`), and Stevenhagen (`1 - α_FK`).
- `Questions.lean`:
  - Formalized frontier statements: `StevenhagenNegativePellDensity` (established asymptotically by Koymans–Pagano 2022), `NegativePellPowerSavingError` (open effective power-saving error term), and `NegativePellThinTwoPrimeDensity` (open thin two-prime quadratic-residue family density), plus `stevenhagenLimit_bounds`.
