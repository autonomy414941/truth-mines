# Rota's Basis Conjecture (`TruthMines.RotasBasisConjecture`)

Pure-kernel Lean 4 formalization of new matroidal, algebraic, and modular determinant results on
**Rota's Basis Conjecture** (Rota 1989; Huang–Rota 1994).

## Main Results

1. **Rank-3 Local `2 × 2` Splice and All-Length Circulant Rectangular Rota Decomposition**
   (`Rank3Splice.lean`):
   - `rank3_symmetric_exchange`, `chan_rank3_rotas_basis`: pure-kernel verified proof of Chan's
     (1995) rank-3 matroid Rota's Basis Conjecture for arbitrary `Matroid α`.
   - `rank3_2x2_splice`, `circulant_rank3_rectangular_rota`: proves `HasCirculantBandDecomposition M 3 n`
     for every matroid `M` and every cyclic length `n + 1` via a pure-kernel verified `2 × 2`
     inductive splice certificate.
2. **Common-Flag Rota's Basis Theorem Beyond the Rank-Increment-2 Barrier**
   (`CommonFlagCirculantBands.lean`):
   - `minor_quotient_isBase_iff`, `isBase_iUnion_of_quotient_bases`: exact minor-quotient basis
     splitting and multi-step flag gluing for arbitrary `Matroid α`.
   - `common_flag_rank_increment_le3_rotas_basis`: proves Rota's Basis Conjecture for every
     common-flag matroid whose successive minor quotients `(M ↾ F_{s+1}) ／ F_s` have rank
     increments `r_s ∈ {1, 2, 3}`, advancing past Ercan's (Dec 2026, `arXiv:2612.11136v1`,
     Theorem 28) increment-`≤ 2` bound and covering odd-rank flag decompositions including
     `rank5_flag_3_2_rotas_basis` (`5 = 3 + 2`) and `rank9_flag_3_3_3_rotas_basis` (`9 = 3 + 3 + 3`).
3. **Odd-Dimension Determinant-Product Annihilator, Rank-3 Characteristic-3 Dichotomy, and
   Unconstrained-Last-Basis Hyperplane-Coatom Zappa Identity**
   (`HyperplaneCoatomZappa.lean`, `Rank5HyperplaneAndChar3.lean`):
   - `odd_dim_alternating_coset_annihilator`: for every odd dimension `2m + 1 ≥ 3` and every
     commutative ring `R`, any identity `weightedColDetSum w B = κ * ∏ i, (B i).det` forces
     `(((2m + 1)! / 2) ^ (2m + 1) : R) * κ = 0`.
   - `rank3_char3_colDet_quotient_identity`, `rank3_det_prod_in_colDet_span_iff_char3`,
     `linear_rotas_basis_rank3_of_char3`: explicit 24-term weight and 216-monomial quotient
     polynomial proving that over a field `F`, `∏_{i=0}^2 det(B_i)` lies in the span of
     column-transversal determinant products if and only if `ringChar F = 3`.
   - `hyperplane_coatom_zappa_identity`, `zat5_eq_neg_576`,
     `rank5_hyperplane_coatom_unconstrained_5th_basis`,
     `rank5_hyperplane_coatom_vanishes_of_char2_or_char3`: proves the general hyperplane-coatom
     determinant identity with an **unconstrained** `(m + 1)`-st matrix `B_m`, certifies
     `ZAT(5) = -576 = -2^6 · 3^2 ≠ 0` in the pure kernel, and establishes rank-5 Linear Rota's
     Basis Conjecture over every field of characteristic `∉ {2, 3}` when `4` bases share a
     `4`-dimensional hyperplane intersection and the `5`-th basis is arbitrary (while
     vanishing identically in characteristics `2` and `3`).
4. **Open Frontier** (`Questions.lean`):
   Registers `GeneralMatroidRotasBasisConjecture`, `Rank5LinearRotasBasisConjecture`, and
   `CirculantRank4BandConjecture`.
