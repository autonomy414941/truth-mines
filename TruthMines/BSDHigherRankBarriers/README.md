# Higher-Rank Obstructions, Inert Divisible-Sha Parity, Bertolini-Darmon Reciprocity, and Two-Variable `p`-adic Height Reductions for Birch and Swinnerton-Dyer

This package (`TruthMines/BSDHigherRankBarriers/`) formalizes in pure-kernel Lean 4 (`0 sorry`,
`0 native_decide`, zero `set_option` resource overrides, standard axioms
`{propext, Classical.choice, Quot.sound}` only) seven modules governing the open analytic rank
`≥ 2` and Selmer corank `≥ 2` regime of the Birch and Swinnerton-Dyer conjecture
(`birch-swinnerton-dyer`):

## Modules

1. **`EndomorphismDivisibleShaParity.lean`**:
   - Because the Cassels-Tate pairing vanishes identically on `Ш(E)[p^∞]_div`
     (Colliot-Thelene and Skorobogatov, `arXiv:2612.02859v1`, Lemma 1.1; `arXiv:2610.09370v1`,
     Remark 4.2), its alternating structure on `Ш_nd` does not make `corank_{ℤ_p} Ш[p^∞]_div` even
     on an arbitrary curve.
   - Directly over Mathlib's `p`-adic field `ℚ_[p]`, proves `even_dim_of_matrix_sq_eq_nonsquare_scalar`
     and the norm-residue lift `padic_intCast_nonsquare_of_zmod_nonsquare`, establishing
     unconditional evenness `Even (corank_{ℤ_p} Ш[p^∞]_div)` — with all Weierstrass endomorphism
     and `p`-adic non-square hypotheses verified independently of rank `2` — for:
     - Gaussian CM curves `E_α : y² = x³ - α x` over `ℚ(i)` at every prime `p ≡ 3 (mod 4)`
       (`gaussianCM_weierstrass_endomorphism`, `gaussianCM_divisible_sha_even_corank_at_inert_prime`),
     - Eisenstein CM curves `A_β : y² = x³ + β` over `ℚ(√-3)` at every odd prime `p ≡ 2 (mod 3)`
       (`eisensteinCM_weierstrass_endomorphism`, `eisensteinCM_divisible_sha_even_corank_at_inert_prime`),
     - `ℚ`-rational RM abelian surfaces `A_f / ℚ` at inert primes (`rm_abelian_surface_divisible_sha_even_corank`),
     yielding the unconditional corank-`2` one-point collapse `mwRank = 2 ↔ divShaCorank = 0 ↔ 1 ≤ mwRank`
     (`inert_endomorphism_corank_two_one_point_collapse`).

2. **`SymplecticSelmerBarrier.lean`**:
   - Proves `block_pTorsionRadical_iff_pMulP2Torsion` and `shaGroupInRadical_iff_pMulP2Torsion`
     (`Ш_nd[p]° = p · (Ш_nd[p²])`) on concrete finite primary symplectic groups `⨁_i (ℤ / p^{n_i} ℤ)²`,
     keeping `divShaCorank : ℕ` unrestricted (`corank_at_most_one_without_finiteness`,
     `corank_at_most_one_allows_single_divisible_sha`, `corank_at_most_one_with_finite_sha`).
   - Proves the unified `higher_rank_first_descent_indistinguishability`: for every prime `p`,
     every `s° ≥ 2`, every threshold `M`, and **every** sub-maximal rank `s° - 2k` (`1 ≤ k ≤ s° / 2`),
     a single finite-`Ш` model simultaneously realizes `mwRank = s° - 2k`,
     `M < Fintype.card (SymplecticShaGroup p D.shaExponents)`, and nonzero `Ш_nd[p]°` with identical
     first-descent invariants `(t, dim Sel_p, dim Sel_p°, s°)`.
   - Proves `selmer_dim_two_even_divSha_complete_collapse`: combining `dim Sel_p ≤ 2` (`E[p] = 0`)
     with `Even divShaCorank` and `1 ≤ mwRank` collapses the entire `p`-primary `Ш` (`divShaCorank = 0`
     and `shaExponents = []`).

3. **`BertoliniDarmonReciprocityReduction.lean`**:
   - Over any commutative ring `R` (specializing to `R = ℤ / p^n ℤ`), formalizes two-prime local
     Tate duality across admissible inert prime pairs `(ℓ₁, ℓ₂)`, proving Poitou-Tate annihilation
     `Sel^{[ℓ₁, ℓ₂]}(V) = Sel_str(V)` (`poitou_tate_annihilates_doubly_transverse_selmer`) and
     constructing the explicit `R`-linear Selmer isomorphism `(R × R) ≃ₗ[R] Sel(V)`
     (`bertoliniDarmonSelmerLinearEquiv`) when `Sel^{[ℓ₁, ℓ₂]}(V) = ⊥` (Bertolini-Darmon 2005,
     Theorems 3.2, 4.1, and 4.2).

4. **`AnticyclotomicRankTwoBarriers.lean`**:
   - Proves single-prime definite level-raising impossibility vs. admissible inert pairs,
     generalized-dihedral `(γ τ)² = 1` inert Frobenius splitting, split BDP `modPLambda`
     monotonicity, and the unrestricted three-way `{(2, 0), (1, 1), (0, 2)}` corank-`2` ambiguity
     (`corank_two_kato_bound_three_way_ambiguity`, `rank_two_at_corank_two_of_even_divShaCorank`).

5. **`TwoVariablePadicHeightReduction.lean`**:
   - Proves `τ`-even cyclotomic block-diagonalization and `τ`-odd anticyclotomic self-eigenspace
     vanishing when `2 ∈ Rˣ`, universal rank-asymmetry vanishing `det [[0, A], [B, 0]] = 0` for all
     `r⁺ ≠ r⁻` (`offDiagonalBlockMatrix_det_eq_zero_of_ne`), polynomial divisibility
     `X^{r⁺ - r⁻} ∣ det(X • G_cyc + β • G_anti)` (`alpha_pow_dvd_two_variable_height_pencil_det`),
     the exact `(2, 1)` derived Rubin formula (`rank_two_one_two_variable_height_pencil_det`), the
     three-direction Katz quadratic pencil (`katz_three_direction_height_pencil_det`,
     `arXiv:2611.09192v1`, Theorem A), and Rubin's elliptic-unit zero-logarithm cyclotomic height
     identity (`rubin_elliptic_unit_zero_log_height_identity`, `Theorem B`).

6. **`CMSesquilinearHeightReduction.lean`**:
   - Proves `det(G_sesq) = (-1)^{|minusSet|} · det(G_bil)`, general incompatibility of literal
     bilinear BDP formulas with `q_p = q_∞` (`literal_bilinear_bdp_incompatible_with_regulator_equality`),
     strict equivalence `Ξ² = q_p s_F ↔ q_p = q_∞` (`arXiv:2611.09192v1`, Theorem 7.4), and `2 × 2`
     nonzero-entry `p`-adic logarithm determinant degeneracy (`§9.1`).

7. **`Questions.lean`**:
   - Registers the frontier statements and proofs for `#frontier`.
