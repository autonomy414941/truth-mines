# Higher-Rank Obstructions and Non-Weakening Reductions for Birch and Swinnerton-Dyer

This package (`TruthMines/BSDHigherRankBarriers/`) formalizes in pure-kernel Lean 4 (`0 sorry`,
`0 native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only) three structural
barriers and non-weakening reductions governing the open analytic rank `≥ 2` and Selmer corank
`≥ 2` regime of the Birch and Swinnerton-Dyer conjecture (`birch-swinnerton-dyer`):

## Modules

1. **`SymplecticSelmerBarrier.lean`**:
   - Proves on concrete primary symplectic Cassels-Tate groups `⨁_i (ℤ / p^{n_i} ℤ)²` (`n_i ≥ 1`,
     `p` prime) that the radical of the alternating pairing restricted to `p`-torsion coincides
     identically with `p · (Ш_nd[p²])` (`block_pTorsionRadical_iff_pMulP2Torsion`,
     `shaGroupInRadical_iff_pMulP2Torsion`).
   - Recovers the `s° ≤ 1` collapse of `[OA1, OA2]` and Colliot-Thelene and Skorobogatov
     (`arXiv:2612.02859v1`, Lemma 1.1 & Corollary 1.3) in `corank_at_most_one_collapses_sha`.
   - Proves `higher_rank_first_descent_indistinguishability`: for every prime `p` and every
     `s° ≥ 2`, `⌊s° / 2⌋ + 1` distinct Mordell-Weil ranks and arbitrarily large finite nondegenerate
     symplectic groups `#Ш_nd > M` (with explicit nonzero elements in `Ш_nd[p]°`) share identical
     first-descent invariants `(dim E(ℚ)[p], dim Sel_p, dim Sel_p°, s°)`; neither rational
     isogenies nor quadratic base-changes can move a rank-`≥ 2` curve into `s° ≤ 1`
     (`isogeny_and_quadratic_twist_escape_barrier`).

2. **`AnticyclotomicRankTwoBarriers.lean`**:
   - Rules out single-prime definite level-raising from an analytic-rank-`2` form `f/K`
     (`ε(f/K) = +1`) to a rank-`0` definite quaternion companion `g/K`: a single `K`-inert prime
     flips `ε(g/K) = -1` (odd analytic rank, `L(g/K, 1) = 0`), whereas a `K`-split prime cannot
     ramify in any quaternion algebra splitting `K`
     (`definite_single_prime_level_raising_obstruction`), contrasting with admissible inert **pairs**
     (`admissible_inert_pair_preserves_definite_regime`, Bertolini-Darmon 2005, Thm. 4.2).
   - Proves in any generalized-dihedral anticyclotomic Galois group (`τ² = 1`, `τ γ τ⁻¹ = γ⁻¹`) that
     every element `γ τ` in the `K`-inert Frobenius coset satisfies `(γ τ)² = 1`
     (`dihedral_anticyclotomic_coset_sq_eq_one`), forcing `Frob_{𝔩/K} = 1` and zero `modPLambda`
     contribution from constant inert factors (`inert_frobenius_factor_zero_modPLambda`), while
     split BDP Euler-factor congruences `Ḡ = Ē_ℓ * F̄` satisfy `modPLambda Ḡ = modPLambda Ē_ℓ +
     modPLambda F̄` (`split_euler_factor_monotone_modPLambda`).
   - Exhibits the `(rank E(ℚ) = 0, Ш(E/ℚ)[p^∞]_div ≅ (ℚ_p / ℤ_p)²)` model satisfying
     `corank Sel_{p^∞}(E/K) = 2`, Kato's bound `rank E(ℚ) ≤ 2`, `rank E^K(ℚ) = 0`,
     `#Ш(E^K)[p^∞] < ∞`, and even divisible-`Ш` corank (`corank_two_kato_bound_allows_rank_zero_divisible_sha`),
     together with the strict non-weakening equivalence
     `rank E(ℚ) = 2 ↔ divShaPairsQ = 0 ↔ 1 ≤ rank E(ℚ)` (`rank_two_at_corank_two_iff_positive_rank`).

3. **`CMSesquilinearHeightReduction.lean`**:
   - Proves `det(G_sesq) = (-1)^{|minusSet|} · det(G_bil)` across any conjugation eigenbasis
     (`sesquilinearGram_det_eq_neg_one_pow_mul_bilinearGram_det`), yielding an exact `-1` sign flip
     for odd minus-eigenspace rank (`sesquilinearGram_det_eq_neg_bilinearGram_det_of_odd_minus`),
     together with the mod-`25` verification refuting the literal bilinear reading on
     `(E_{56} : y² = x³ - 56x, ℚ(√-31), p = 5)` (`calonge_e56_mod25_refutes_bilinear_agboola_castella`,
     `arXiv:2611.09192v1`, §8.7).
   - Proves the strict non-weakening equivalence between the sesquilinear Agboola-Castella BDP
     formula `Ξ² = q_p · s_F` and regulator equality `q_p = q_∞` under `Ξ² = q_∞ · s_F` and
     `s_F ≠ 0` (`sesquilinear_agboola_castella_iff_regulator_equality`, `arXiv:2611.09192v1`,
     Theorem 7.4), alongside the `2 × 2` nonzero-entry `p`-adic logarithm degeneracy barrier
     (`rank_two_padic_log_all_entries_nonzero_yet_singular`, `§9.1`).

4. **`Questions.lean`**:
   - Registers the frontier statements and proofs for `#frontier`.
