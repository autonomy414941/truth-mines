# Anisotropic Mod-8 Escape and Linnik–Watson Multi-Stage Reductions for Waring's Problem for Cubes

This package (`TruthMines.WaringAnisotropicLinnikWatson`) builds the third-stage arithmetic theory
on Waring's problem for six positive cubes (`G(3) ≤ 6`, Jacobi's 1851 conjecture), addressing
Legendre's `Q ≡ 7 (mod 8)` obstruction on equal-half-sum three-pair decompositions, the
single-stage least-residue scale overflow `(6 u - 1)^3 ≈ 216 u^3 > 12 u^3`, and the modulo-9
obstruction on unshifted multiple-of-3 pair-center divisor telescopes.

## Main Machine-Checked Results

1. **Unequal-Weight (Anisotropic) Mod-8 Escape and `p`-Adic Hensel Relocation
   (`AnisotropicModEightEscape.lean`)**:
   * **Weighted three-pair identity (`six_cubes_of_weighted_ternary_quadratic`)**: pairing half-sums
     `(c₁ u ± v₁)`, `(c₂ u ± v₂)`, `(c₃ u ± v₃)` induces `c₁ v₁^2 + c₂ v₂^2 + c₃ v₃^2` (cf.
     Brady 2016, `arXiv:1509.04316`, p. 2, for the seven-summand odd-cubic analogue).
   * **`⟨1, 1, 2⟩` dichotomy**: `mod_eight_surjective_one_one_two` proves surjectivity onto all 8
     residue classes modulo `8` (including `7 ≡ 1^2 + 2^2 + 2 · 1^2 (mod 8)`), while
     `not_one_one_two_mod_sixteen_eq_fourteen` proves a deeper `2`-adic obstruction at `14 (mod 16)`.
   * **`⟨1, 1, 3⟩` complete `2^k`-universality vs. `p = 3` relocation**: elementary `2`-adic Hensel
     lifting (`exists_weighted_odd_sq_mod_two_pow`) proves `mod_two_pow_surjective_one_one_three`
     across **all** powers `2^k`, while `not_one_one_three_mod_nine_eq_six` shows finite-place
     anisotropy relocates to `p = 3` (`Q ≡ 6 (mod 9)`).
   * **`6 u`-compatible `⟨1, 3, 5⟩` simultaneous `2^a · 3^b`-universality and `5^c` genus cover**:
     because `1^3 + 3^3 + 5^3 = 153 = 3 × 51`, `six_cubes_of_one_three_five_band` acts directly on
     pure multiples of `6 u` in `[306 u^3, 312 u^3]` with automatic positivity (`v_i ≤ c_i u`),
     `mod_two_pow_mul_three_pow_surjective_one_three_five` proves simultaneous surjectivity modulo
     `2^a * 3^b` for all `a, b : ℕ`, `not_one_three_five_mod_twentyfive` exhibits the
     Hilbert-reciprocity obstruction at `10, 15 (mod 25)`, and `mod_five_pow_surjective_one_one_one`
     proves complementary `5^c` surjectivity for `⟨1, 1, 1⟩`.

2. **Linnik–Watson Multi-Stage Scale Escape, Mod-9 Obstruction, and Varied-Pair-Center All-9-Residues
   Divisor Coverage (`LinnikWatsonMultiStageReduction.lean`, `Questions.lean`)**:
   * **Stage-1 micro-prime scale escape (`linnik_watson_micro_prime_scale_escape`)**: decoupling the
     cube-surjective prime `p > 3` (`p ≡ 2 (mod 3)`) from `u = p · w` (`w ≥ 6`) yields `r < 6 p`
     with `6 p ∣ (N - r^3)` **and** `r^3 < (p w)^3 = u^3`, strictly reversing `(6 u - 1)^3 > 12 u^3`.
   * **Mod-`2^a · 3^b`-free `⟨1, 3, 5⟩` seven-cube divisor telescope
     (`linnik_watson_one_three_five_seven_cubes`)**: reduces `N - z^3 ∈ [306 u^3, 312 u^3]` with
     `6 u ∣ (N - z^3)` to seven nonnegative cubes with zero `2`-adic or `3`-adic local obstructions.
   * **Mod-9 obstruction on unshifted multiple-of-3 pair centers
     (`multiple_of_three_center_two_stage_mod_nine_obstruction` &
     `two_cube_family_mod_nine_eq_two_refutes_multiple_of_three_center`)**: taking `u = 3 p w` and
     `z = 6 p k` forces `18 p w ∣ (N - r^3 - (6 p k)^3)` and hence `N % 9 ∈ {0, 1, 8}`, failing on
     every `N_t = (9 t + 1)^3 + 1 ≡ 2 (mod 9)`.
   * **Varied-pair-center six-cube divisor reduction and all-nine-residues divisor coverage
     (`linnik_watson_varied_center_six_cubes_two_squares`,
     `varied_center_all_nine_residues_divisor_coverage`, and
     `varied_center_all_nine_classes_infinite_six_cube_witnesses`)**: varying the pair center to
     `u = p · w` coprime to `3` along `z = s + 6 p k` (`s < 3`) yields exact divisibility
     `6 p w ∣ (N - r^3 - (s + 6 p k)^3 - 4 (p w)^3)` (registered as open frontier question
     `LinnikWatsonVariedCenterSixCubesDivisorConjecture` implying `WaringSixCubesConjecture`),
     supplies explicit micro-scale (`r^3 < (p w)^3`) and progression (`k < w`) divisor witnesses
     `w ∣ ((N - r^3 - (s + 6 p k)^3) / (2 p))` for **every** `N ≥ 221 (p w)^3` across **all nine
     residue classes modulo `9`**, and exhibits arbitrarily large full six-cube divisor + size-band
     + two-square witnesses in all nine residue classes modulo `9` (including all six previously
     untreated classes `{2, 3, 4, 5, 6, 7}`).

## References

* Yu. V. Linnik, *On the representation of large numbers as sums of seven cubes*, Mat. Sb. 12(54)
  (1943), 218–224 (`https://www.mathnet.ru/eng/sm6156`).
* G. L. Watson, *A proof of the seven cube theorem*, J. London Math. Soc. 26 (1951), 153–156.
* K. S. McCurley, *An effective seven cube theorem*, J. Number Theory 19 (1984), 176–183.
* Z. Brady, *Sums of seven octahedral numbers*, J. London Math. Soc. 94 (2016), 154–176
  (`https://arxiv.org/abs/1509.04316`).
* S. Siksek, *Every integer greater than `454` is the sum of at most seven positive cubes*,
  Algebra & Number Theory 10 (2016), 2093–2119 (`https://arxiv.org/abs/1505.00647`).
