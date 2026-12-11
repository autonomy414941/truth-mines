# `FueterPolyaConjecture`, `FueterPolyaExplicit`, and `FourTermEquation`: Subspace Reductions, Height-9 Constant Spine, and Degree-3 / Vanishing-Subsum Barriers

This package (`TruthMines.FueterPolyaAndFourTermSubspace`) reconstructs and machine-checks the
Diophantine reductions, 50-step constant spine, Cantor pairing constructions, and degree /
non-degeneracy obstructions connecting `FourTermEquation.lean`, `FueterPolyaConjecture.lean`,
`FueterPolyaExplicit.lean`, and `EffectiveSubspace.lean` in the 41 Lean 4 statement files publicly
released by Levent Alpöge on December 7, 2026.

## Main Formalized Results

1. **Valuation-Support Norm Bound, Unconditional Bridge `FourTermEquation.Statement → RatInjective (ack 13 31)`, and Degree-3 Mahler / Vanishing-Subsum Obstructions**
   (`FourTermDegreeThreeAndSubsumBarriers.lean`):
   - `sum_log_absNorm_le_two_mul_logHeight₁`: proves across all algebraic number fields $K$, all
     nonzero $\gamma \in K$, and all finite sets of finite places $S$ on which $v(\gamma) \ne 1$ that
     $$\sum_{v \in S} \log N(v) \le 2 \, \mathrm{Height.logHeight}_1(\gamma).$$
   - `fourTerm_subsums_ne_zero_of_odd_collision`, `logHeight_ge_log_two_of_odd_collision`, and
     `fourTermEquation_implies_ratInjective_ack`: formalizes `FourTermEquation.lean` (`fourTermCount`,
     `HeightLe`, `OffLines`, `FourTermEquationStatement`) and `RatInjective` verbatim. Proves via
     odd-power strict monotonicity, 3-divisibility coprime descent ($a^n \ne \pm 3 b^n$ for nonzero
     rationals and $n \ge 2$), and balanced-ternary projective unit uniqueness ($y_i \in \{-1, 0, 1\}$)
     that any distinct rational collision $p_1^n + 3 p_2^n = q_1^n + 3 q_2^n$ ($p \ne q$, odd $n \ge 3$)
     satisfies all six 2-term subsum non-degeneracy hypotheses and has projective height
     $\mathrm{Height.logHeight} ![p_1, p_2, q_1, q_2] \ge \log 2 > 1/2$, deducing
     `FourTermEquationStatement → RatInjective (ack 13 31)` unconditionally.
   - `fourTerm_degree_three_mahler_unbounded_height`, `not_fourTerm_degree_three_heightLe`, and
     `fourTerm_vanishing_subsum_unbounded_height`: constructs Mahler's polynomial cubic family
     $x(t) = (9 t^4,\, 3 t - 9 t^4,\, 1 - 9 t^3,\, 1)$ for $c = (1, 1, 1, -1)$ ($t \ge 2$), proving
     $\sum_i c_i x_i(t)^3 = 0$, non-vanishing of all four coordinates and all six 2-term subsums,
     and $\mathrm{Height.logHeight}(x(t)) \ge \log(9 t^4) \to +\infty$ (refuting `HeightLe n 3` for
     every $n \in \mathbb{N}$), alongside unbounded diagonal solutions $![1, 1, m, m]$ for every
     $N \ge 1$ when 2-term subsum non-degeneracy is omitted.

2. **50-Step Height-9 Tower Spine, `FueterPolyaExplicit → FueterPolyaConjecture` Bridge, Constructive Cantor Pairings, and Affine-Linear / Parity Settlements**
   (`FueterPolyaConstantSpineAndPairings.lean`):
   - `iter_two_pow_nine_le_subspaceConstant`, `iter_two_pow_six_421_le_termsConst_threshold`, and
     `fueterPolyaExplicit_implies_fueterPolya_ratInjective_clause`: formalizes all definitions of
     `FueterPolyaConjecture.lean` (including the 50-step `fpConstantSizeC` / `fpConstantZero` /
     `kappa1..kappa41` / `subspaceConstant` / `sumOfTwoBounds` / `termsConst` spine) and
     `FueterPolyaExplicit.lean` (`InjectiveFrom 421`) verbatim, proving
     $$(x \mapsto 2^x)^{[9]}(421) \le \mathrm{subspaceConstant}(2, 1, 0) \le \mathrm{termsConst}$$
     and deducing `FueterPolyaExplicitStatement → ∀ A, A = termsConst → RatInjective (24 + 2 * A)`.
   - `cantorEquiv₁`, `cantorEquiv₂`, `cantorPairing_first_satisfies_pairingUnique`,
     `cantorPairing_second_satisfies_pairingUnique`, and
     `cantorPolynomials_not_onto_nat_and_not_injective_on_int`: constructs both Cantor triangular
     equivalences $\mathbb{N} \times \mathbb{N} \simeq \mathbb{N}$ structurally, proves they realize
     both quadratic polynomials in `PairingUnique`, and proves both polynomials take negative values
     ($-1 \notin \mathrm{range}(\mathbb{N} \to \mathbb{Q})$) and fail injectivity on $\mathbb{Z} \times \mathbb{Z}$.
   - `notOntoNat_of_totalDegree_le_one`, `noIntPairing_of_totalDegree_le_one`,
     `noRatPairing_of_totalDegree_le_one`, `not_ratInjective_zero`, and
     `not_injective_pow_add_three_mul_of_even`: settles `NotOntoNat`, `NoIntPairing`, and
     `NoRatPairing` unconditionally for all $f \in \mathbb{Q}[X_0, X_1]$ with $\deg f \le 1$, and
     certifies failure of injectivity of $(x, y) \mapsto x^n + 3 y^n$ at $n = 1$ and every even $n$.

3. **All-Number-Field 4-Term Non-Degenerate Linear Weak `abc` and Unconditional Deduction `EffectiveSubspace.Statement → FueterPolyaExplicit.Statement`**
   (`FourTermSubspaceAndExplicitInjectivity.lean`):
   - `effectiveSubspace_threeTerm_height_le_of_mem` and
     `effectiveSubspace_implies_numberField_fourTerm_weak_abc`: formalizes `EffectiveSubspace.lean`
     verbatim and proves over **every** algebraic number field $K$ the two-stage
     $(r = 3, R = 4, n = 0) + (r = 2, R = 3, n = 0)$ variable-$T$ Product-Formula deduction
     underlying `sumOfTwoBounds A = A 2 1 0 + A 3 1 0`: for every non-degenerate 4-term tuple
     $(z_0, z_1) \in K^2$ ($z_0, z_1 \ne 0$, $z_0 + z_1 \ne 1$, $z_0 \ne 1$, $z_1 \ne 1$,
     $z_0 + z_1 \ne 0$) and every finite place set $T$ covering $\{z_0, z_1, 1 - z_0 - z_1\}$,
     $$\mathrm{affineHeight} ![z_0, z_1, 1] \le
       \bigl(\mathrm{singleBound}(3, 4, [K : \mathbb{Q}], 0)
         + 8200 [K : \mathbb{Q}] \, \mathrm{singleBound}(2, 3, [K : \mathbb{Q}], 0)\bigr)
       \Bigl(1 + \log |\operatorname{discr} K| + \sum_{v \in T} \log N(v)\Bigr).$$
   - `effectiveSubspace_implies_injective_above_double_exp`,
     `effectiveSubspace_implies_fueterPolyaExplicit`, and
     `effectiveSubspace_implies_fueterPolya_ratInjective_clause`: proves unconditionally from
     `EffectiveSubspaceStatement` that $(x, y) \mapsto x^n + 3 y^n$ is injective on
     $\mathbb{Q} \times \mathbb{Q}$ for all odd $n > 2^{2^{568}}$, settling both
     `FueterPolyaExplicitStatement` (`InjectiveFrom 421`) and the `RatInjective (24 + 2 * A)` clause
     of `FueterPolyaConjecture.RationalCase` as unconditional corollaries of `EffectiveSubspace.Statement`.

## Prior Work and Attribution

- **Levent Alpöge**, *41 Lean 4 statement files* (public release, Dec 7, 2026), archived at
  https://huggingface.co/datasets/nielsr/alpoge-lean-statements and compiled in
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf: primary source
  for `FourTermEquation.lean` (`HeightLe`, `OffLines`, `Statement`), `FueterPolyaConjecture.lean`
  (`PairingUnique`, `NotOntoNat`, `NoIntPairing`, `NoRatPairing`, `RatInjective`, `subspaceConstant`,
  `termsConst`, `Statement`), `FueterPolyaExplicit.lean` (`InjectiveFrom 421`, `Statement`), and
  `EffectiveSubspace.lean` (`singleBound`, `exists_hyperplane_of_singleBound`, `Statement`).
- **Structural analysis note**, *Forty-one statements*,
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf
  (§2, §10, §13): documents the Subspace constant chain into `FueterPolyaConjecture`, the variable-$T$
  Product-Formula mechanism on `EffectiveSubspace`, and the `FourTermEquation` $N \ge 7, N \ne 8$
  plane-curve block.
