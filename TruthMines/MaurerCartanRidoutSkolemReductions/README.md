# Maurer–Cartan Logarithmic Jet Flatness, `vojtaConst` Ackermann Bounds, the `d = 1` Boundary of `EffectiveRidout`, and the `SkolemProblem` Computability Reduction

This package (`TruthMines.MaurerCartanRidoutSkolemReductions`) reconstructs and machine-checks the
remaining non-geometric Diophantine approximation, logarithmic derivation, and linear-recurrence
mechanisms from `EffectiveFaltingsCosets.lean`, `EffectiveRidout.lean`, and `SkolemProblem.lean`
in the 41 Lean 4 statement files publicly released by Levent Alpöge on December 7, 2026.

## Main Formalized Results

1. **Pure-`Derivation` Maurer–Cartan Flatness, Translation Invariance, and Unconditional
   Computability & Ackermann Clauses of `ExplicitWith vojtaConst`**
   (`MaurerCartanAndVojtaAckermann.lean`):
   - `maurerCartan_lieBracket_value_zero_of_baseFieldPairing`,
     `maurerCartan_dualDerivations_commute_on_mvPolynomial`, and
     `groupLaw_invariant_preserves_logForms_of_constantTranslate`: formalizes
     `Corollaries.LogCotangent.LogForms` (`InChart`, `value`, `Spanning`, `Closed`, `Point`,
     `Point.Has`, `GroupLaw`, `GroupLaw.invariant`) verbatim from `EffectiveFaltingsCosets.lean`.
     Proves that whenever `ω` satisfies both `Closed` (`D (ω_a(D')) - D' (ω_a(D)) = ω_a(⁅D, D'⁆)`)
     and `Spanning`, any two `k`-derivations `D, D' : Derivation k L L` whose 1-form pairings at
     `(o, x)` lie in the base field `k` (such as a dual basis `ω_a(D_b) = δ_{ab}`) annihilate every
     chart coordinate under `⁅D, D'⁆` and commute identically across the entire coordinate
     polynomial algebra `k[X₀, ..., Xᵣ]` (`D (D' (aeval x P)) = D' (D (aeval x P))`), yielding
     order-independent higher Stepanov–Taylor jets without `p`-adic integration, while
     `GroupLaw.invariant` preserves all logarithmic 1-form evaluations along `D`-constant coset
     translates.
   - `primrec_iterate_jump_vojtaConst`, `computable_iterate_jump_vojtaConst`,
     `iterate_jump_vojtaConst_le_ack`, and `jump_five_six_vojtaConst_le_ack_seventeen_eighteen`:
     formalizes the complete `constantZero` -> `baseBound` -> `vojtaBound` -> `vojtaConst` -> `jump`
     constant spine verbatim and proves **unconditionally** the first two top-level conjuncts of
     `EffectiveFaltingsCosets.ExplicitWith vojtaConst`:
     $$\forall j \in \mathbb{N},\; \mathrm{Computable}(\mathrm{jump}^{[j]}(\mathrm{vojtaConst}))
       \quad\text{and}\quad
       \forall j, b \in \mathbb{N},\; \mathrm{jump}^{[j]}(\mathrm{vojtaConst})(b) \le \mathrm{ack}(12 + j, b + 5),$$
     certifying the `(ack 17, ack 18)` transition at `j = 5, 6` to `AckermannBounds`.

2. **The `d = 1` Boundary of `EffectiveRidout`: Non-Vacuity, Asymmetric Linear Weak `abc`,
   Two-Variable Cancellation Blindness, and Height-3 Tower Lower Bound**
   (`EffectiveRidoutDegreeOneBoundary.lean`):
   - `prod_padicNorm_primeFactors_eq_inv` and `prod_padicNorm_mul_primeFactors_eq_inv`: proves
     $\prod_{l \in n.\mathrm{primeFactors}} |n|_l = n^{-1}$ in $\mathbb{Q}$ for all $n \ne 0$.
   - `ridout_degree_one_threshold_excludes_rational_root`: formalizes `EffectiveRidout.lean`
     (`coefficientNorm`, `logSum`, `RidoutBound`, `RidoutWith`, `ridoutExplicit`,
     `ridoutWith_explicit`) verbatim and proves that even without an explicit $\alpha \ne x / y$
     hypothesis, at $d = 1$ and $C \ge 1$ the threshold
     $C (1 + \log \|f\|_1 + \mathrm{logSum}(S)) \le \log y$ implies $|f_1| < y$ and strictly
     excludes $\alpha = x / y$ for coprime $(x, y)$.
   - `ridout_degree_one_x_sub_one_forces_asymmetric_linear_weak_abc`,
     `ridout_degree_one_x_sub_one_consecutive_radical_bound`, and
     `ridout_degree_one_x_sub_one_holds_trivially_on_balanced_triples`: proves that extending
     `RidoutBound 1 ε C` ($C > 0$) even to the single linear polynomial $f(X) = X - 1$ ($\alpha = 1$)
     forces $\log c < C (1 + \log 2 + \log \operatorname{rad}(a b c))$ on all coprime positive
     triples $a + b = c$ with $b \cdot c^\varepsilon \le a$ (and at $\varepsilon = 1/2$, on all
     consecutive pairs $(c - 1, 1, c)$ for $c \ge 3$), whereas on every balanced triple
     $a < b \cdot c^\varepsilon$ the two-variable `RidoutBound` conclusion at
     $(X - 1, \alpha = 1, S = (ac).\mathrm{primeFactors}, x = a, y = c)$ holds trivially with zero
     lower bound on $\operatorname{rad}(abc)$ because $|a|_l |c|_l$ is blind to primes dividing
     $b = c - a$.
   - `primrec₂_ridoutExplicit`, `computable₂_ridoutExplicit`, and
     `tower_three_quadratic_lt_ridoutExplicit`: proves `Computable₂ ridoutExplicit` and the strict
     height-3 quadratic-exponent lower bound $2^{2^{2^{24 (t + 1)^2}}} < \mathrm{ridoutExplicit}(d, t)$.

3. **Exact Computability Elimination & Cyclotomic Torsion Bound for `SkolemProblem`**
   (`SkolemComputabilityReduction.lean`):
   - `computable_skolemExplicit_holds`: formalizes all definitions and the 7-conjunct
     `SkolemProblem.Statement` verbatim and settles the 4th top-level conjunct
     `computable_skolemExplicit` (`Computable₂ skolemExplicit`) unconditionally.
   - `skolemZerosPeriodic_implies_skolemZeroSet`, `skolemZeroSet_implies_skolemDecidable`,
     `skolemBound_implies_skolemDecidable`, `positivity_explicit_implies_positivityDecision`, and
     `skolemStatement_iff_arithmetic_bounds`: establishes full `Primrec` closure for $\mathbb{Z}$
     arithmetic, `recSeqList`, and `listRecurrence`, proving with zero weakening of quantifiers or
     constants that the 7-conjunct `SkolemProblem.Statement` is logically equivalent to its 3 purely
     arithmetic recurrence bounds:
     $$\mathrm{SkolemStatement} \iff
       \mathrm{skolemBound\_explicit} \;\land\;
       \mathrm{skolemZerosPeriodic\_explicit} \;\land\;
       \mathrm{positivity\_explicit}.$$
   - `le_two_mul_totient_sq`, `totient_le_implies_le_torsionBound`, and
     `totient_le_factorial_implies_dvd_skolemPeriod`: proves the sharp inverse-totient bound
     $m \le 2 \varphi(m)^2$ for all $m \ge 1$ (tight at $m = 2$) via prime-power coprime induction,
     deducing $\varphi(m) \le d \implies m \le (2 d)^{d + 1} = \mathrm{torsionBound}(d)$ and
     $\varphi(m) \le N! \implies m \mid \mathrm{skolemPeriod}(N)$.

## Prior Work and Attribution

- **Levent Alpöge**, *41 Lean 4 statement files* (public release, Dec 7, 2026), archived at
  https://huggingface.co/datasets/nielsr/alpoge-lean-statements and compiled in
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf: primary source
  for `EffectiveFaltingsCosets.lean` (`LogForms`, `vojtaConst`, `ExplicitWith`, `AckermannBounds`),
  `EffectiveRidout.lean` (`RidoutBound`, `RidoutWith`, `ridoutExplicit`), and `SkolemProblem.lean`
  (`SkolemDecidable`, `SkolemZeroSet`, `skolemExplicit`, `signsExplicit`, `Statement`).
- **Structural analysis note**, *Forty-one statements*,
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf
  (§10–11): documents the non-geometric Roth / Ridout / Subspace / Skolem block, the `LogForms`
  commuting-derivation cotangent engine, and the Grzegorczyk–Ackermann `jump` constant hierarchy.
