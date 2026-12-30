# Bernoulli Irregularity and Elementary Abelian Integer Group Determinants

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) establishing:

1. **Unconditional settlement of the rank-3 sub-transfer full-tail question for `C_p^3` across all primes `p ≥ 5`** (`PanraksaRank3SubquadraticFullTailQuestion`, `panraksaRank3SubquadraticFullTailQuestion`) and **strictly improved higher-rank full-tail upper bounds across every prime `p ≥ 5` and every rank `n ≥ 3`** (`higher_rank_full_tail_prime_5`, `higher_rank_full_tail_ge_7`, `panraksaHigherRankExponent_lt_cyclotomicTransfer`), and
2. **One-step Raabe degree-drop refinement `r_p ≤ ⌊(3k - s)/2⌋` of Panraksa's Lemma 4.9 Bernoulli admissibility threshold** (`PanraksaCoupledRaabeThresholdRefinementTheorem`, `panraksaCoupledRaabeThresholdRefinementTheorem`),

advancing the Section 4 and Section 9 theory of:

- **Chatchawan Panraksa**, *Bernoulli numbers and the integer group determinants of $C_p \times C_p$*,
  `arXiv:2610.15262v2` (revised November 26, 2026), `https://arxiv.org/abs/2610.15262`.
- **Michael J. Mossinghoff and Christopher Pinner**, *The integer group determinants for
  $\mathbb{Z}_p^n$*, `arXiv:2609.21224v1` (September 18, 2026), `https://arxiv.org/abs/2609.21224`.

## Module Architecture & Main Results

1. **`BernoulliIrregularityAndRaabeIdentity.lean`** — *Von Staudt–Clausen `p`-Integrality,
   Mod-`p` Bernoulli Irregular Indices, Admissible Exponents, and the Raabe Binomial Identity*:
   - Connects Mathlib's `_root_.bernoulli` and `Bernoulli.vonStaudt_clausen` to mod-$p$ Bernoulli
     irregular indices `bernoulliIrregularIndices p` and Panraksa's admissibility threshold
     `admissibleThreshold p I`, and proves the classical reflection sum (`sum_choose_mul_bernoulli`)
     and the discrete Raabe doubling identity $\sum_{j=0}^n \binom{n}{j} 2^j B_j = (2 - 2^n) B_n$
     (`sum_choose_two_pow_mul_bernoulli`).

2. **`RaabePolynomialAndUniformBounds.lean`** — *Raabe Degree-Drop Polynomial and Coupled
   Refinement of Panraksa's Lemma 4.9 Threshold*:
   - Constructs `raabeDiffPoly p k` over `ZMod p` of degree $\le 2k - 2$ ($k = \lfloor (p - 3)/4 \rfloor$)
     and proves the coupled Raabe admissibility bound $r_p \le \lfloor (3k - s)/2 \rfloor$
     ($s = |\mathcal{I}_p \cap \{1, \dots, k\}|$, `bernoulli_admissible_threshold_le_raabe`),
     lowering Panraksa's Lemma 4.9 bound $p + 3 + 2 R_0$ ($R_0 = \lceil 3k/2 \rceil$) by at least
     $2$ on all odd-quarter primes $p \ge 17$, $p \equiv 1, 7 \pmod 8$
     (`raabe_strictly_beats_panraksa_lemma_on_odd_quarter`), and yielding
     $p + 3 + 2 r(\mathcal{I}_{\text{unit}}) \le \lfloor (7p + 3)/4 \rfloor - s$
     (`full_tail_exponent_le_coupled_raabe`).

3. **`AugmentationMatchedTransfer.lean`** — *Higher-rank full tails from the shared Core transfer*:
   - For any finite additive group $G$, any odd prime $p$, and any $v_1 : G \to \mathbb{Z}$ with
     augmentation matched to the group order ($\sum_{g \in G} v_1(g) = |G|$), constructs the
     explicit block-circulant transfer vector `transferVec p v₁ k : G × ZMod p → ℤ` satisfying
     $$\Theta_{G \times C_p}(\mathrm{transferVec}\ p\ v_1\ k) = k \cdot p^2 \cdot \Theta_G(v_1)^p$$
     for all $k \in \mathbb{Z}$ (Core `det_circulant_transferVec_eq`) while preserving augmentation matching
     $\sum_x \mathrm{transferVec}\ p\ v_1\ 1\ x = |G \times C_p|$ at $k = 1$ (`sum_transferVec_one`). Both are in
     [Core/GroupTheory/AugmentationTransfer](../../Core/GroupTheory/AugmentationTransfer.lean),
     using the native `Matrix.circulant` and the existing shared Fourier API.
   - Iterating from a rank-$2$ witness $\sum v_2 = p^2$, $\Theta_{C_p^2}(v_2) = p^{e_2}$ yields
     $$p^{p^{n-2} e_2 + 2 \frac{p^{n-2} - 1}{p - 1}} \mathbb{Z} \subseteq S(C_p^n)$$
     for every rank $n \ge 3$ (`higherRank_full_tail_from_rank2_witness`).

4. **`ProjectiveLineFourierAndPrime5Witness.lean`** — *Rank-2 Projective-Line Fourier Factorization
   and Augmentation-Matched `C_5 × C_5` Witness*:
   - Proves exact rank-$2$ integral reconstruction from $p + 1$ projective-line projections
     (`reconstructRank2Vec_spec`) and 2D Fourier factorization into augmentation times $p + 1$
     cyclotomic line norms (`groupDet_zmod_prod_eq_line_norms`).
   - Certifies an explicit augmentation-matched witness $v_5 : C_5^2 \to \mathbb{Z}$ with
     $\sum v_5 = 25$ and $\Theta_{C_5^2}(v_5) = 5^9$
     (`exists_rank2_augmentation_matched_witness_five`).

5. **`TruncatedPowerSeriesAndCircularUnits.lean`** — *Truncated Mod-`p` Power Series and Bernoulli
   Logarithm of `(exp T - 1)/T`*:
   - Develops truncated formal derivative, logarithm `logTrunc`, and exponential `expTrunc`
     calculus modulo $T^p$ over `PowerSeries (ZMod p)` and proves the exact odd-vanishing and
     even-Bernoulli Taylor formulas for `logTrunc p (expDivSeries p)`
     (`coeff_logTrunc_expDivSeries_odd`, `coeff_logTrunc_expDivSeries_even`).

6. **`CircularUnitsAndRank2FullTail.lean`** — *Integral Cyclic Group Ring Circular Units and
   Lagrange Surjectivity of Non-Irregular Logarithmic Coordinates*:
   - Proves that circular-unit products in `ℤ[ZMod p]` have cyclotomic Galois-orbit norm $+1$
     (`prod_cycEval_unitGen`) and realize every mod-$p$ power-series logarithm below degree $p - 1$
     whose odd coefficients in $[3, p - 2]$ and irregular even coefficients $2i$ ($i \in \mathcal{I}_p$)
     vanish (`exists_circular_unit_vec`).

7. **`PanraksaRank2AdmissibleWitness.lean`** — *Panraksa's Proposition 4.8 Lifting and Unconditional
   Augmentation-Matched `C_p × C_p` Witnesses (`p ≥ 7`)*:
   - Formalizes Panraksa's Proposition 4.8 with exact augmentation control
     (`rank2_witness_and_full_tail_of_admissible`), proves $2 r_p + 1 \le p - 2$ unconditionally
     for every prime $p \ge 7$ via $B_2 = 1/6, B_4 = -1/30$ at $p = 7$ and
     `bernoulli_admissible_threshold_le_raabe` for $p \ge 11$
     (`admissibleThreshold_bernoulli_two_mul_add_one_le`), and constructs unconditional
     augmentation-matched rank-$2$ witnesses with $\sum v = p^2$ and
     $\Theta_{C_p^2}(v) = p^{p + 3 + 2 r_p}$ for all primes $p \ge 7$
     (`exists_rank2_augmentation_matched_witness_ge_7`).

8. **`HigherRankFullTailBounds.lean`** — *Sub-Transfer Higher-Rank Full-Tail Upper Bounds Across
   All Primes `p ≥ 5` and All Ranks `n ≥ 3`*:
   - At $p = 5$: proves $5^{9 \cdot 5^{n-2} + (5^{n-2} - 1)/2} \mathbb{Z} \subseteq S(C_5^n)$ for
     all $n \ge 3$ (`higher_rank_full_tail_prime_5`), including $5^{47} \mathbb{Z} \subseteq S(C_5^3)$
     (`rank3_full_tail_prime_5`, improving by $11$ powers of $5$ upon the $5^{58} \mathbb{Z} \subseteq S(C_5^3)$
     bound derived from Mossinghoff–Pinner Theorem 2.3 and $5^8 \mathbb{Z} \subseteq S(C_5^2)$).
   - For all primes $p \ge 7$ and all ranks $n \ge 3$: proves
     $$p^{p^{n-2}(p + 3 + 2 r_p) + 2 \frac{p^{n-2} - 1}{p - 1}} \mathbb{Z} \subseteq S(C_p^n)$$
     (`higher_rank_full_tail_ge_7`), strictly beating the cyclotomic-transfer bound
     $2 p^2 \frac{p^{n-2} - 1}{p - 1} + p + 3 + 2 r_p$ by at least
     $(2p - 2) \frac{p^{n-2} - 1}{p - 1}$ (`panraksaHigherRankExponent_lt_cyclotomicTransfer`; for
     regular primes $\mathcal{I}_p = \emptyset$, where $r_p = 1$ and $p + 3 + 2 r_p = p + 5$, this
     reduces the exponent from $2 p^2 \frac{p^{n-2}-1}{p-1} + p + 5 = 2 p^{n-1} + 2 p^{n-2} + O(p^{n-3})$
     to $p^{n-1} + 5 p^{n-2} + 2\frac{p^{n-2}-1}{p-1}$), and settles
     `PanraksaRank3SubquadraticFullTailQuestion` affirmatively for every prime $p \ge 5$
     (`rank3_subquadratic_full_tail_all_primes_ge_5`).

9. **`Statement.lean` / `Solution.lean`** — *Public `Claim.*` Specifications and Proofs*:
   - Exposes all 5 public `Claim.*` specifications and kernel-checked proofs
     (`Claim.panraksaCoupledRaabeThresholdRefinementTheorem`,
     `Claim.panraksaRank3SubquadraticFullTailQuestion`, `Claim.higher_rank_full_tail_prime_5`,
     `Claim.higher_rank_full_tail_ge_7`, and `Claim.panraksaHigherRankExponent_lt_cyclotomicTransfer`).
   - Remaining open directions outside the formalized claims include the higher-rank Kummer–Vandiver
     exponent conjecture, least divisible group determinants, and unbounded irregularity thresholds.

## Verification

```bash
LEAN_NUM_THREADS=4 lake build TruthMines.Results.VandiverBernoulliGroupDeterminants.Solution
python3 -E -B tools/verify_lean.py --compiled TruthMines/Results/VandiverBernoulliGroupDeterminants/*.lean
python3 -E -B -O tools/check_submission.py --diff upstream/main --run-verifiers
```
