# Coupled Raabe Refinement of Panraksa's Bernoulli Threshold for Integer Group Determinants

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms
`[propext, Classical.choice, Quot.sound]` only) establishing a one-step Raabe degree-drop
tightening of Lemma 4.9 and registering the Section 9 open questions of:

- **Chatchawan Panraksa**, *Bernoulli numbers and the integer group determinants of $C_p \times C_p$*,
  `arXiv:2610.15262v2` (revised November 26, 2026), `https://arxiv.org/abs/2610.15262`.
- **Michael J. Mossinghoff and Christopher Pinner**, *The integer group determinants for
  $\mathbb{Z}_p^n$*, `arXiv:2609.21224v1` (September 18, 2026), `https://arxiv.org/abs/2609.21224`.

## Module Architecture & Main Results

1. **`BernoulliIrregularityAndRaabeIdentity.lean`** — *Von Staudt–Clausen `p`-Integrality,
   Mod-`p` Bernoulli Irregular Indices, Admissible Exponents, and the Raabe Binomial Identity*:
   - Connects Mathlib's genuine `_root_.bernoulli` and `Bernoulli.vonStaudt_clausen` to mod-$p$
     Bernoulli irregular indices `bernoulliIrregularIndices p` and Panraksa's admissibility
     threshold `admissibleThreshold p I`, and proves the classical reflection sum and the discrete
     Raabe doubling identity $\sum_{j=0}^n \binom{n}{j} 2^j B_j = (2 - 2^n) B_n$
     (`sum_choose_two_pow_mul_bernoulli`).

2. **`RaabePolynomialAndUniformBounds.lean`** — *Raabe Degree-Drop Polynomial and Coupled
   Refinement of Panraksa's Lemma 4.9 Threshold*:
   - Constructs the degree-drop falling-factorial polynomial `raabeDiffPoly p k`
     ($2^{2k} W_1 - W_2$) over `ZMod p` of degree $\le 2k - 2$ ($k = \lfloor (p - 3)/4 \rfloor$)
     taking nonzero value $2^{2k - 1}$ at $X = 1$, together with the auxiliary lower-quarter lemma
     $s := |\mathcal{I}_p \cap \{1, \dots, k\}| \le k - 2$ (`lower_quarter_irregular_card_le`, also
     immediate from $B_2 = 1/6, B_4 = -1/30$).
   - Proves the **coupled Raabe admissibility bound**
     $$r_p \le \left\lfloor \frac{3k - s}{2} \right\rfloor$$
     (`bernoulli_admissible_threshold_le_raabe`), a one-step degree-drop tightening of Panraksa's
     Lemma 4.9 threshold $R_0 = \lceil 3k / 2 \rceil$ that improves $R_0$ by **at least $1$**
     whenever $k$ is odd ($p \equiv 1, 7 \pmod 8$, $p \ge 17$, lowering $p + 3 + 2 R_0$ by at least
     $2$ in `raabe_strictly_beats_panraksa_lemma_on_odd_quarter`) or $s \ge 1$.
   - Deduces the full-tail bounds
     $$p + 3 + 2 r(\mathcal{I}_{\text{unit}}) \le p + 3 + 2 \left\lfloor \frac{3k - s}{2} \right\rfloor \le \left\lfloor \frac{7p + 3}{4} \right\rfloor - s < \left\lfloor \frac{7(p + 1)}{4} \right\rfloor$$
     (`full_tail_exponent_le_coupled_raabe`, `full_tail_exponent_strict_improvement_all_primes`).

3. **`Questions.lean`** — *Frontier Registration (`#frontier`)*:
   - Registers the settled theorem `PanraksaCoupledRaabeThresholdRefinementTheorem` and 4 open
     frontier questions (`KummerVandiverGroupDeterminantExponentConjecture`,
     `PanraksaLeastDivisibleDeterminantConjecture`, `PanraksaUnboundedIrregularityThresholdQuestion`,
     `PanraksaRank3SubquadraticFullTailQuestion`).

## Verification

```bash
LEAN_NUM_THREADS=4 lake build TruthMines.VandiverBernoulliGroupDeterminants
python3 tools/verify_lean.py --compiled --allow-no-theorems TruthMines/VandiverBernoulliGroupDeterminants.lean TruthMines/VandiverBernoulliGroupDeterminants/*.lean
python3 tools/check_submission.py --diff upstream/main --skip-frontier
```
