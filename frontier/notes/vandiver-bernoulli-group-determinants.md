---
status: active
related: [kummer-vandiver-conjecture]
summary: Unconditional settlement of PanraksaRank3SubquadraticFullTailQuestion for all primes p >= 5, general sub-transfer full-tail upper bounds for S(C_p^n) across all p >= 5 and n >= 3, and coupled Raabe refinement r_p <= floor((3k - s)/2) of Panraksa's Lemma 4.9 threshold.
---

# Bernoulli Irregularity and Elementary Abelian Integer Group Determinants

This dossier records pure-kernel Lean 4 results (`TruthMines/VandiverBernoulliGroupDeterminants/`)
settling the registered rank-$3$ sub-transfer full-tail upper-bound question across all primes
$p \ge 5$, establishing general higher-rank sub-transfer full-tail upper bounds for $S(C_p^n)$
across all primes $p \ge 5$ and all ranks $n \ge 3$, and refining Lemma 4.9 of Chatchawan Panraksa,
[*Bernoulli numbers and the integer group determinants of $C_p \times C_p$*](https://arxiv.org/abs/2610.15262)
(`arXiv:2610.15262v2`, November 26, 2026), together with Michael J. Mossinghoff and Christopher
Pinner, [*The integer group determinants for $\mathbb{Z}_p^n$*](https://arxiv.org/abs/2609.21224)
(`arXiv:2609.21224v1`, September 18, 2026).

## Literature checked on 2026-12-12

- [Panraksa, November 2026 (`arXiv:2610.15262v2`)](https://arxiv.org/pdf/2610.15262) determines
  the exact full-tail exponent $e(p) = \min\{e \ge 1 : p^e \mathbf{Z} \subseteq S(C_p \times C_p)\} = p + 3 + 2 r^u$
  for primes $p \ge 7$, where $r^u = r(\mathcal{I}_p^u) \le r_p = r(\mathcal{I}_p)$ (with
  $r_p \ge 1$, and $r_p = 1$ for regular primes $\mathcal{I}_p = \emptyset$) and equality holds
  under the Kummer–Vandiver conjecture $p \nmid h_p^+$ (verified for $p < 2^{31}$ by
  [Hart–Harvey–Ong, 2017](https://arxiv.org/abs/1605.02398)). Proposition 4.8 realizes
  $p^{p + 3 + 2 r} \mathbf{Z} \subseteq S(C_p \times C_p)$ for admissible $r$ with $2r + 1 \le p - 2$,
  and Lemma 4.9 proves $r_p \le R_0 := \lceil 3k/2 \rceil$ ($k = \lfloor (p - 3)/4 \rfloor$).
  Section 9 (p. 27) notes that combining rank $2$ with Mossinghoff–Pinner's cyclotomic transfer
  yields $e(C_p^n) \le 2(p^{n-1} + \dots + p^2) + e(p)$ (in particular
  $e(C_p^3) \le 2p^2 + e(p) \le 2p^2 + p + 3 + 2 r_p$) and poses the problem of determining the
  exact higher-rank full-tail exponent $e(C_p^n)$ alongside the least positive $p$-divisible
  determinant problem and unboundedness of $r_p$.
- [Mossinghoff–Pinner, September 2026 (`arXiv:2609.21224v1`)](https://arxiv.org/pdf/2609.21224)
  proves the divisibility lower bound $p^{p^2 + 2p + 3} \mid \Theta$ for every $p$-divisible integer
  group determinant of $\mathbb{Z}_p^3$ (Theorem 2.1(ii)), establishes the inductive cyclotomic
  transfer $p^{2 p^{n-1}} S(\mathbb{Z}_p^{n-1}) \subseteq S_0(\mathbb{Z}_p^n)$ (Theorem 2.3, which
  combined with $5^8 \mathbf{Z} \subseteq S(\mathbb{Z}_5^2)$ yields the derived bound
  $5^{58} \mathbf{Z} \subseteq S(\mathbb{Z}_5^3)$), and classifies $S(\mathbb{Z}_3^3)$ with exact
  full tail $3^{20} \mathbf{Z}$ strictly below $3^{24} \mathbf{Z}$ (Theorem 5.1(iii)).

## Pure-kernel advances in `TruthMines.VandiverBernoulliGroupDeterminants`

- **Universal augmentation-matched higher-rank transfer and settlement of `PanraksaRank3SubquadraticFullTailQuestion` for all primes $p \ge 5$ (`AugmentationMatchedTransfer.lean`, `ProjectiveLineFourierAndPrime5Witness.lean`, `TruncatedPowerSeriesAndCircularUnits.lean`, `CircularUnitsAndRank2FullTail.lean`, `PanraksaRank2AdmissibleWitness.lean`, `HigherRankFullTailBounds.lean`)**:
  - Whenever a finite additive group $G$ admits $v_1 : G \to \mathbf{Z}$ with augmentation matched
    to the group order ($\sum_{g \in G} v_1(g) = |G|$), the explicit block-circulant transfer vector
    `transferVec p v₁ k : G × ZMod p → ℤ` achieves
    $\Theta_{G \times C_p}(\mathrm{transferVec}\ p\ v_1\ k) = k \cdot p^2 \cdot \Theta_G(v_1)^p$ for
    every $k \in \mathbf{Z}$ (`groupDet_transferVec_eq`) while preserving augmentation matching at
    $k = 1$ (`sum_transferVec_one`), propagating any rank-$2$ witness $\sum v_2 = p^2$,
    $\Theta_{C_p^2}(v_2) = p^{e_2}$ to $p^{p^{n-2} e_2 + 2(p^{n-2}-1)/(p-1)} \mathbf{Z} \subseteq S(C_p^n)$
    for all $n \ge 3$ (`higherRank_full_tail_from_rank2_witness`).
  - At $p = 5$, an explicit augmentation-matched witness $v_5 : C_5^2 \to \mathbf{Z}$ with
    $\sum v_5 = 25$ and $\Theta_{C_5^2}(v_5) = 5^9$ (`exists_rank2_augmentation_matched_witness_five`)
    yields $5^{9 \cdot 5^{n-2} + (5^{n-2} - 1)/2} \mathbf{Z} \subseteq S(C_5^n)$ for all $n \ge 3$
    (`higher_rank_full_tail_prime_5`), including $5^{47} \mathbf{Z} \subseteq S(C_5^3)$
    (`rank3_full_tail_prime_5`, improving the derived cyclotomic-transfer bound $58$ by $11$ powers
    of $5$).
  - For every prime $p \ge 7$, formalizing Panraksa's Proposition 4.8 directly in `ℤ[ZMod p]` with
    augmentation-matched lifting (`rank2_witness_and_full_tail_of_admissible`) and combining with
    $2 r_p + 1 \le p - 2$ (`admissibleThreshold_bernoulli_two_mul_add_one_le`) produces
    unconditional rank-$2$ witnesses with $\sum v = p^2$ and $\Theta_{C_p^2}(v) = p^{p + 3 + 2 r_p}$
    (`exists_rank2_augmentation_matched_witness_ge_7`), yielding for every prime $p \ge 7$ and every
    rank $n \ge 3$:
    $$p^{p^{n-2}(p + 3 + 2 r_p) + 2 \frac{p^{n-2} - 1}{p - 1}} \mathbf{Z} \subseteq S(C_p^n)$$
    (`higher_rank_full_tail_ge_7`), strictly smaller than the cyclotomic-transfer bound
    $2(p^{n-1} + \dots + p^2) + p + 3 + 2 r_p$ by at least $(2p - 2)\frac{p^{n-2} - 1}{p - 1}$
    (`panraksaHigherRankExponent_lt_cyclotomicTransfer`; for regular primes $\mathcal{I}_p = \emptyset$,
    where $r_p = 1$, this lowers the exponent from $2 p^{n-1} + 2 p^{n-2} + O(p^{n-3})$ to
    $p^{n-1} + 5 p^{n-2} + 2\frac{p^{n-2}-1}{p-1}$), and settling
    `PanraksaRank3SubquadraticFullTailQuestion` affirmatively for all primes $p \ge 5$
    (`panraksaRank3SubquadraticFullTailQuestion_proved`).

- **One-step Raabe degree-drop refinement of Panraksa's Lemma 4.9 threshold (`BernoulliIrregularityAndRaabeIdentity.lean`, `RaabePolynomialAndUniformBounds.lean`)**:
  - Using the discrete Raabe doubling identity $\sum_{j=0}^n \binom{n}{j} 2^j B_j = (2 - 2^n) B_n$
    (`sum_choose_two_pow_mul_bernoulli`), `raabeDiffPoly p k` drops degree to $\le 2k - 2$ while
    keeping $P_{\text{raabe}}(1) = 2^{2k-1} \not\equiv 0 \pmod p$, proving
    $r_p \le \lfloor (3k - s)/2 \rfloor$ (`bernoulli_admissible_threshold_le_raabe`) and improving
    Panraksa's Lemma 4.9 bound $p + 3 + 2 R_0$ by at least $2$ for all primes $p \ge 17$ with
    $p \equiv 1, 7 \pmod 8$ (`raabe_strictly_beats_panraksa_lemma_on_odd_quarter`).

## Open hypotheses

- Determine the exact higher-rank full-tail exponent $e(C_p^n)$ for $n \ge 3$ (`Panraksa §9`, p. 27):
  for $C_p^3$, close the remaining gap between Mossinghoff–Pinner's divisibility lower bound
  $p^2 + 2p + 3$ (`arXiv:2609.21224v1`, Theorem 2.1(ii), giving $38$ at $p = 5$ and $66$ at $p = 7$)
  and our augmentation-matched transfer upper bound ($47$ at $p = 5$, and
  $p^2 + (2 r_p + 3) p + 2 = p^2 + 5p + 2$ on regular primes $p \ge 7$, e.g., $86$ at $p = 7$, a gap
  of $3p - 1$ on regular primes; heuristically at $p = 3$, formally substituting $e(C_3^2) = 6$ into
  $p e_2 + 2$ yields $3 \cdot 6 + 2 = 20$, matching Mossinghoff–Pinner's exact $e(C_3^3) = 20$).
- Determine whether the exact full-tail exponent of $S(C_p \times C_p)$ unconditionally equals
  $p + 3 + 2 r_p$ for every prime $p \ge 7$ (`KummerVandiverGroupDeterminantExponentConjecture`).
- Determine whether $p^{e(p)}$ is unconditionally the least positive $p$-divisible integer group
  determinant of $C_p \times C_p$ for all primes $p \ge 11$ (`PanraksaLeastDivisibleDeterminantConjecture`).
- Determine whether $r_p$ is unbounded across primes $p \ge 7$
  (`PanraksaUnboundedIrregularityThresholdQuestion`).
