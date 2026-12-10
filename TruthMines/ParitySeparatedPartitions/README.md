# Parity-separated integer partitions

This directory formalizes elementary, unconditional proofs of all four conjectured inequalities in Conjectures 10.1 and 10.3 as well as both follow-up threshold inequalities in Remarks 10.2 and 10.6 of A. M. Alanazi, G. Kalita, P. J. Mahanta, and M. P. Saikia, "Inequalities and Parity Biases involving Partitions with Parts Separated by Parity" (`arXiv:2611.38934v1`, November 2026).

## Main results

Let `p_yx^wz` and `q_yx^wz` denote the counts of partitions and non-unitary partitions (forbidding parts equal to `1`) whose parts are separated by parity, under the Ballantine-Welch convention (`.bw`) and Andrews' Convention (A) (`.andrews`). All counting functions are defined directly as cardinalities of filtered `Finset (Nat.Partition n)` sets in `Defs.lean`.

The following results are proved with standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`):

- `even_bw_q_ed_ou_lt_q_od_eu` (Conjecture 10.1, first part): for every even `n > 6`, `q_ed_ou .bw n < q_od_eu .bw n`.
- `odd_andrews_q_od_eu_lt_q_ed_ou` (Conjecture 10.1, second part): for every odd `n > 15`, `q_od_eu .andrews n < q_ed_ou .andrews n`.
- `even_andrews_q_od_eu_lt_q_ed_ou` (Remark 10.2): for every even `n ≥ 2`, `q_od_eu .andrews n < q_ed_ou .andrews n` (yielding the unified threshold `andrews_q_od_eu_lt_q_ed_ou_of_gt_fifteen` for every `n > 15`).
- `even_andrews_five_mul_q_od_eu_lt_q_eu_od` (Conjecture 10.3, first part): for every even `n ≥ 2`, `5 * q_od_eu .andrews n < q_eu_od .andrews n`.
- `odd_andrews_five_mul_q_od_eu_lt_q_eu_od` (Remark 10.6): for every odd `n ≥ 61`, `5 * q_od_eu .andrews n < q_eu_od .andrews n`, together with complete sharpness `odd_andrews_five_mul_q_od_eu_ge_q_eu_od_below_sixtyone` (`q_eu_od .andrews n ≤ 5 * q_od_eu .andrews n` for every odd `n < 61`), the unified threshold `andrews_five_mul_q_od_eu_lt_q_eu_od_of_ge_sixtyone` for every `n ≥ 61`, and the exact partition-count decomposition `q_eu_od_andrews_odd_eq_sum_partCount`.
- `even_andrews_four_mul_q_od_eu_lt_partCount_half` (Remark 10.4 intermediate bound): for every even `n ≥ 2`, `4 * q_od_eu .andrews n < partCount (n / 2)`.
- `bw_two_mul_p_ed_ou_lt_p_ou_ed` (Conjecture 10.3, second part): for `n = 23` and every `n ≥ 25`, `2 * p_ed_ou .bw n < p_ou_ed .bw n`.
- `q_ed_ou_bw_le_partCount_half` (unified half-weight upper bound in `MasterBound.lean`): for every `n ≥ 1` of either parity, `q_ed_ou .bw n ≤ partCount (n / 2)`.

The theorem `sharp_boundary_witnesses` records the adjacent boundary failures showing that the thresholds `n > 6`, `n > 15`, and `n ≥ 25` cannot be lowered by `1`, while `odd_andrews_five_mul_q_od_eu_ge_q_eu_od_below_sixtyone` proves reversal for all odd `1 ≤ n ≤ 59`.

## Proof architecture

Every proof avoids analytic asymptotics, complex analysis, and `native_decide`. Finite head inequalities are checked by the Lean kernel via an `O(N)` sliding-window dynamic program (`decide +kernel`).

- `Defs.lean`: defines `Convention`, `Parity`, `Multiplicity`, the parameterized predicate `separatedPred`, the named finsets `Q_od_eu`, `Q_ed_ou`, `Q_eu_od`, `P_ou_ed`, and `P_ed_ou`, classical counts (`partCount`, `oddPartCount`, `oddPartGeThreeCount`, `noOnePartCount`), `evenPartsEquiv`, and convention-splitting identities.
- `BoundedPartitions.lean`: defines `partCountSet`, `boundedPartCount`, insertion recurrences, convolution, largest-part decompositions, pure-`ℕ` telescoping polynomial bounds (`partCountSet_telescoping_lb`, `boundedPartCount_telescoping_lb`, `boundedPartCount_telescoping_ub`), shifted-bucket domination (`sum_bounded_le_shifted_two`, `sum_bounded_le_shifted_three`), the gap-coordinate conjugation engine (`sortedListEquiv`, `decVecEquivGapVec`, `gapShiftEquiv`, `gapEquiv`), and the `O(N)` kernel DP `dpPartsList` with exact soundness.
- `MasterBound.lean`: derives the unified conjugate decomposition of `q_ed_ou .bw n` for both parities, dominates the tail `L ≥ 10` by `M = L + 2`, closes the head `L ≤ 9` via telescoping bounds (`m ≥ 690`) and kernel DP (`m ≤ 689`), and deduces `q_ed_ou_bw_le_partCount_half` and Conjecture 10.1 (first part).
- `RatioFive.lean`: formalizes the staircase transfer injection `q_od_eu .andrews (2 * m) + partCount m ≤ q_eu_od .andrews (2 * m)`, decomposes `q_od_eu .andrews (2 * m)` by conjugation, dominates four copies of the tail `L ≥ 9` by `M = L + 3`, closes the head `L ≤ 8` via telescoping bounds (`m ≥ 299`) and kernel DP (`1 ≤ m ≤ 298`), and deduces Conjecture 10.3 (first part).
- `OddConventionA.lean`: restricts the Section 8 injection of `arXiv:2611.38934v1` to Convention (A) away from the `k = 1`, even-`ℓ` leftover family and the unused middle-tie family `unusedU1`, dominates the tail `t ≥ 7` by `u = t + 1` via a quadratic bound on `partCountSet {1, 2, 3}`, closes `m ≥ 24` via telescoping bounds (`m ≥ 680`) and kernel DP (`24 ≤ m ≤ 679`), and checks `7 ≤ m ≤ 23` via exact conjugate formulas.
- `EvenConventionA.lean`: proves `q_od_eu .andrews (2 * m) < q_ed_ou .andrews (2 * m)` for all `m ≥ 1` via an explicit two-branch parity-conversion injection `phiEven : Q_od_eu .andrews (2 * m) → (Q_ed_ou .andrews (2 * m)).erase {2 * m}` (`C(e; o)` for even `ℓ` and `o_0 ∪ C(e; o_1, ..., o_{k - 1})` for odd `ℓ`, both missing `{2 * m}`).
- `OddRatioFive.lean`: proves the exact decomposition `q_eu_od .andrews (2 * m + 1) = ∑ j, (partCount (m - 2j(j+1)) - boundedPartCount (2j) (m - 2j(j+1)))` via gap-coordinate conjugation, bounds `noOnePartCount (m + 1) + 5 * oddHigherSlice m < partCount m` (`m ≥ 30`, polynomial `m ≥ 567` + kernel DP `30 ≤ m ≤ 566`) and `boundedPartCount 4 W + 2 * noOnePartCount (W + 13) ≤ partCount W` (`W = m - 12 ≥ 120`, polynomial `W ≥ 1077` + kernel DP `120 ≤ W ≤ 1076`), and closes `1 ≤ m ≤ 131` (and sharpness for `0 ≤ m ≤ 29`) via a single-pass streaming kernel DP.
- `GaussIdentity.lean`: proves Gauss's triangular-number identity `oddPartCount_eq_sum_triangular` via a finite beta-set 2-core and 2-quotient bijection, proves the exact length-shifted bijection `p_ou_ed_bw_eq_sum_oddPartLenGe`, and proves `noOnePartCount m ≤ partCount (m - 12)` for all `m ≥ 65`.
- `RatioTwoBW.lean`: combines `MasterBound`, `GaussIdentity`, and an exact half-weight bijection for `oddPartLenLtCount` to prove Conjecture 10.3 (second part) for `n ≥ 138` by one-to-one term matching, and closes `n = 23`, `n = 24`, and `25 ≤ n ≤ 137` by kernel DP.
- `MainTheorems.lean`: exports the unified `n`-parameterized public theorems and sharp boundary witnesses.
- `Questions.lean`: registers all seven settled questions for `#frontier` and `#frontier_json`.

## Verification commands

Run these commands from the repository root:

```bash
lake build TruthMines.ParitySeparatedPartitions.Questions
python3 tools/verify_lean.py --json TruthMines/ParitySeparatedPartitions/*.lean
python3 -B -m mining
python3 tools/check_records.py
python3 experiments/parity-separated-partitions/verify_conjectures.py
python3 -m unittest discover -s experiments/parity-separated-partitions -v
```
