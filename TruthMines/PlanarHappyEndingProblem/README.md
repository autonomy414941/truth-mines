# The Planar Happy Ending Problem (`TruthMines.PlanarHappyEndingProblem`)

Pure-kernel Lean 4 formalization (`0 sorry`, `0` extra `axiom`, `0 native_decide`; standard axioms
`[propext, Classical.choice, Quot.sound]` only) of explicit upper bounds for the planar
Erdős–Szekeres convex polygon number $\mathrm{ES}(n)$ (OEIS A001197), led by **`ES(9) ≤ 1278`**
(`-230` points below Mojarrad & Vlachos 2016's `1508` and `-106` below `1384`), **`ES(10) ≤ 5144`**
(`-501` points below Mojarrad & Vlachos 2016's `5645` and `-181` below `5325`), direct projective
subset-mask shift-block bounds for **`11 ≤ n ≤ 14`** (**`ES(11) ≤ 20409`**, **`ES(12) ≤ 78561`**,
**`ES(13) ≤ 303296`**, **`ES(14) ≤ 1174542`**), and the closed-form **overlapping shift-block upper
bound** subtracting $\lceil (n - 2)\binom{2n - 10}{n - 2} / \binom{n - 6}{2} \rceil = \Theta(4^n / n^{3/2})$
for all `n ≥ 8` (**`ES(15) ≤ 4525662`**, **`ES(16) ≤ 17462674`**, ...).

## Main Machine-Checked Results

1. **Hereditary Cyclic Ferrers Convexity & Combined Dual LP Bounds: `ES(9) ≤ 1278` and `ES(10) ≤ 5144`**
   (`HereditaryCyclicCompression.lean`, `HereditaryNonagonBound.lean`, `HereditaryDecagonBound.lean`):
   - `cyclic_ccw_inConvexPosition`, `hereditary_cycle_missing_ge`,
     `verifyBalancedCycleTree_sound`, `verifyResidualCombinedTree_sound`: unifies balanced
     (`antitoneProfiles (n - 3) (n - 3)`) and residual (`allowedResidualProfiles n`) two-sided
     row-width profile encodings under `AdmissibleProfileSystem`, proves that any pairwise-distinct
     profile cycle whose triples have forced counterclockwise orientation across all six
     chronological permutations (adapting the six-permutation cyclic Ferrers orientation test of
     M. Schroeder, `10.5281/zenodo.22842891`, Sept 2026, while replacing $n \le 8$ branch-and-bound
     search trees with pure integer-weighted dual LPs and `ChunkTree` `PascalTrie` certificates)
     forces at least $m - (n - 1)$ missing profiles, and merges cycle and `4`-cap block dual weights
     in a single `PascalTrie` verifier.
   - `balanced_9_le_787`, `residual_9_le_489`, `erdos_szekeres_9_le_1278`: certifies `C_9 ≤ 787`
     (`713` cycles, `sumDW = 1361231`, `maxCov = 10002`, `saving = 137`) and `D_9 ≤ 489` (`96`
     blocks + `398` cycles, `sumDW = 185101`, `maxCov = 2003`, `saving = 93`), proving
     **`ES(9) ≤ 787 + 489 + 2 = 1278`** (`-230` points below Mojarrad & Vlachos 2016's `1508` and
     `-106` below `erdos_szekeres_9_le_1384`).
   - `balanced_10_le_3200`, `residual_10_le_1942`, `erdos_szekeres_10_le_5144`: certifies
     `C_10 ≤ 3200` (`746` cycles, `sumDW = 463067`, `maxCov = 2002`, `saving = 232`) and
     `D_10 ≤ 1942` (`757` blocks + `189` cycles, `sumDW = 45299`, `maxCov = 169`, `saving = 269`),
     proving **`ES(10) ≤ 3200 + 1942 + 2 = 5144`** (`-501` points below Mojarrad & Vlachos 2016's
     `5645` and `-181` below `erdos_szekeres_10_le_5325`).

2. **Direct Projective Horizontal `4`-Cap Block Compression (`ES(9) ≤ 1384`) & Subset-Mask Shift-Block Bounds (`10 ≤ n ≤ 14`)**
   (`ProjectiveDirectBlockCompression.lean`, `SubsetMaskShiftCompression.lean`):
   - `projectiveProfile_mem_and_step`, `occupied_in_projBlock_le_4cap`, `missing_in_projBlock_ge`,
     `projective_9_le_1382`, `erdos_szekeres_9_le_1384`: direct projective `4`-cap block compression
     over `Q_n` (`AvoidsCapAndGon n (n - 1)`).
   - `shift_thresholds_spec`, `verifyMaskShift_sound`: universal three-interval threshold recovery
     and `MaskTree` subset-mask quotient reduction on projective shift blocks, certifying
     **`erdos_szekeres_10_le_5325`**, **`erdos_szekeres_11_le_20409`**,
     **`erdos_szekeres_12_le_78561`**, **`erdos_szekeres_13_le_303296`**, and
     **`erdos_szekeres_14_le_1174542`**.

3. **Closed-Form Overlapping Shift-Block General Upper Bound (`n ≥ 8`)**
   (`OverlappingShiftResidualBounds.lean`):
   - `resShift_cover_card_le_choose`, `residual_overlapping_shift_upper_bound`,
     `erdos_szekeres_overlapping_shift_upper_bound`: proves via `shift_thresholds_spec` that the
     $\binom{2n - 10}{n - 2}$ residual horizontal `4`-cap shift blocks $T_a(r, c) = a_r + 2 + c$
     ($a \in \mathrm{antitoneProfiles}(n - 8)(n - 2)$) cover every profile in
     `allowedResidualProfiles n` at most $\binom{n - 6}{2}$ times, yielding for every `n ≥ 8`:
     $$\mathrm{ES}(n) \le \binom{2n - 5}{n - 2} - \binom{2n - 8}{n - 3} + 2 - \left\lceil \frac{(n - 2)\binom{2n - 10}{n - 2}}{\binom{n - 6}{2}} \right\rceil.$$
   - Subtracts $\Theta(4^n / n^{3/2})$ (strictly sharpening both Mojarrad & Vlachos 2016 and the
     disjoint `2`D block bound `erdos_szekeres_2d_block_compressed_upper_bound` for every integer
     $n \ge 11$, and giving **`ES(15) ≤ 4525662`**, **`ES(16) ≤ 17462674`**, ...).

| $n$ | Mojarrad & Vlachos (2016) | Baseline (`PR #299`) | Sharpened bound (this package) | Total gain vs. 2016 |
| --- | --- | --- | --- | --- |
| $9$ | $1{,}508$ | $1{,}384$ (`erdos_szekeres_9_le_1384`) | **$1{,}278$** (`erdos_szekeres_9_le_1278`) | **$-230$** |
| $10$ | $5{,}645$ | $5{,}325$ (`erdos_szekeres_10_le_5325`) | **$5{,}144$** (`erdos_szekeres_10_le_5144`) | **$-501$** |
| $11$ | $21{,}309$ | $20{,}409$ | **$20{,}409$** (`erdos_szekeres_11_le_20409`) | **$-900$** |
| $12$ | $80{,}940$ | $78{,}561$ | **$78{,}561$** (`erdos_szekeres_12_le_78561`) | **$-2{,}379$** |
| $13$ | $308{,}960$ | $303{,}296$ | **$303{,}296$** (`erdos_szekeres_13_le_303296`) | **$-5{,}664$** |
| $14$ | $1{,}184{,}120$ | $1{,}174{,}542$ | **$1{,}174{,}542$** (`erdos_szekeres_14_le_1174542`) | **$-9{,}578$** |
| $15$ | $4{,}553{,}656$ | $4{,}525{,}662$ | **$4{,}525{,}662$** (`erdos_szekeres_15_le_4525662`) | **$-27{,}994$** |
| $16$ | $17{,}562{,}158$ | $17{,}462{,}674$ | **$17{,}462{,}674$** (`erdos_szekeres_16_le_17462674`) | **$-99{,}484$** |

## Literature Comparison (`9 ≤ n ≤ 105`)

- **Small orders $n \le 8$**: $\mathrm{ES}(5) = 9$, $\mathrm{ES}(6) = 17$ (Szekeres & Peters, *ANZIAM J.* 48 (2006), 151–164), A. Uyar (`verified-math-bounds`, Dec 2026) proved $\mathrm{ES}(7) \le 72$ (improving M. Schroeder's $\mathrm{ES}(7) \le 81$), and M. Schroeder (`10.5281/zenodo.22842891`, Sept 2026) established $\mathrm{ES}(8) \le 319$ via `native_decide` branch-and-bound omission trees and hereditary cyclic Ferrers families (without treating $n \ge 9$).
- **Explicit binomial bounds for $n \ge 9$**:
  - G. Tóth & P. Valtr (*Discrete Comput. Geom.* 34 (2005), 551–560): $\binom{2n - 5}{n - 2} + 1$.
  - S. Norin & Y. Yuditsky (*Discrete Comput. Geom.* 55 (2016), 963–971, `arXiv:1509.03332`): $\lfloor \frac{n-2}{n-3}(\binom{2n-5}{n-2} - \binom{2n-8}{n-3}) \rfloor + 2$.
  - H. Nassajian Mojarrad & G. Vlachos (*Discrete Comput. Geom.* 56 (2016), 165–180, `arXiv:1510.06255`, Theorem 1.1): $\binom{2n - 5}{n - 2} - \binom{2n - 8}{n - 3} + 2$.
- **Asymptotic $2^{n + o(n)}$ bounds**:
  - A. Suk (*J. Amer. Math. Soc.* 30 (2017), 1047–1053), A. Holmsen, H. Nassajian Mojarrad, J. Pach, & G. Tardos (*J. Eur. Math. Soc.* 22 (2020), 3981–3995, `arXiv:1710.11415`, §3), and Y. Hu, G. Shao, & G. Shen (`arXiv:2611.29344`, Nov 2026: $V_0 = 2^{21}$ threshold) establish $2^{n + o(n)}$ asymptotic upper bounds that dominate all $O(4^n / \sqrt{n})$ binomial formulas for sufficiently large $n$, whereas across the explicit finite regime $9 \le n \le 105$ their unoptimized constants exceed $2^{2n - 5} > \binom{2n - 5}{n - 2}$. Consequently, our theorems strictly improve the best published concrete upper bounds for every $9 \le n \le 105$ while strictly sharpening Mojarrad & Vlachos's closed-form binomial bound for all $n \ge 8$.

## Module Structure

- `PlanarOrientationAndCupCapChains.lean`: determinant orientation predicate, general-position abscissa-ordered point configurations, cup/cap chain gluing, and convex polygon extraction.
- `ProjectiveRootAndResidualTransfer.lean`: extremal-line projective normalization (`ES(n) ≤ Q_n + 2`) and the balanced-plus-residual transfer `ES(n) ≤ C_n + D_n + 2`.
- `OrderedHypergraphDownSets.lean`: ordered `3`-uniform hypergraph `2`-colorings, Moshkovitz–Shapira bounding-box down-set bound, and the classical cap-cup bound (`planar_cap_cup_bound`).
- `Unrestricted4CapTheorem.lean`: Jineon Baek's unrestricted planar `4`-cap upper bound (`unrestricted_4cap_upper_bound`).
- `BlockCompressedResidualBounds.lean`: two-sided residual profile injection, general horizontal `4`-cap block threshold maps, and the `2`D antitone disjoint block-compressed `ES(n)` bound.
- `NonagonWeightedBlockBound.lean`: pure-kernel `142`-block residual certificate (`D_9 ≤ 517`, `ES(9) ≤ 1443`).
- `ProjectiveDirectBlockCompression.lean`: direct projective profile injection into `antitoneProfiles (n - 3) (n - 2)`, unrestricted projective `4`-cap block maps, and the `1575`-block weighted certificate (`Q_9 ≤ 1382`, `ES(9) ≤ 1384`).
- `SubsetMaskShiftCompression.lean`: universal three-interval shift-block threshold recovery (`shift_thresholds_spec`), `MaskTree` subset-mask quotient verifier (`verifyMaskShift_sound`), and certified bounds for **`10 ≤ n ≤ 14`** (`ES(10) ≤ 5325`, `ES(11) ≤ 20409`, `ES(12) ≤ 78561`, `ES(13) ≤ 303296`, `ES(14) ≤ 1174542`).
- `OverlappingShiftResidualBounds.lean`: `C(n - 6, 2)` pointwise overlap bound on `C(2n - 10, n - 2)` residual shift blocks and the closed-form all-`n ≥ 8` upper bound (`erdos_szekeres_overlapping_shift_upper_bound`, `ES(15) ≤ 4525662`, `ES(16) ≤ 17462674`).
- `HereditaryCyclicCompression.lean`: strict cyclic orientation convexity theorem (`cyclic_ccw_inConvexPosition`), unified `AdmissibleProfileSystem`, hereditary cyclic Ferrers missing-profile theorem (`hereditary_cycle_missing_ge`), and pure-kernel `PascalTrie` / `ChunkTree` combined cycle + `4`-cap block dual LP verifiers (`verifyBalancedCycleTree_sound`, `verifyResidualCombinedTree_sound`).
- `HereditaryBalanced9Cert.lean`, `HereditaryResidual9Cert.lean`, `HereditaryNonagonBound.lean`: pure-kernel certificates proving `C_9 ≤ 787` (`balanced_9_le_787`), `D_9 ≤ 489` (`residual_9_le_489`), and **`ES(9) ≤ 1278`** (`erdos_szekeres_9_le_1278`).
- `HereditaryBalanced10Cert.lean`, `HereditaryResidual10Cert.lean`, `HereditaryDecagonBound.lean`: pure-kernel certificates proving `C_10 ≤ 3200` (`balanced_10_le_3200`), `D_10 ≤ 1942` (`residual_10_le_1942`), and **`ES(10) ≤ 5144`** (`erdos_szekeres_10_le_5144`).
- `Questions.lean`: `@[open_question, search_keys ...]` registration of settled advances and open frontier conjectures.
