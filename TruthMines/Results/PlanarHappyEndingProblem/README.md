# The Planar Happy Ending Problem (`TruthMines.Results.PlanarHappyEndingProblem`)

Pure-kernel Lean 4 formalization (`0 sorry`, `0` extra `axiom`, `0 native_decide`; standard axioms
`[propext, Classical.choice, Quot.sound]` only) of explicit upper bounds for the planar
Erdős–Szekeres convex polygon number $\mathrm{ES}(n)$ (OEIS A001197), led by **`ES(9) ≤ 1278`**
(`-230` points below Mojarrad & Vlachos 2016's `1508`), **`ES(10) ≤ 5144`** (`-501` points below
`5645`), **`ES(11) ≤ 19992`** (breaking the `20,000` threshold: `-1,317` points below `21,309` and
`-417` below `20,409`), direct projective subset-mask shift-block bounds for **`12 ≤ n ≤ 13`**
(**`ES(12) ≤ 78561`**, **`ES(13) ≤ 303296`**), and the all-`n ≥ 9` closed-form **shifted L-walk +
overlapping shift-block upper bound** (`erdos_szekeres_lwalk_overlapping_upper_bound`) subtracting
both $\lceil (n - 2)\binom{2n - 10}{n - 2} / \binom{n - 6}{2} \rceil$ on $D_n$ and
$\lceil \binom{2n - 10}{n - 3} / (n - 6) \rceil$ on $C_n$ (**`ES(14) ≤ 1172186`**,
**`ES(15) ≤ 4511665`**, **`ES(16) ≤ 17412932`**, ...).

## Main Machine-Checked Results

1. **Hereditary Cyclic Ferrers Convexity & Combined Dual LP Bounds (`n = 9, 10, 11`): `ES(9) ≤ 1278`, `ES(10) ≤ 5144`, `ES(11) ≤ 19992`**
   (`HereditaryCyclicCompression.lean`, `HereditaryNonagonBound.lean`, `HereditaryDecagonBound.lean`,
   `HendecagonCycleFramework.lean`, `HendecagonC11Trie.lean`, `HendecagonC11Part0.lean`..`Part5.lean`,
   `HendecagonD11Trie.lean`, `HendecagonD11Cert.lean`, `HendecagonES11UpperBound.lean`):
   - `cyclic_ccw_inConvexPosition`, `hereditary_cycle_missing_ge`,
     `verifyBalancedCycleTree_sound`, `verifyResidualCombinedTree_sound`: unifies balanced
     (`antitoneProfiles (n - 3) (n - 3)`) and residual (`allowedResidualProfiles n`) two-sided
     row-width profile encodings under `AdmissibleProfileSystem`, proves that any pairwise-distinct
     profile cycle whose triples have forced counterclockwise orientation across all six
     chronological permutations (adapting the six-permutation cyclic Ferrers orientation test of
     M. Schroeder, `10.5281/zenodo.22842891`, Sept 2026, while replacing $n \le 8$ branch-and-bound
     search trees with pure integer-weighted dual LPs) forces at least $m - (n - 1)$ missing
     profiles, and verifies nonagon and decagon bounds **`ES(9) ≤ 787 + 489 + 2 = 1278`**
     (`erdos_szekeres_9_le_1278`) and **`ES(10) ≤ 3200 + 1942 + 2 = 5144`**
     (`erdos_szekeres_10_le_5144`).
   - `hereditary_cycle_occ_le_10`, `dual_lp_cycles_bound`, `dual_lp_cycles_and_blocks_bound`,
     `balanced_11_le_11868`, `residual_11_le_8122`, `erdos_szekeres_11_le_19992`: scales hereditary
     cycle and `4`-cap block dual-LP verification to $n = 11$ via depth-4 16-ary integer-ID tries
     (`Trie4`), certifying `3,558` cycles on `C_11` (`12,870` states, max load `256`, weighted
     excess `256,581 ≥ 256 × 1,002` $\Rightarrow C_{11} \le 11{,}868$) and `733` cycles + `191`
     `4`-cap blocks on `D_11` (`8,437` states, max load `256`, weighted excess `80,640 = 256 × 315`
     $\Rightarrow D_{11} \le 8{,}122$), proving **`ES(11) ≤ 11,868 + 8,122 + 2 = 19,992`**.

2. **All-`n` Closed-Form Shifted L-Walk + Overlapping Shift-Block Upper Bound (`n ≥ 9`)**
   (`ShiftedLWalkCompression.lean`, `OverlappingShiftResidualBounds.lean`):
   - `shiftedLWalk_not_all_occupied`, `lwalk_cover_card_le`, `balanced_lwalk_upper_bound`,
     `erdos_szekeres_lwalk_overlapping_upper_bound`: constructs for every shift profile
     $a \in \mathrm{antitoneProfiles}(n - 7)(n - 3)$ an $n$-state hereditary convex cycle
     `shiftedLWalk n hn a` inside `antitoneProfiles (n - 3) (n - 3)` with pointwise overlap at most
     $n - 6$, proving for every integer $n \ge 9$:
     $$\mathrm{ES}(n) \le \binom{2n - 5}{n - 2} - \binom{2n - 8}{n - 3} + 2 - \left\lceil \frac{(n - 2)\binom{2n - 10}{n - 2}}{\binom{n - 6}{2}} \right\rceil - \left\lceil \frac{\binom{2n - 10}{n - 3}}{n - 6} \right\rceil.$$
   - Strictly sharpens `erdos_szekeres_overlapping_shift_upper_bound` for every $n \ge 9$, yielding
     **`ES(14) ≤ 1,172,186`** (`-2,356` below `1,174,542`), **`ES(15) ≤ 4,511,665`** (`-13,997`
     below `4,525,662`), and **`ES(16) ≤ 17,412,932`** (`-49,742` below `17,462,674`).

3. **Direct Projective Horizontal `4`-Cap Block Compression & Subset-Mask Shift-Block Bounds (`9 ≤ n ≤ 14`)**
   (`ProjectiveDirectBlockCompression.lean`, `SubsetMaskShiftCompression.lean`):
   - `projective_9_le_1382`, `erdos_szekeres_9_le_1384`: direct projective `4`-cap block compression
     over `Q_n` (`AvoidsCapAndGon n (n - 1)`).
   - `shift_thresholds_spec`, `verifyMaskShift_sound`: universal three-interval threshold recovery
     and `MaskTree` subset-mask quotient reduction on projective shift blocks, certifying
     **`erdos_szekeres_12_le_78561`** and **`erdos_szekeres_13_le_303296`** alongside retained
     `erdos_szekeres_10_le_5325`, `erdos_szekeres_11_le_20409`, and `erdos_szekeres_14_le_1174542`.

| $n$ | Mojarrad & Vlachos (2016) | Projective / shift (`PR #299`) | Current best (this package) | Total gain vs. 2016 |
| --- | --- | --- | --- | --- |
| $9$ | $1{,}508$ | $1{,}384$ | **$1{,}278$** (`erdos_szekeres_9_le_1278`) | **$-230$** |
| $10$ | $5{,}645$ | $5{,}325$ | **$5{,}144$** (`erdos_szekeres_10_le_5144`) | **$-501$** |
| $11$ | $21{,}309$ | $20{,}409$ | **$19{,}992$** (`erdos_szekeres_11_le_19992`) | **$-1{,}317$** |
| $12$ | $80{,}940$ | $78{,}561$ | **$78{,}561$** (`erdos_szekeres_12_le_78561`) | **$-2{,}379$** |
| $13$ | $308{,}960$ | $303{,}296$ | **$303{,}296$** (`erdos_szekeres_13_le_303296`) | **$-5{,}664$** |
| $14$ | $1{,}184{,}120$ | $1{,}174{,}542$ | **$1{,}172{,}186$** (`erdos_szekeres_14_le_1172186`) | **$-11{,}934$** |
| $15$ | $4{,}553{,}656$ | $4{,}525{,}662$ | **$4{,}511{,}665$** (`erdos_szekeres_15_le_4511665`) | **$-41{,}991$** |
| $16$ | $17{,}562{,}158$ | $17{,}462{,}674$ | **$17{,}412{,}932$** (`erdos_szekeres_16_le_17412932`) | **$-149{,}226$** |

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
- `OverlappingShiftResidualBounds.lean`: `C(n - 6, 2)` pointwise overlap bound on `C(2n - 10, n - 2)` residual shift blocks and the closed-form all-`n ≥ 8` upper bound (`erdos_szekeres_overlapping_shift_upper_bound`).
- `HereditaryCyclicCompression.lean`: strict cyclic orientation convexity theorem (`cyclic_ccw_inConvexPosition`), unified `AdmissibleProfileSystem`, hereditary cyclic Ferrers missing-profile theorem (`hereditary_cycle_missing_ge`), and pure-kernel `PascalTrie` / `ChunkTree` combined cycle + `4`-cap block dual LP verifiers (`verifyBalancedCycleTree_sound`, `verifyResidualCombinedTree_sound`).
- `HereditaryBalanced9Cert.lean`, `HereditaryResidual9Cert.lean`, `HereditaryNonagonBound.lean`: pure-kernel certificates proving `C_9 ≤ 787` (`balanced_9_le_787`), `D_9 ≤ 489` (`residual_9_le_489`), and **`ES(9) ≤ 1278`** (`erdos_szekeres_9_le_1278`).
- `HereditaryBalanced10Cert.lean`, `HereditaryResidual10Cert.lean`, `HereditaryDecagonBound.lean`: pure-kernel certificates proving `C_10 ≤ 3200` (`balanced_10_le_3200`), `D_10 ≤ 1942` (`residual_10_le_1942`), and **`ES(10) ≤ 5144`** (`erdos_szekeres_10_le_5144`).
- `ShiftedLWalkCompression.lean`: all-`n ≥ 9` shifted L-walk hereditary convex Ferrers cycle family (`shiftedLWalk`), `n - 6` pointwise overlap bound on `C_n`, and the sharpened closed-form upper bound (`erdos_szekeres_lwalk_overlapping_upper_bound`, `ES(15) ≤ 4511665`, `ES(16) ≤ 17412932`).
- `HendecagonCycleFramework.lean`, `HendecagonC11Trie.lean`, `HendecagonC11Part0.lean`..`HendecagonC11Part5.lean`, `HendecagonD11Trie.lean`, `HendecagonD11Cert.lean`, `HendecagonES11UpperBound.lean`: pure-kernel `Trie4` hereditary cycle and `4`-cap block dual-LP framework and certificates proving **`ES(11) ≤ 19992`**.
- `Statement.lean` / `Solution.lean`: claim specifications and proofs for the settled advances.
- `Questions.lean`: open conjectures (`PlanarHappyEndingHeptagonConjecture`, `ErdosSzekeresConvexPolygonConjecture`).
