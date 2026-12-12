# The Planar Happy Ending Problem (`TruthMines.PlanarHappyEndingProblem`)

Pure-kernel Lean 4 formalization (`0 sorry`, `0` extra `axiom`, `0 native_decide`; standard axioms
`[propext, Classical.choice, Quot.sound]` only) of explicit upper bounds for the planar
Erdős–Szekeres convex polygon number $\mathrm{ES}(n)$ (OEIS A001197), led by **`ES(9) ≤ 1384`**
(`-124` points below Mojarrad & Vlachos 2016's `1508`), direct projective subset-mask shift-block
bounds for **`10 ≤ n ≤ 14`** (**`ES(10) ≤ 5325`**, **`ES(11) ≤ 20409`**, **`ES(12) ≤ 78561`**,
**`ES(13) ≤ 303296`**, **`ES(14) ≤ 1174542`**), and the closed-form **overlapping shift-block upper
bound** subtracting $\lceil (n - 2)\binom{2n - 10}{n - 2} / \binom{n - 6}{2} \rceil = \Theta(4^n / n^{3/2})$
for all `n ≥ 8` (**`ES(15) ≤ 4525662`**, **`ES(16) ≤ 17462674`**, ...).

## Main Machine-Checked Results

1. **Direct Projective Horizontal `4`-Cap Block Compression & Sharpened Nonagon Bound: `ES(9) ≤ 1384`**
   (`ProjectiveDirectBlockCompression.lean`):
   - `projectiveProfile_mem_and_step`, `projectiveProfile_injective`, `occupied_in_projBlock_le_4cap`,
     `missing_in_projBlock_ge`: applies two-sided `(aLabQ, bLab)` row-width profile encoding and
     Jineon Baek's unrestricted `4`-cap bound (`unrestricted_4cap_upper_bound`) directly to the
     unified projective non-root class `Q_n` (`AvoidsCapAndGon n (n - 1)` inside
     `antitoneProfiles (n - 3) (n - 2)` of cardinality $\binom{2n - 5}{n - 2}$), compressing 100%
     of `Q_n` instead of leaving `C_n = C(2n - 6, n - 3)` uncompressed.
   - `projective_9_le_1382`, `erdos_szekeres_9_le_1384`: pure-kernel `1575`-block integer-weighted
     LP dual certificate (`sumW = 238319`, `maxCov = 5007`,
     $7 \times 238{,}319 = 1{,}668{,}233 > 1{,}667{,}331 = 333 \times 5{,}007$) proving
     $Q_9 \le 1{,}716 - 334 = 1{,}382$ and **`ES(9) ≤ 1384`**, improving Nassajian Mojarrad &
     Vlachos (*Discrete Comput. Geom.* 56 (2016), 165–180, Theorem 1.1; cited as the current
     `n = 9` record in Aichholzer et al., `arXiv:2603.05339`, March 2026, Lemma 10, p. 13:
     `1508`) by **`124` points** and sharpening `erdos_szekeres_9_le_1443` (`1443`) by **`59`
     points**.

2. **Three-Interval Threshold Recovery & Subset-Mask Quotient Shift-Block Bounds (`10 ≤ n ≤ 14`)**
   (`SubsetMaskShiftCompression.lean`):
   - `shift_thresholds_spec`, `verifyMaskShift_sound`: proves that for projective shift blocks
     $T_a(r, c) = a_r + c$ ($a \in \mathrm{antitoneProfiles}(n - 5)(n - 2)$) weighted by interior
     value-occurrence signatures (`MaskTree` of depth $n - 6$), total weight over all shift blocks
     has exact stars-and-bars fiber count $\binom{n - 1}{p + 1}$ per popcount-$p$ signature while
     pointwise coverage over all $\binom{2n - 5}{n - 2}$ profiles factors through the
     $2^{n - 4}$-element interior value signature of $w$.
   - Certifies in pure Lean 4 kernel **`erdos_szekeres_10_le_5325`**,
     **`erdos_szekeres_11_le_20409`**, **`erdos_szekeres_12_le_78561`**,
     **`erdos_szekeres_13_le_303296`**, and **`erdos_szekeres_14_le_1174542`**.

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

| $n$ | Mojarrad & Vlachos (2016) | Disjoint 2D / residual (`PR #184`) | Sharpened bound (this package) | Total gain vs. 2016 |
| --- | --- | --- | --- | --- |
| $9$ | $1{,}508$ | $1{,}443$ (`erdos_szekeres_9_le_1443`) | **$1{,}384$** (`erdos_szekeres_9_le_1384`) | **$-124$** |
| $10$ | $5{,}645$ | $5{,}573$ (`erdos_szekeres_10_le_5573`) | **$5{,}325$** (`erdos_szekeres_10_le_5325`) | **$-320$** |
| $11$ | $21{,}309$ | $21{,}219$ (`erdos_szekeres_11_le_21219`) | **$20{,}409$** (`erdos_szekeres_11_le_20409`) | **$-900$** |
| $12$ | $80{,}940$ | $80{,}830$ (`erdos_szekeres_12_le_80830`) | **$78{,}561$** (`erdos_szekeres_12_le_78561`) | **$-2{,}379$** |
| $13$ | $308{,}960$ | $308{,}102$ (`erdos_szekeres_13_le_308102`) | **$303{,}296$** (`erdos_szekeres_13_le_303296`) | **$-5{,}664$** |
| $14$ | $1{,}184{,}120$ | $1{,}183{,}028$ | **$1{,}174{,}542$** (`erdos_szekeres_14_le_1174542`) | **$-9{,}578$** |
| $15$ | $4{,}553{,}656$ | $4{,}552{,}291$ | **$4{,}525{,}662$** (`erdos_szekeres_15_le_4525662`) | **$-27{,}994$** |
| $16$ | $17{,}562{,}158$ | $17{,}552{,}638$ | **$17{,}462{,}674$** (`erdos_szekeres_16_le_17462674`) | **$-99{,}484$** |

## Literature Comparison (`9 ≤ n ≤ 105`)

- **Small orders $n \le 8$**: $\mathrm{ES}(5) = 9$, $\mathrm{ES}(6) = 17$ (Szekeres & Peters, *ANZIAM J.* 48 (2006), 151–164), A. Uyar (`verified-math-bounds`, Dec 2026) proved $\mathrm{ES}(7) \le 72$ (improving M. Schroeder's $\mathrm{ES}(7) \le 81$), and M. Schroeder (`10.5281/zenodo.22842891`, 2026) established $\mathrm{ES}(8) \le 319$ (without concrete bounds for $n \ge 9$).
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
- `ProjectiveDirectBlockCompression.lean`: direct projective profile injection into `antitoneProfiles (n - 3) (n - 2)`, unrestricted projective `4`-cap block maps, and the `1575`-block weighted certificate proving `Q_9 ≤ 1382` and **`ES(9) ≤ 1384`**.
- `SubsetMaskShiftCompression.lean`: universal three-interval shift-block threshold recovery (`shift_thresholds_spec`), `MaskTree` subset-mask quotient verifier (`verifyMaskShift_sound`), and certified bounds for **`10 ≤ n ≤ 14`** (`ES(10) ≤ 5325`, `ES(11) ≤ 20409`, `ES(12) ≤ 78561`, `ES(13) ≤ 303296`, `ES(14) ≤ 1174542`).
- `OverlappingShiftResidualBounds.lean`: `C(n - 6, 2)` pointwise overlap bound on `C(2n - 10, n - 2)` residual shift blocks and the closed-form all-`n ≥ 8` upper bound (`erdos_szekeres_overlapping_shift_upper_bound`, `ES(15) ≤ 4525662`, `ES(16) ≤ 17462674`).
- `Questions.lean`: `@[open_question, search_keys ...]` registration of settled advances and open frontier conjectures.
