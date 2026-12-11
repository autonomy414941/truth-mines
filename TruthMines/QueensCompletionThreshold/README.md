# Asymptotic Upper Bound `qc(n) < 0.212 n` and the Five-Eighths `L∞`-Moment Lower Bound for the `n`-Queens Completion Threshold

This package establishes and machine-checks in pure-kernel Lean 4 (`0` `sorry`, `0` `native_decide`, standard axioms only) a new asymptotic upper bound on the **`n`-queens completion threshold** `qc(n)` (`queensCompletionThreshold n`), improving Hugo Møller Nielsen's June 2026 record `qc(n) < 0.216 n` (`arXiv:2606.24400v1`, Theorem 2) and Glock, Munhá Correia, Sudakov, and Vukadinović's bound `qc(n) ≤ 0.241 n` (2022) down to

$$\operatorname{qc}(n) < \frac{53}{250}\,n = 0.212\,n \quad \text{for all } n \ge 2{,}500{,}000.$$

## Mathematical Summary

1. **Exact `L∞`-Moment Reduction for Central-Box Line Weightings**:
   Placing *any* full `m`-queens configuration $Q_m \subseteq \{0, \dots, m - 1\}^2$ shifted by $(s, s)$ into the center of an odd board $n = 2s + m$ and applying integer-scaled W-wave / tent line weights of rational slope $\alpha = A / B$ (`α = 33 / 10` at scale $M = 20(n - 1)$) covers all four outer unattacked quadrants identically via the triangle inequality $|2a - c| + |2b - c| \ge 2|a - b|$.
   Zeroing out the $m$ occupied diagonals and $m$ occupied anti-diagonals reduces the total line weight via $|c - r| + |r + c - (m - 1)| = 2\max(|2r - (m - 1)|, |2c - (m - 1)|)$ to an explicit quadratic function of the centered `L∞` moment
   $$\kappa(Q_m) := \frac{1}{m^2} \sum_{(r, c) \in Q_m} \max\big(|2r - (m - 1)|,\; |2c - (m - 1)|\big),$$
   yielding the threshold $t_*(\kappa) = \frac{3 - \sqrt{8(1 - \kappa)}}{1 + 8\kappa}$. Glock et al.'s `2`-segment knight configuration has $\kappa = 2/3$, giving Nielsen's threshold $\frac{9 - \sqrt{24}}{19} \approx 0.215843 < 0.216$.

2. **Pólya Modular-Knight Blowup (`κ = 320 / 507`)**:
   We prove Pólya's lexicographic product theorem for `n`-queens configurations (`isFullQueensConfig_polyaProduct`): for any full `L`-queens configuration `T` and any $k = 6q + 1$, replacing each queen $(A, B) \in T$ by the modular knight block $\{(Ak + r,\; Bk + (2r \bmod k)) : 0 \le r < k\}$ produces a valid full $(Lk)$-queens configuration.
   Applying this blowup to the optimal `13`-queens template
   $$T_{13} = \{(0, 0), (1, 11), (2, 8), (3, 6), (4, 3), (5, 9), (6, 2), (7, 4), (8, 10), (9, 7), (10, 5), (11, 12), (12, 1)\}$$
   (`queensLinfMoment 13 T₁₃ = 106`) yields an infinite family of full $(13(6q + 1))$-queens configurations with exact moment $3840 q^2 + 1280 q + 106$, achieving $\lim_{q \to \infty} \kappa(T_{13} \otimes S_{6q+1}) = \frac{320}{507} \approx 0.6311637$ and threshold $t_*(320 / 507) = \frac{1521 - 26\sqrt{1122}}{3067} \approx 0.2119651 < \frac{53}{250} = 0.212$. A two-line border weight lift extends non-completability from odd boards $n - 1$ to even boards $n$.

3. **Universal Five-Eighths `L∞`-Moment Lower Bound**:
   Using the pointwise identity $2\max(|2r - (m - 1)|, |2c - (m - 1)|) = |2r - (m - 1)| + |2c - (m - 1)| + 2\min(|c - r|, |r + c - (m - 1)|)$ together with diagonal/anti-diagonal layer-cake double counting, we prove (`five_eighths_linf_moment_lower_bound`) that *every* full `m`-queens configuration $Q$ satisfies
   $$5 m^2 \le 8 \sum_{(r, c) \in Q} \max\big(|2r - (m - 1)|,\; |2c - (m - 1)|\big) + 5,$$
   establishing $\liminf_{m \to \infty} \kappa(Q) \ge 5 / 8 = 0.625$ and showing that the slope-$\alpha$ central-box tent/W-wave weighting template cannot cross below $t_*(5 / 8) = \frac{3 - \sqrt{3}}{6} \approx 0.211325$ (this bounds the tent/W-wave family via $\kappa(Q)$, without bounding arbitrary non-tent line covers or fractional completions).

## Module Architecture

| Module | Contents |
| --- | --- |
| `Basic.lean` | Definitions of `QueensAttack`, `IsPartialQueensConfig`, `IsFullQueensConfig`, `IsCompletableQueensConfig`, and `queensCompletionThreshold`, witness upper-bound lemma, and small-board sanity checks (`qc(4) = 0`, `1 ≤ qc(5)`) |
| `LineWeighting.lean` | Integer-scaled line-weighting non-completability criterion (`not_completable_of_line_weighting`) and universal five-eighths `L∞`-moment lower bound (`five_eighths_linf_moment_lower_bound`) |
| `PolyaProductQueens.lean` | General Pólya modular-knight product theorem (`isFullQueensConfig_polyaProduct`), `concentricThirteenTemplate`, and exact moment polynomial (`queensLinfMoment_polyaThirteen`) |
| `AsymptoticUpperBound.lean` | Four-quadrant W-wave/tent coverage (`tentWave_covers_unattacked_odd`), discrete weight summation (`oddBoard_totalWeight_bound`), odd-to-even border lift (`not_completable_succ_of_line_weighting_slack`), and unconditional `qc(n) < (53 / 250) n` bounds (`queensCompletionThreshold_lt_fiftyThree_over_twoHundredFifty_of_ge`, `eventually_queensCompletionThreshold_lt_fiftyThree_over_twoHundredFifty`) |
| `Questions.lean` | `@[open_question]` frontier entries for the settled `0.212 n` bound, `5 / 8` `L∞`-moment lower bound, Pólya product theorem, and open sub-`0.20 n` and limit-existence problems |

## References

* F. Nauck (1850), *Briefwechsel mit allen für alle*, Illustrirte Zeitung 15(377), 182.
* I. P. Gent, C. Jefferson, and P. Nightingale (2017), *Complexity of n-queens completion*, J. Artif. Intell. Res. 59:815–848.
* S. Glock, D. Munhá Correia, B. Sudakov, and I. Vukadinović (2022), *On the n-queens completion threshold* (`n / 60 ≤ qc(n) ≤ 0.241 n`).
* H. M. Nielsen (2026), *Improved asymptotic upper bound on the n-queens completion threshold*, `arXiv:2606.24400v1` (`qc(n) < 0.216 n`).
