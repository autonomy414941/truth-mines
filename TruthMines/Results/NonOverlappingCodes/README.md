# Non-Overlapping Codes (`TruthMines.Results.NonOverlappingCodes`)

Pure-kernel Lean 4 formalization of advances on **non-overlapping (cross-bifix-free) codes**
over finite alphabets (`math.IT` / `math.CO`), organized into five main themes (`6` settled
`Claim.*` theorems in [`Statement.lean`](Statement.lean) / [`Solution.lean`](Solution.lean), plus `2` open questions in [`Questions.lean`](Questions.lean); internal definitions and proofs remain in namespace `TruthMines.NonOverlappingCodes`):

1. **Exact Least Alphabet Threshold $q_0(n)$ for Blackburn's Conjecture (Chee Open Problem 1)**:
   Resolves Open Problem 1 of Yeow Meng Chee (*"A Proof of Blackburn's Conjecture on
   Non-Overlapping Codes"*, `arXiv:2611.28776`, Section IV) by determining the exact least integer
   $q_0(n) \ge 2$ such that the maximum size $S_n(q)$ of an $n$-letter non-overlapping code over a
   $q$-letter alphabet equals Blackburn's construction bound
   $B_n(q) = \max_{1 \le s < q} s (q - s)^{n - 1}$ for every $q \ge q_0(n)$:
   - $q_0(2) = q_0(3) = q_0(4) = 2$,
   - $q_0(n) = n \bigl(\lfloor n / 2 \rfloor - 2\bigr) + \lceil n / 2 \rceil + 1$ for every
     $n \ge 5$ (i.e., $\frac{1}{2} n^2 - \frac{3}{2} n + 1$ for even $n \ge 6$ and
     $\frac{1}{2} n^2 - 2 n + \frac{3}{2}$ for odd $n \ge 5$), sharpening the quadratic asymptotic
     threshold $q_0(n) = n^2 / 2 + O(n)$ of Peng and Wu (`https://doi.org/10.5281/zenodo.24590143`)
     to an exact closed form for every $n \ge 2$.

2. **General All-$n$ Sub-Threshold Multi-Band Dichotomy and Quadratic Bounds on $|\mathcal{E}_n|$
   (Chee Open Problem 2)**:
   Advances Open Problem 2 of Chee (`arXiv:2611.28776`, Section IV: determine all pairs $(q, n)$
   with $S_n(q) > B_n(q)$) for general block length $n$ (`SubThresholdBands.lean`):
   - **Initial exceptional band**: for every $n \ge 5$ and $2 \le q \le n - 2$, $S_n(q) > B_n(q)$
     (`maxNonOverlappingCard_gt_blackburnBound_of_le_sub_two`).
   - **Higher exceptional bands**: for every $n \ge 6$, $2 \le b \le \lfloor n / 2 \rfloor - 1$, and
     $b n - \lfloor n / 2 \rfloor \le q \le b(n - 1) - 1$, $S_n(q) > B_n(q)$
     (`maxNonOverlappingCard_gt_blackburnBound_of_band`; note that while the upper endpoint
     $b(n - 1) - 1$ meets the $b$-th plateau below, the general lower endpoint
     $b n - \lfloor n / 2 \rfloor$ is a sufficient single-word-shift window rather than always
     sharp, as seen at $b = 2$ where $q = 13$ for $n = 9$ and $q = 14$ for $n = 10$ are also
     exceptional).
   - **Sub-threshold Blackburn-optimal plateaus**: for every $n \ge 6$,
     $1 \le b \le \lfloor n / 2 \rfloor - 2$, and
     $b(n - 1) \le q \le \min\bigl(b(n + 1), (b + 1)(n - 2) - 1\bigr)$, one has $q < q_0(n)$ and yet
     $S_n(q) = B_n(q)$ (`maxNonOverlappingCard_eq_blackburnBound_of_plateau`; in particular,
     specializing to $b = 1$, $q = n - 1$ gives $S_n(n - 1) = B_n(n - 1)$, showing the initial
     exceptional band $2 \le q \le n - 2$ is sharp).
   - **Two-sided quadratic sandwich**: the exceptional alphabet set
     $\mathcal{E}_n = \{q \ge 2 : S_n(q) > B_n(q)\}$ (`exceptionalAlphabets n`) satisfies
     $$(n - 3) + \frac{(\lfloor n / 2 \rfloor - 2)(\lfloor n / 2 \rfloor - 1)}{2}
       \;\le\; |\mathcal{E}_n|
       \;\le\; q_0(n) - 2 - \sum_{b = 1}^{\lfloor n / 2 \rfloor - 2} \min(2b + 1, n - b - 2)$$
     for all $n \ge 6$ (`card_exceptionalAlphabets_bounds`), establishing
     $\frac{1}{8} n^2 + O(n) \le |\mathcal{E}_n| \le \frac{7}{24} n^2 + O(n)$.

3. **Exact Asymptotic Exceptional Alphabet Density $\lim_{n \to \infty} |\mathcal{E}_n| / n^2 = 1 / 6$
   (Settling `CheeExceptionalAlphabetDensityQuestion`)**:
   Resolves the asymptotic density question for Chee's Open Problem 2
   (`MultiWordShiftLowerBound.lean`, `ExceptionalDensity.lean`) by sharpening both the lower and
   upper sub-threshold phase boundaries inside each period $[(b - 1)(n - 1),\, b(n - 1) - 1]$ to the
   parabolic transition $(b - 1)(n - 1) + \sqrt{2 b n}$:
   - **Wide multi-word-shift exceptional bands**: shifting
     $k = \bigl\lfloor (b(n - 1) - q)(q - b) / n \bigr\rfloor$ length-$2$ words (`multiWordShiftProfile`)
     and bounding the recurrence $r_i = a r_{i - 1} + k r_{i - 2}$ via a pure-rational Binet lower bound
     proves $S_n(q) > B_n(q)$ for every $n \ge 6$, $\lfloor \sqrt{n} \rfloor + 2 \le b \le \lfloor n / 2 \rfloor - 1$,
     and $(b - 1)(n - 1) + \lfloor \sqrt{2 b n} \rfloor + 3 \lfloor \sqrt{n} \rfloor \le q \le b(n - 1) - 1$
     (`maxNonOverlappingCard_gt_blackburnBound_of_sqrtBand`).
   - **Extended sub-threshold Blackburn plateaus**: a three-regime partition-profile upper bound
     (skewed excess for $r_1 \le b - 1$, negative-definite multi-level `cumS`/`cumT` quadratic form
     collapse for $r_1 = b$, and parameterized overlap-free root-tail bound at $\lambda = (q - b - 1) / q$
     for $b + 1 \le r_1 \le l_1$) proves $q < q_0(n)$ and $S_n(q) = B_n(q)$ whenever $n \ge 6$,
     $4 \lfloor \sqrt{n} \rfloor + 12 \le b \le \lfloor n / 2 \rfloor - 1$, $(b - 1)(n - 1) \le q$, and
     $q + 3 \lfloor \sqrt{n \lfloor \sqrt{n} \rfloor + 1} \rfloor + 6 \le (b - 1)(n - 1) + \lfloor \sqrt{2 b n} \rfloor$
     (`maxNonOverlappingCard_eq_blackburnBound_of_sqrtPlateau`).
   - **Explicit two-sided $n^2 / 6$ bounds and exact $1 / 6$ limit**: pure-$\mathbb{N}$ Fubini lattice
     summation of $\sum_{b = 1}^{\lfloor n / 2 \rfloor - 1} \lfloor \sqrt{2 b n} \rfloor$
     (`three_mul_sum_sqrt_bounds`) yields
     $$\frac{n^2}{6} - 5 n \bigl(\lfloor \sqrt{n} \rfloor + 1\bigr)
       \;\le\; |\mathcal{E}_n|
       \;\le\; \frac{n^2}{6} + 9 n \bigl(\lfloor \sqrt{n \lfloor \sqrt{n} \rfloor + 1} \rfloor + 1\bigr)$$
     for all $n \ge 6$ (`card_exceptionalAlphabets_sixth_bounds`), whence
     $\lim_{n \to \infty} |\mathcal{E}_n| / n^2 = 1 / 6$ (`tendsto_exceptionalAlphabets_density`,
     `cheeExceptionalAlphabetDensityQuestion_proved`).

4. **Complete All-Alphabet Classifications of $S_7(q)$, $S_8(q)$, $S_9(q)$, and $S_{10}(q)$
   (Chee Open Problem 2 for $n \le 10$)**:
   Determines $S_n(q)$ for every alphabet size $q \ge 2$ at $n \in \{7, 8, 9, 10\}$
   (`maxNonOverlappingCard_7_eq`, `maxNonOverlappingCard_8_eq`, `maxNonOverlappingCard_9_eq`,
   `maxNonOverlappingCard_10_eq`) and characterizes all exceptional alphabets where
   $S_n(q) > B_n(q)$:
   - $n = 7$ ($q_0(7) = 12$, 2 bands, 6 exceptions): $\mathcal{E}_7 = \{2, 3, 4, 5, 10, 11\}$,
   - $n = 8$ ($q_0(8) = 21$, 3 bands, 8 exceptions): $\mathcal{E}_8 = \{2, 3, 4, 5, 6, 12, 13, 20\}$,
   - $n = 9$ ($q_0(9) = 24$, 3 bands, 10 exceptions):
     $\mathcal{E}_9 = \{2, 3, 4, 5, 6, 7, 13, 14, 15, 23\}$ (`exceptionalAlphabets_9_eq`),
   - $n = 10$ ($q_0(10) = 36$, 4 bands, 14 exceptions):
     $\mathcal{E}_{10} = \{2, 3, 4, 5, 6, 7, 8, 14, 15, 16, 17, 25, 26, 35\}$
     (`exceptionalAlphabets_10_eq`).

   *Supporting infrastructure (`HalfHorizonDuality.lean`)*: for any $n \ge 4$, the dynamic-programming
   upper bound `halfHorizonDP n F.l F.r` depends only on the first $\lfloor n / 2 \rfloor$ levels
   $(l_1, r_1), \dots, (l_{\lfloor n / 2 \rfloor}, r_{\lfloor n / 2 \rfloor})$, while the half-horizon
   bilinear duality identity (`halfHorizon_duality_identity`) expresses the gap
   `halfHorizonDP n F.l F.r - F.size` as the sum of nonnegative post-horizon complementary-slackness
   deficits across levels $\lfloor n / 2 \rfloor + 1 \le j \le n - 1$ (linear in the upper-half counts
   `F.l j` and `F.r j`), yielding `profile_size_le_halfHorizonDP` together with the concave-quadratic
   maximizer (`evalQuadInt`, `maxQuadRange`, `le_maxQuadRange`) used by the $n = 9, 10$ verifiers.
   In comparison with prior work, Stanovnik, Moškon, and Mraz (`arXiv:2307.12593`, Table 1)
   previously tabulated exact $S_n(q)$ values computationally for small fixed alphabets
   $q \in \{2, 3, 4, 5, 6\}$ across $n \in \{3, \dots, 16\}$ (and binary $q = 2$ up to $n = 29$);
   for $n \in \{9, 10\}$, our formalization provides machine-checked confirmation at $2 \le q \le 6$
   and newly determines $S_9(q)$ and $S_{10}(q)$ for all $q \ge 7$ (including all higher exceptional
   bands and sub-threshold plateaus below $q_0(9) = 24$ and $q_0(10) = 36$), while Chee
   (`arXiv:2611.28776`) settled $S_n(q) = B_n(q)$ for sufficiently large $q$ and posed Open Problem 2
   (*"determine all pairs $(q, n)$ with $S_n(q) > B_n(q)$"*) without establishing general
   sub-threshold bands/plateaus or all-$q$ classifications for $n = 9, 10$.

5. **Boundary-Aware $K = 3$ Dyadic Tail Bound and Six Improved Binary Upper Bounds ($30 \le n \le 35$)**:
   Establishes the $K = 3$ boundary-aware dyadic tail lower bound
   $$T(\rho) \ge \frac{19}{32}\,\rho\,(m \rho^n - b) \qquad (n \ge 10,\ \rho \ge 1/2)$$
   (`tail_ge_nineteen_thirtyseconds`), sharpening Lemma 11 of Simon R. Blackburn (*"An upper bound
   on non-overlapping codes"*, `arXiv:2611.21913v1`), $T(\rho) \ge \frac{1}{2}\,\rho\,(m \rho^n - b)$,
   and proving six improved upper bounds on binary non-overlapping codes for $30 \le n \le 35$:

   | Block length $n$ | Best known lower bound | Previous upper bound | New proved upper bound | Lean theorem |
   | :--- | ---: | ---: | ---: | :--- |
   | $30$ | $7{,}555{,}935$ | $11{,}190{,}039$ | **$10{,}887{,}222$** | `maxBinaryNonOverlapping_30_le` |
   | $31$ | $14{,}564{,}533$ | $21{,}644{,}022$ | **$21{,}060{,}859$** | `maxBinaryNonOverlapping_31_le` |
   | $32$ | $28{,}074{,}040$ | $41{,}909{,}716$ | **$40{,}785{,}147$** | `maxBinaryNonOverlapping_32_le` |
   | $33$ | $54{,}114{,}452$ | $81{,}232{,}962$ | **$79{,}061{,}627$** | `maxBinaryNonOverlapping_33_le` |
   | $34$ | $104{,}308{,}960$ | $157{,}602{,}775$ | **$153{,}405{,}402$** | `maxBinaryNonOverlapping_34_le` |
   | $35$ | $201{,}061{,}985$ | $306{,}044{,}776$ | **$297{,}921{,}980$** | `maxBinaryNonOverlapping_35_le` |

## Module Structure

- `Basic.lean`: Word-level (`List (Fin q)`) and function-level (`Fin n → Fin q`) definitions of
  non-overlapping codes, Blackburn's construction `blackburnCode` and bound `blackburnBound`, and
  complete forward/converse equivalence with `FeasibleProfile q n` (`NestedPartition`,
  `exists_code_of_feasibleProfile`, `exists_feasibleProfile_ge_card`).
- `SkewedAndThresholdLowerBound.lean`: Closed-form definition of `blackburnThreshold n`, exact
  verification for $2 \le n \le 4$ and $n = 5$ ($q \ge 4$), single-word-shift witness proving
  $S_n(q_0(n) - 1) > B_n(q_0(n) - 1)$ for all $n \ge 5$, and cumulative-excess bounds covering the
  skewed ($a \ge (n - 2) b$) and near-skewed ($(n - 3) b \le a < (n - 2) b$, $q \ge q_0(n)$)
  profile regimes.
- `ExactAlphabetThreshold.lean`: Finite polynomial root-tail identity, overlap-free window upper
  bound $M \le (n - 2) t^{n - 1} (1 - t)$, telescoping rational ceiling in the deep-moderate
  regime ($b \le a \le (n - 3) b - 1$), and main theorems `exact_blackburn_threshold` and
  `isLeast_blackburnThreshold`.
- `SmallLengthClassifications.lean`: Exact symbolic eliminations of $l_4, \dots, l_{n - 1}$ into
  closed-form piecewise quadratics in $l_3$ and pure-kernel classifications of $S_7(q)$ and
  $S_8(q)$ for all $q \ge 2$.
- `BinaryUpperBounds.lean`: Continuous `RealBinaryProfile n`, level-$(n - 1)$ balancing,
  algebraic root localization $1/2 < \rho \le n / (2(n - 1))$, boundary-aware $K = 3$ dyadic
  matrices `w0_128`, `w2_128`, `w3_128`, `tail_ge_nineteen_thirtyseconds`, and pure-`ℕ`
  256-interval certificates for $30 \le n \le 35$.
- `SubThresholdBands.lean`: General all-$n$ sub-threshold multi-band dichotomy (`exceptionalAlphabets`,
  `maxNonOverlappingCard_gt_blackburnBound_of_le_sub_two`,
  `maxNonOverlappingCard_gt_blackburnBound_of_band`,
  `maxNonOverlappingCard_eq_blackburnBound_of_plateau`,
  `card_exceptionalAlphabets_bounds`).
- `MultiWordShiftLowerBound.lean`: Multi-word level-2 shift construction (`multiWordShiftProfile`),
  rational Binet lower bound (`multiWordShiftR_ge_rat_pow`), two-sided Bernoulli unimodality of
  `blackburnBound`, and wide parabolic sub-threshold exceptional bands
  (`maxNonOverlappingCard_gt_blackburnBound_of_sqrtBand`).
- `ExceptionalDensity.lean`: Three-regime extended sub-threshold Blackburn plateaus
  (`maxNonOverlappingCard_eq_blackburnBound_of_sqrtPlateau`), pure-`ℕ` Fubini lattice summation of
  $\sum_{b = 1}^{\lfloor n / 2 \rfloor - 1} \lfloor \sqrt{2 b n} \rfloor$ (`three_mul_sum_sqrt_bounds`),
  explicit two-sided $n^2 / 6$ bounds (`card_exceptionalAlphabets_sixth_bounds`), and exact
  asymptotic limit $\lim_{n \to \infty} |\mathcal{E}_n| / n^2 = 1 / 6$
  (`tendsto_exceptionalAlphabets_density`).
- `HalfHorizonDuality.lean`: Supporting half-horizon bilinear duality infrastructure
  (`halfHorizon_duality_identity`, `profile_size_le_halfHorizonDP`) and shared concave-quadratic
  maximizer (`evalQuadInt`, `maxQuadRange`, `le_maxQuadRange`) for `n = 9, 10`.
- `Length9Classifications.lean`: Strict pure-`ℕ` concave-quadratic bisection verifier and complete
  all-alphabet classification of $S_9(q)$ (`maxNonOverlappingCard_9_eq`,
  `maxNonOverlappingCard_9_gt_blackburnBound_iff`, `exceptionalAlphabets_9_eq`).
- `Length10Classifications.lean`: Separable 1D-quadratic slope-cancelled 3D bisection verifier and
  complete all-alphabet classification of $S_{10}(q)$ (`maxNonOverlappingCard_10_eq`,
  `maxNonOverlappingCard_10_gt_blackburnBound_iff`, `exceptionalAlphabets_10_eq`).
- `Statement.lean` and `Solution.lean`: Package entry points declaring the core definitions
  (`Overlaps`, `IsNonOverlapping`, `IsNonOverlappingCode`, `allWords`,
  `decidableIsNonOverlappingCode`, `maxNonOverlappingCard`, `blackburnBound`,
  `blackburnThreshold`, `exceptionalAlphabets`, `exactMaxCard7`–`exactMaxCard10`) and proving
  the six settled `Claim.*` theorems (including `cheeExceptionalAlphabetDensityQuestion_proved`)
  in exact 1-to-1 bijection.
- `Questions.lean`: Retains the two remaining open frontier questions on $S_{30}(2)$ and the
  scaled binary asymptotic constant.

## References

- Yeow Meng Chee, *"A Proof of Blackburn's Conjecture on Non-Overlapping Codes"*,
  `arXiv:2611.28776` (2026).
- Simon R. Blackburn, *"An upper bound on non-overlapping codes"* / *"A tight upper bound on
  non-overlapping codes"*, `arXiv:2611.21913v1` and `arXiv:2611.21913v2` (2026).
- Qian Peng and Peiwei Wu, *"A quadratic alphabet threshold for non-overlapping codes"*,
  `https://doi.org/10.5281/zenodo.24590143` (2026).
- Lidija Stanovnik, Miha Moškon, and Miha Mraz, *"In search of maximum non-overlapping codes"*,
  *Designs, Codes and Cryptography* 92 (2024), 1299–1326, `arXiv:2307.12593`.
