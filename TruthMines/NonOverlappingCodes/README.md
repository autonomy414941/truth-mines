# Non-Overlapping Codes (`TruthMines.NonOverlappingCodes`)

Pure-kernel Lean 4 formalization of three advances on **non-overlapping (cross-bifix-free) codes**
over finite alphabets (`math.IT` / `math.CO`):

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
     threshold $q_0(n) = n^2 / 2 + O(n)$ of Peng and Wu (`2611.01321v1`) to an exact closed form
     for every $n \ge 2$.

2. **Complete All-Alphabet Classifications of $S_7(q)$ and $S_8(q)$ (Chee Open Problem 2 at
   $n = 7, 8$)**:
   Determines $S_7(q)$ and $S_8(q)$ for every alphabet size $q \ge 2$ (`maxNonOverlappingCard_7_eq`
   and `maxNonOverlappingCard_8_eq`) and characterizes all exceptional alphabets where
   $S_n(q) > B_n(q)$:
   - $n = 7$ ($q_0(7) = 12$): $S_7(q) > B_7(q) \iff q \in \{2, 3, 4, 5, 10, 11\}$,
   - $n = 8$ ($q_0(8) = 21$): $S_8(q) > B_8(q) \iff q \in \{2, 3, 4, 5, 6, 12, 13, 20\}$.

3. **Boundary-Aware $K = 3$ Dyadic Tail Bound and Six Improved Binary Upper Bounds ($30 \le n \le 35$)**:
   Establishes the $K = 3$ boundary-aware dyadic tail lower bound
   $$T(\rho) \ge \frac{19}{32}\,\rho\,(m \rho^n - b) \qquad (n \ge 10,\ \rho \ge 1/2)$$
   (`tail_ge_nineteen_thirtyseconds`), sharpening Lemma 11 of Simon R. Blackburn (*"An upper bound
   on non-overlapping codes"*, `arXiv:2611.21913v1`), $T(\rho) \ge \frac{1}{2}\,\rho\,(m \rho^n - b)$.
   Combined with level-$(n - 1)$ continuous balancing, Blackburn's boundary quadratic lower bound,
   and a pure-`ℕ` 256-interval certificate checker (`0 native_decide`), this yields six improved
   upper bounds on binary non-overlapping codes for the smallest unsettled lengths $n = 30 \dots 35$:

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
- `Questions.lean`: `@[open_question]` records for the three settled theorems and open frontier
  questions on $S_{30}(2)$ and the scaled binary asymptotic constant.

## References

- Yeow Meng Chee, *"A Proof of Blackburn's Conjecture on Non-Overlapping Codes"*,
  `arXiv:2611.28776` (2026).
- Simon R. Blackburn, *"An upper bound on non-overlapping codes"* / *"A tight upper bound on
  non-overlapping codes"*, `arXiv:2611.21913v1` and `arXiv:2611.21913v2` (2026).
- Qian Peng and Peiwei Wu, *"A quadratic alphabet threshold for non-overlapping codes"*,
  `https://doi.org/10.5281/zenodo.24590143` (2026).
- Lidija Stanovnik, Miha Moškon, and Miha Mraz, *"In search of maximum non-overlapping codes"*,
  *Designs, Codes and Cryptography* 92 (2024), 1299–1326, `arXiv:2307.12593`.
