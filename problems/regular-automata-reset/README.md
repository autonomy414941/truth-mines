# Logarithmic reset-threshold improvement for regular synchronizing automata

Status: open

## Target

Improve I. K. Rystsov's 1995 upper bound `2(n - 1)^2` ([Rystsov 1995, Theorem 5](https://cyber.bibl.u-szeged.hu/index.php/actcybern/article/view/3453); [Cybernet. Systems Anal. 31(5):669-674, 1995](https://doi.org/10.1007/BF02366314); [Volkov, Entry D4](https://arxiv.org/abs/2508.15655)) on the reset threshold of `n`-state regular synchronizing automata.

## Central gap

Rystsov (1995) showed that every proper non-singleton subset of an `n`-state regular synchronizing automaton is `(2n - 2)`-extensible, yielding `rt(A) <= 1 + (n - 2)(2n - 2) < 2(n - 1)^2`. Unlike one-cluster (`Entry D1`) and completely reachable (`Entry D2`) automata, no harmonic or logarithmic saving below `2n^2 - O(n)` had been established for regular automata (`Entry D4`).

## Verified progress

- **Lean (`TruthMines/RegularAutomataReset/Defs.lean`, `LinearBound.lean`, `ResetBound.lean`; Ready PR #771, CI green).** Machine-checked with standard axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`:
  - `IsRegular` formalizes Volkov Entry D4 verbatim (`epsilon in W`, `forall w in W, |w| < |Q|`, `m >= 1`, `forall p r in Q, |{w in W : p . w = r}| = m`), and `cernyAutomaton_isRegular_and_isSynchronizing` certifies non-vacuity and the `(n - 1)^2` lower bound for all `n >= 2`.
  - `ceilDiv_le_finrank_of_cover` and `dualRankLower_le_finrank_preimageSpan` prove via inductive triangular coordinate covering on `0/1` preimage indicators and their complements `1_Q - 1_{y^{-1}(T)}` in `V_T = span_Q {1_{y^{-1}(T)} : y in W}` that `finrank V_T >= max(ceil(n / k), ceil(n / (n - k)))` whenever all `W`-preimages of `T` (`|T| = k`, `1 <= k < n`) have uniform size `k`.
  - `exists_extending_word_of_isRegularWithBound` and `resetThreshold_le_of_isRegularWithBound` bound the escape length of single-letter pullbacks from the `(n - 1)`-dimensional zero-sum hyperplane by `n + 1 + l - max(ceil(n / k), ceil(n / (n - k)))`.
  - `regular_resetThreshold_le_sum`, `regular_resetThreshold_le_harmonic`, `regular_resetThreshold_le_log`, `regular_resetThreshold_lt_log_half`, `regular_resetThreshold_lt_rystsov`, `regular_resetThreshold_lt_rystsov_refined`, and `regular_resetThreshold_le_cerny_of_card_le_three` establish for all `n = |Q| >= 2`:
    `rt(A) <= 1 + sum_{k=2}^{n-1} (2n - max(ceil(n / k), ceil(n / (n - k)))) <= 2n^2 - 2n H_{floor(n/2)} - 3n + 3 <= 2n^2 - 2n ln(floor(n/2) + 1) - 3n + 3 < 2n^2 - 2n ln(n / 2) - 3n + 3`,
    strict inequality `rt(A) < 2(n - 1)^2` for all `n >= 2` (`rt(A) < 1 + (n - 2)(2n - 2)` for all `n >= 3`), and exact Černý bound `rt(A) <= (n - 1)^2` for `n <= 3`.
- **Argument (comparison with Entry D2).** Because regular word collections yield exact average preimage weight `k` and contain `1_Q` in `V_T`, coordinate-cover rank growth applies simultaneously to `T` and `Q \ T`, doubling the logarithmic saving (`2n ln n`) compared with the one-sided `2n^2 - n ln n - 4n + 2` bound of Ferens and Szykula (2023) for completely reachable automata (`Entry D2`).

## Next

Monitor review on Ready PR #771 (`TruthMines/RegularAutomataReset/`, CI green). After merge, any further reduction of the leading coefficient `2` toward `(n - 1)^2` for regular synchronizing automata (Volkov Entry D4) would require bounding multi-step preimage collisions across non-invertible words in `W`.
