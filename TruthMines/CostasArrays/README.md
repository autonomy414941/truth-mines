# Costas Arrays: Algebraic Constructions, Complete Reduction Below Order 100, and Structural Barriers at Orders 32 and 33

A **Costas array** of order $n$ (Costas 1965; Golomb and Taylor 1984) is an $n \times n$ permutation matrix whose $\binom{n}{2}$ inter-dot displacement vectors are pairwise distinct—equivalently, whose discrete two-dimensional radar/sonar auto-ambiguity function has sidelobes of height at most $1$ at every non-zero time-frequency shift $(u, v) \neq (0, 0)$. Exhaustive enumeration (OEIS [A008404](https://oeis.org/A008404)) is known only up to $n = 29$, while algebraic constructions (Welch, Golomb, Lempel, and Golomb–Taylor/Rickard corner reductions and additions) leave **$n = 32$ and $n = 33$** as the smallest orders for which no Costas array is known, and $18$ open orders in $1 \le n \le 100$ (Drakakis 2011).

This package provides a pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]` only) of the algebraic foundations, the complete unconditional existence reduction below $n = 100$, and four structural impossibility barriers explaining why every classical and parity/periodic/corner-extension method fails at $n = 32$ and $n = 33$.

## Module Architecture and Main Theorems

- **`TruthMines/CostasArrays/Defs.lean`**
  - `IsCostasPermutation`, `HasDistinctDisplacementVectors`, `crossAmbiguity`, `HasIdealThumbtackAutoAmbiguity`, `OpenOrdersBelowOneHundred`, `GolombAllOrdersCostasConjecture`.
  - `isCostasPermutation_iff_hasDistinctDisplacementVectors` and `isCostasPermutation_iff_hasIdealThumbtackAutoAmbiguity`: non-weakening three-way equivalence between difference-triangle distinctness, geometric displacement-vector distinctness, and Costas's 1965 thumbtack auto-ambiguity specification.
  - Dihedral symmetries (`isCostasPermutation_verticalFlip`, `isCostasPermutation_horizontalFlip`, `isCostasPermutation_symm`), corner removal (`isCostasPermutation_dropTopLeftCorner`), **Chang's 1987 Half-Triangle Reduction Theorem** (`isCostasPermutation_iff_halfDifferenceTriangle`, cutting required difference rows to $2k \le n - 1$), and pure-kernel list certificate soundness (`exists_costasPermutation_of_checkCostasList`).

- **`TruthMines/CostasArrays/WelchAndGolombConstructions.lean`**
  - **Welch Family**: `welchExponential_isCostasPermutation`, `welchExponential_antiReflective` ($f(i + (p-1)/2) + f(i) = p - 1$), `exists_costasPermutation_prime_sub_one` ($W_1$, order $p - 1$ for every prime $p$), `exists_costasPermutation_prime_sub_two` ($W_2$, order $p - 2$ for every odd prime $p \ge 3$), and `exists_costasPermutation_prime_sub_three_of_two_prim` ($W_3$, order $p - 3$ when $2$ is primitive modulo $p$).
  - **Golomb and Lempel Families over Arbitrary Finite Fields**: `isCostasPermutation_of_golombRelation`, `exists_golomb_costasPermutation_of_generators` ($G_2$, order $q - 2$), `exists_symmetric_costasPermutation_card_sub_two` (Lempel symmetric involutive Costas arrays), `exists_costasPermutation_prime_pow_sub_two` (unconditional order $p^r - 2$ for every prime power $p^r \ge 3$ via `GaloisField p r`), and `exists_golomb_sub_three_of_sum_one` ($G_3$, order $q - 3$).

- **`TruthMines/CostasArrays/BelowOneHundredReduction.lean`**
  - Combines the general finite-field Welch/Golomb theorems ($57$ prime/prime-power orders) with pure-kernel `checkCostasList` witnesses on the $25$ emergent, corner-added, and Rickard orders in $1 \le n \le 100$.
  - `exists_costasPermutation_below_firstOpenThreshold`: complete unconditional resolution for all $1 \le n < 32$.
  - `costas_below_oneHundred_iff_openEighteen`: exact non-weakening equivalence on $1 \le n \le 100$ reducing existence below $100$ to the $18$-element set `OpenOrdersBelowOneHundred` ($\{32, 33, 43, 48, 49, 54, 63, 73, 74, 83, 84, 85, 89, 90, 91, 92, 93, 97\}$).

- **`TruthMines/CostasArrays/PeriodicityInterlacingAndAlgebraicBarriers.lean`**
  - **Sharp Adjacent-Odd-Step and Parity-Interlacing Barrier (`n ≥ 3`)**: `not_isCostasPermutation_of_adjacent_odd_diff` and `no_parityInterlaced_costasPermutation` (with sharpness witness `exists_adjacent_odd_costasPermutation_two` at $n = 2$), unifying and strengthening Freedman–Levenshtein (1985, $N = 2m \ge 6$) and Drakakis–Rickard–Gong (2008, $N = 2m - 1 \ge 5$) to all $n \ge 3$ at row $k = 1$ alone without requiring the two parity halves to be Costas.
  - **Circular Parity and Doubly-Periodic Impossibility Barriers**: `even_of_isCircularCostas_ge_two` (every circular Costas map $\mathbb{Z}/n\mathbb{Z} \to \mathbb{Z}/(n+1)\mathbb{Z}$ with $n \ge 2$ has even $n$, ruling out $n = 33$ and all $11$ odd open orders $\le 100$) and **Herbert Taylor's Doubly-Periodic Impossibility Theorem** (`not_isDoublyPeriodicCostas_of_ge_three` for all $n \ge 3$, sharp against `exists_doublyPeriodicCostas_two`).
  - **Characteristic-Two Frobenius Corner-Extension Barrier (`G_1(2^m)` and `G_0(2^m)`)**: `golomb_charTwo_all_four_quadrants_nonempty`, `no_charTwo_golomb_singleCorner_costas`, `no_charTwo_golomb_doubleCorner_costas`, and `no_galoisFieldTwo_five_doubleCorner_order_thirtyTwo`, proving via Frobenius squaring + the adjacent-odd-step obstruction that every characteristic-$2$ Golomb $G_2$ array of order $2H \ge 4$ occupies all four quadrants and therefore admits neither any of the four single-corner $G_1$ extensions (e.g. $n = 63 = 2^6 - 1$) nor either of the two opposite-corner $G_0$ extensions (in particular **$n = 32 = 2^5$** over $\mathrm{GF}(2^5)$).
  - **Arithmetic Prime-Power Desert & Mod-$37$ Golden-Ratio Emergent Barrier**: `primePower_desert_around_thirtyTwo_and_thirtyThree` and `no_goldenRatio_emergent_roots_mod_thirtySeven` (ruling out $G_4^*(37)$ at $n = 33$ and $G_5^*(37)$ at $n = 32$).

- **`TruthMines/CostasArrays/Questions.lean`**
  - Registers four open frontier questions (`CostasArrayOrderThirtyTwoExists`, `CostasArrayOrderThirtyThreeExists`, `GolombUniversalCostasQuestion`, `GolombTaylorSinglyPeriodicPrimeConjecture`) and five settled positive/negative frontier propositions under `#frontier` / `#frontier_json`.

## References

- J. P. Costas, *Medium constraints on sonar design and performance*, GE Class 1 Report R65EMH33 (1965); *A study of a class of detection waveforms having nearly ideal range-Doppler ambiguity properties*, Proc. IEEE **72** (1984), 996–1009.
- S. W. Golomb, *Algebraic constructions for Costas arrays*, J. Combin. Theory Ser. A **37** (1984), 13–21.
- S. W. Golomb and H. Taylor, *Constructions and properties of Costas arrays*, Proc. IEEE **72** (1984), 1143–1163.
- H. Taylor, *Non-attacking rooks with distinct differences*, USC CSI Tech. Rep. CSI-84-03-02 (1984).
- D. Freedman and N. Levenshtein, *Impossible constructions for Costas arrays*, Tech. Rep. (1985); see also K. Drakakis, S. Rickard, and G. Gong (2008).
- W. Chang, *A remark on the definition of Costas arrays*, Proc. IEEE **75** (1987), 522–523.
- S. W. Golomb and O. Moreno, *On periodicity properties of Costas arrays and a conjecture on permutation polynomials*, IEEE Trans. Inform. Theory **42** (1996), 2252–2253.
- S. Rickard, *Searching for Costas arrays using periodicity properties*, IMA Int. Conf. Mathematics in Signal Processing (2004).
- K. Drakakis, *Open problems in Costas arrays*, arXiv:1102.5727 (2011).
- I. Rubio and J. Torres, *Circular Costas maps: a multidimensional analog of circular Costas sequences*, arXiv:2210.16661 (2022).
