# Difference Triangle Sets, Cyclic Perfect Difference Families, and Higher-Order Staircase Code Memory Limits

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) of new extremal records, infinite recursive constructions, structural obstructions, and Higher-Order Staircase Code (HOSC) encoding memory limits for Difference Triangle Sets (DTSs), built on top of the reusable core engine `TruthMines/Core/DifferencePacking.lean`.

## Background and External Literature

An $(n, k)$-**Difference Triangle Set** (written $(L, M)$-DTS in the staircase-coding literature, with $L = n$ rulers each carrying $k + 1$ integer marks $0 = a_{r, 0} < a_{r, 1} < \dots < a_{r, k}$) requires all $n \binom{k + 1}{2}$ pairwise positive intra-ruler differences $a_{r, j} - a_{r, i}$ ($0 \le i < j \le k$) to be distinct across all $n$ rulers. Its **scope** is $m(A) = \max_r a_{r, k}$ (`dtsMaxScope A`) and its **sum of lengths** is $S(A) = \sum_{r=0}^{n-1} a_{r, k}$ (`dtsSumOfLengths A`). When $m(A) = n \binom{k + 1}{2}$, the set is **perfect** (`IsPerfectDTS A`), covering $\{1, \dots, n \binom{k + 1}{2}\}$ bijectively and inducing a cyclic $(n k (k + 1) + 1, k + 1, 1)$ **Perfect Difference Family** (`IsCyclicPerfectDifferenceFamily`).

In *Higher-Order Staircase Codes* (*IEEE Trans. Inf. Theory* **71**(4):2517–2538, 2025, `doi:10.1109/TIT.2025.3544168`, `arXiv:2312.13415`), Shehadeh, Kschischang, Sukmadji, and Kingsford showed that while decoding memory of a degree-$M$ HOSC depends on the scope $m(A)$, **encoding memory** at fixed block sidelength $S$ is proportional to $S(A) / L^2$ (Equation (19)), yielding the exact rational encoding memory ratio against the $L = 1$ generalized staircase baseline $m(1, M)$ (`6` for $M = 3$, `11` for $M = 4$):

$$\mathrm{hoscEncodingMemoryRatio}(m(1, M), A) = \frac{S(A)}{m(1, M)\,L^2}.$$

Two concrete problems left open in Shehadeh et al. (2025) are advanced directly in this package:

1. **Open Case $L = 9, M = 4$ (Section VI-D & Appendix H-C)**: Shehadeh et al. proved the sum-of-lengths lower bound $S(A) \ge \lceil (18 L^2 + 3 L)/2 \rceil$ (Proposition 9) and exhibited $(L, 4)$-DTSs simultaneously achieving minimum scope and minimum sum-of-lengths for $L = 1$ and $5 \le L \le 10$ **excluding $L = 9$** (*"for all $5 \le L \le 10$ excluding $L = 9$ for which a search is ongoing"*).
2. **Zero-Excess $(L, 3)$-DTS Ceiling and $M = 3$ HOSC Encoding Memory Limit (Section VI-C, Proposition 8 & Appendix H-B)**: Zero-excess perfect $(L, 3)$-DTSs ($m(A) = 6 L$, $S(A) = 5 L^2 + L$) were previously known only for $L = 1$ and $6 \le L \le 15$, yielding via Wild–Kotzig–Turgeon iteration at $L_0 = 15$ an infinite family with $S(A_m) = (5 + \tfrac{1}{91}) L_m^2 + (1 - \tfrac{15}{91}) L_m$ and proved $M = 3$ HOSC encoding memory limit $\tfrac{5}{6} + \tfrac{1}{546}$ against the conjectured $\tfrac{5}{6}$.

## Main Results

### 1. Reusable Core Engine (`TruthMines/Core/DifferencePacking.lean`)

- **Mirror-Shift Bit-Packed Pure-Kernel Verifier (`checkNormalizedDTS`, `checkNormalizedDTSWithSum`, `checkPerfectDTS`, `checkPerfectDTSWithSum`)**: Adapts the $O(n k)$ mirror-shift mark-insertion invariant (`revMask = (revMask <<< step) ||| (1 <<< (maxScope - mark))`, testing `(usedMask &&& (revMask >>> (maxScope - mark))) == 0`) to single arbitrary-precision `Nat` bitmasks, avoiding quadratic pair enumeration and `Finset` term trees in Lean's kernel without `native_decide`.
- **First-Principles Soundness (`exists_dts_of_checkNormalizedDTS`, `exists_dts_with_sum_of_checkNormalizedDTSWithSum`, `exists_perfectDTS_of_checkPerfectDTS`, `exists_perfectDTS_with_sum_of_checkPerfectDTSWithSum`)**: Bit-level equivalence connecting `Nat.testBit` of shifted masks to pairwise difference disjointness across all previously verified rulers and marks.
- **Counting & Equivalence Bridges**:
  - `dtsDifferenceCount_le_maxScope` and `isPerfectDTS_iff_covers_interval`: exact pigeonhole scope bound $n k(k+1)/2 \le M$ and interval bijection onto $\{1, \dots, n k(k+1)/2\}$.
  - `ooc_of_boundedScopeDTS`: every $(n, k)$-DTS of scope $\le M$ induces an $(N, k + 1, 1)$ Optical Orthogonal Code in $\mathbb{Z}/N\mathbb{Z}$ for all $N \ge 2 M + 1$.
  - `cyclicPDF_of_perfectDTS`: every perfect $(n, k)$-DTS induces a cyclic $(2 M + 1, k + 1, 1)$ Perfect Difference Family in $\mathbb{Z}/(2 M + 1)\mathbb{Z}$.

### 2. Resolution of the Open $(9, 4)$ Simultaneous Optimality Problem (`OptimalK4Records.lean`)

- **`exists_simultaneousOptimal_dts_9_4`**: Certifies the explicit $(9, 4)$-DTS `certK4L9` of maximum scope $91 = 10 \cdot 9 + 1$ (unique missing difference $76 \in \{1, \dots, 91\}$) and sum-of-lengths $743 = (18 \cdot 9^2 + 3 \cdot 9 + 1)/2$, proving `IsSimultaneousOptimalDTS A` (simultaneous minimum scope and minimum sum-of-lengths among all $(9, 4)$-DTSs), HOSC encoding memory ratio $743 / 891$, and an induced $(183, 5, 1)$-OOC.
- **`exists_perfect_dts_16_4`**: Certifies an explicit perfect $(16, 4)$-DTS (`scope = 160`, `sum-of-lengths = 2337`), inducing a cyclic $(321, 5, 1)$ Perfect Difference Family and a $(321, 5, 1)$-OOC.
- **`exists_infinite_k4_hosc_memory_1111`**: Combines `agl1F5Family` (`\mathrm{AGL}(1, \mathbb{F}_5)`) with the Khansefid / Shehadeh et al. (2025, Appendix H-C) zero-excess perfect $(10, 4)$-DTS (`scope = 100`, `sum-of-lengths = 915`) to give the first machine-checked Lean 4 proof of Proposition 10 of Shehadeh et al. (2025) (`hoscEncodingMemoryRatio 11 (A m) = 9 / 11 + 6 / 1111 + 183 / (2222 * L m)` for $20 L_m + 1 = 201^{m+1}$; Orden's December 2026 Lean formalization `Tyorden/dts-k4-lean` verified finite $k = 4$ sets and scope lower bounds without formalizing Wild–Kotzig–Turgeon composition or the HOSC memory limits).

### 3. Seven New Zero-Excess Perfect $(L, 3)$-DTSs and Improved `5/6 + 1/906` HOSC `M = 3` Limit (`OptimalK3ZeroExcessRecords.lean`)

- **`exists_new_zeroExcess_perfect_k3_table`** (`exists_zeroExcess_perfect_dts_{16,17,18,19,20,22,25}_3`): Extends the known zero-excess perfect $(L, 3)$-DTS table from $L \le 15$ to $L \in \{16, 17, 18, 19, 20, 22, 25\}$, proving for each witness `IsPerfectDTS A ∧ IsSimultaneousOptimalDTS A` (`dtsMaxScope A = 6 L`, `dtsSumOfLengths A = 5 L^2 + L`) and constructing cyclic $(12 L + 1, 4, 1)$-PDFs ($v \in \{193, 205, 217, 229, 241, 265, 301\}$) and $(12 L + 1, 4, 1)$-OOCs.
- **`exists_infinite_k3_hosc_memory_906`**: Iterating Wild–Kotzig–Turgeon composition (`agl1F4Family`, `\mathrm{AGL}(1, \mathbb{F}_4)`) on `certK3L25` ($L_0 = 25, S_0 = 3150$) produces an infinite strictly increasing family of perfect $(L_m, 3)$-DTSs ($12 L_m + 1 = 301^{m+1}$) with:
  - exact sum of lengths $(5 + \tfrac{1}{151}) L_m^2 + (1 - \tfrac{25}{151}) L_m$ (improving Proposition 8's $(5 + \tfrac{1}{91}) L^2 + (1 - \tfrac{15}{91}) L$),
  - exact HOSC $M = 3$ encoding memory ratio $\tfrac{5}{6} + \tfrac{1}{906} + \tfrac{21}{151 L_m}$, and
  - strict inequality `hoscEncodingMemoryRatio 6 (A m) < 5 / 6 + 1 / 546` holding already at **every finite iterate $m \ge 1$** ($L_1 = 7550$).

### 4. Structural Obstructions, Layer Duality, and Wild–Kotzig–Turgeon Algebra (`LayerDualityAndLowerBounds.lean`, `WildKotzigCompositionAndHoscMemory.lean`)

- **Symmetric Layer Duality (`rulerLayerSum_symm`, `dtsLayerSum_symm`)**: Exact equality $D_t(A) = D_{k+1-t}(A)$ for every $1 \le t \le k$.
- **Laufer–Kløve Nonexistence and Parity Scope Bounds (`universal_twoLayer_scope_lower_bound`, `scope_lower_bound_k5`, `not_isPerfectDTS_of_five_le`, `scope_lower_bound_k4_odd`)**: Proves $(4 k^2 - 4 k + 10) n + (2 k - 4) \le 6\,\mathrm{dtsMaxScope}(A)$ for all $k \ge 4$ ($\implies \neg\mathrm{IsPerfectDTS}(A)$ for all $k \ge 5, n \ge 1$, and $15 n + 1 \le \mathrm{dtsMaxScope}(A)$ at $k = 5$) and $10 n + 1 \le \mathrm{dtsMaxScope}(A)$ for all odd $n$ at $k = 4$.
- **Sum-of-Lengths Lower Bounds (`sumOfLengths_lower_bound_k3`, `sumOfLengths_lower_bound_k4_even`, `sumOfLengths_lower_bound_k4_odd`, `sumOfLengths_lower_bound_k5`)**: Proves $5 n^2 + n \le S(A)$ ($k = 3$), $\lceil (18 n^2 + 3 n)/2 \rceil \le S(A)$ ($k = 4$), and $253 n^2 + 25 n \le 18 S(A)$ ($k = 5$).
- **Wild–Kotzig–Turgeon Composition (`wildKotzigCombine_isPerfectDTS`, `wildKotzigCombine_sumOfLengths`, `iteratedWildKotzig_polynomial_invariant`, `iteratedWildKotzig_k3_hoscMemoryRatio`, `iteratedWildKotzig_k4_hoscMemoryRatio`)**: Full pure-kernel formalization of Theorem 5 and Proposition 6 over any `SharplyTwoTransitiveFamily k`, instantiated concretely for $\mathrm{AGL}(1, \mathbb{F}_4)$ ($k = 3$) and $\mathrm{AGL}(1, \mathbb{F}_5)$ ($k = 4$).

## Module Map

| File | Role |
| --- | --- |
| `TruthMines/Core/DifferencePacking.lean` | Reusable $O(n k)$ mirror-shift `Nat` bitmask DTS verifier, soundness theorems, OOC and cyclic-PDF bridges |
| `TruthMines/DifferenceTriangleSets/Defs.lean` | `dtsMaxScope`, `IsOptimalScopeDTS`, `IsSimultaneousOptimalDTS`, layer sums, `hoscEncodingMemoryRatio` |
| `TruthMines/DifferenceTriangleSets/LayerDualityAndLowerBounds.lean` | Symmetric layer duality, Laufer–Kløve `k ≥ 5` nonexistence, odd-`n` `k = 4` parity bound, `k = 3, 4, 5` sum-of-lengths lower bounds |
| `TruthMines/DifferenceTriangleSets/WildKotzigCompositionAndHoscMemory.lean` | `SharplyTwoTransitiveFamily` (`AGL(1, 𝔽₄)`, `AGL(1, 𝔽₅)`), Wild–Kotzig–Turgeon Theorem 5 & Proposition 6, iterated HOSC memory ratios |
| `TruthMines/DifferenceTriangleSets/OptimalK3ZeroExcessRecords.lean` | Seven new zero-excess perfect $(L, 3)$-DTSs ($L \in \{16, 17, 18, 19, 20, 22, 25\}$) and `5/6 + 1/906` infinite-family HOSC memory limit |
| `TruthMines/DifferenceTriangleSets/OptimalK4Records.lean` | Simultaneously optimal $(9, 4)$-DTS (`scope = 91, sum = 743`), perfect $(16, 4)$-DTS (`sum = 2337`), and machine-checked `9/11 + 6/1111` HOSC `M = 4` memory theorem |
| `TruthMines/DifferenceTriangleSets/Questions.lean` | Settled and open `@[open_question]` frontier declarations |
