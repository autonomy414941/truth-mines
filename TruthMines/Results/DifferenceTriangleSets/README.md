# Difference Triangle Sets, Cyclic Difference Families, and Higher-Order Staircase Code Memory Limits

Pure-kernel Lean 4 formalization (`0 sorry`, `0 native_decide`, standard axioms `[propext, Classical.choice, Quot.sound]`) of new extremal records, infinite recursive constructions, structural obstructions, and Higher-Order Staircase Code (HOSC) encoding memory limits for Difference Triangle Sets (DTSs), built on top of the reusable core engine `TruthMines/Core/Combinatorics/DifferencePacking.lean`.

## Background and External Literature

An $(n, k)$-**Difference Triangle Set** (written $(L, M)$-DTS in the staircase-coding literature, with $L = n$ rulers each carrying $k + 1$ integer marks $0 = a_{r, 0} < a_{r, 1} < \dots < a_{r, k}$) requires all $n \binom{k + 1}{2}$ pairwise positive intra-ruler differences $a_{r, j} - a_{r, i}$ ($0 \le i < j \le k$) to be distinct across all $n$ rulers. Its **scope** is $m(A) = \max_r a_{r, k}$ (`dtsMaxScope A`) and its **sum of lengths** is $S(A) = \sum_{r=0}^{n-1} a_{r, k}$ (`dtsSumOfLengths A`). When $m(A) = n \binom{k + 1}{2}$, the set is **perfect** (`IsPerfectDTS A`), covering $\{1, \dots, n \binom{k + 1}{2}\}$ bijectively (`isPerfectDTS_iff_covers_interval`, i.e., forming an unreduced $(2 m(A) + 1, k + 1, 1)$ Perfect Difference Family in $\mathbb{N}$) and inducing a cyclic $(n k (k + 1) + 1, k + 1, 1)$-**Difference Family** (`IsCyclicDifferenceFamily`) in $\mathbb{Z}/(n k(k + 1) + 1)\mathbb{Z}$.

In *Higher-Order Staircase Codes* (*IEEE Trans. Inf. Theory* **71**(4):2517–2538, 2025, `doi:10.1109/TIT.2025.3544168`, `https://arxiv.org/abs/2312.13415`; conference summary `https://arxiv.org/abs/2410.16504`), Shehadeh, Kschischang, Sukmadji, and Kingsford showed that while decoding memory of a degree-$M$ HOSC depends on the scope $m(A)$, **encoding memory** at fixed block sidelength $S$ is proportional to $S(A) / L^2$ (Equation (19)), yielding the exact rational encoding memory ratio against the $L = 1$ generalized staircase baseline $m(1, M)$ (`6` for $M = 3$, `11` for $M = 4$):

$$\mathrm{hoscEncodingMemoryRatio}(m(1, M), A) = \frac{S(A)}{m(1, M)\,L^2}.$$

Two concrete problems left open in Shehadeh et al. (2025) are advanced directly in this package:

1. **Open Case $L = 9, M = 4$ (Section VI-D & Appendix H-C)**: Shehadeh et al. proved the sum-of-lengths lower bound $S(A) \ge \lceil (18 L^2 + 3 L)/2 \rceil$ (Proposition 9) and exhibited $(L, 4)$-DTSs simultaneously achieving minimum scope and minimum sum-of-lengths for $L = 1$ and $5 \le L \le 10$ **excluding $L = 9$** (*"for all $5 \le L \le 10$ excluding $L = 9$ for which a search is ongoing"*).
2. **Zero-Excess $(L, 3)$-DTS Ceiling and $M = 3$ HOSC Encoding Memory Limit (Section VI-C, Proposition 8 & Appendix H-B)**: While Bermond's 1978 conjecture on the existence of perfect $(L, 3)$-DTSs without sum-of-lengths constraint was settled by Liu, Feng, Wang, and Zhang (`https://arxiv.org/abs/2510.20446`, Theorem 1.3), **zero-excess** perfect $(L, 3)$-DTSs ($m(A) = 6 L$, $S(A) = 5 L^2 + L$) were previously known only up to $L_0 = 15$ ($L = 1$ and $6 \le L \le 15$), yielding via Wild–Kotzig–Turgeon iteration at $L_0 = 15$ an infinite family with $S(A_m) = (5 + \tfrac{1}{91}) L_m^2 + (1 - \tfrac{15}{91}) L_m$ and proved $M = 3$ HOSC encoding memory limit $\tfrac{5}{6} + \tfrac{1}{546}$ against the conjectured $\tfrac{5}{6}$.

## Main Results

### 1. Reusable Core Engine (`TruthMines/Core/Combinatorics/DifferencePacking.lean`)

- **Mirror-Shift Bit-Packed Pure-Kernel Verifier (`checkNormalizedDTS`, `checkNormalizedDTSWithSum`, `checkPerfectDTS`, `checkPerfectDTSWithSum`)**: Initializes `curPos := 0, revMask := 1` at the zero mark of each ruler and processes each subsequent mark `m > curPos` with gap `g := m - curPos` via `stepDiffs := revMask <<< g`, testing `(usedMask &&& stepDiffs) == 0` before advancing `revMask' := stepDiffs ||| 1` and `usedMask' := usedMask ||| stepDiffs`. This performs $O(n k)$ multiprecision `Nat` shift and bitwise operations across an $(n, k)$-DTS, avoiding quadratic pair enumeration and `Finset` term trees in Lean's kernel without `native_decide`.
- **First-Principles Soundness (`exists_dts_of_checkNormalizedDTS`, `exists_dts_with_sum_of_checkNormalizedDTSWithSum`, `exists_perfectDTS_of_checkPerfectDTS`, `exists_perfectDTS_with_sum_of_checkPerfectDTSWithSum`)**: Bit-level equivalence connecting `Nat.testBit` of shifted masks to pairwise difference disjointness across all previously verified rulers and marks.
- **Counting & Equivalence Bridges**:
  - `dtsDifferenceCount_le_maxScope` and `isPerfectDTS_iff_covers_interval`: exact pigeonhole scope bound $n k(k+1)/2 \le M$ and unreduced integer interval bijection onto $\{1, \dots, n k(k+1)/2\}$.
  - `ooc_of_boundedScopeDTS`: every $(n, k)$-DTS of scope $\le M$ induces an $(N, k + 1, 1)$ Optical Orthogonal Code in $\mathbb{Z}/N\mathbb{Z}$ for all $N \ge 2 M + 1$.
  - `cyclicDifferenceFamily_of_perfectDTS`: every perfect $(n, k)$-DTS induces a cyclic $(2 M + 1, k + 1, 1)$-Difference Family partitioning $(\mathbb{Z}/(2 M + 1)\mathbb{Z}) \setminus \{0\}$.

### 2. Resolution of the Open $(9, 4)$ Simultaneous Optimality Problem (`OptimalK4Records.lean`)

- **`exists_simultaneousOptimal_dts_9_4`**: Certifies the explicit $(9, 4)$-DTS `certK4L9` of maximum scope $91 = 10 \cdot 9 + 1$ (unique missing difference $76 \in \{1, \dots, 91\}$) and sum-of-lengths $743 = (18 \cdot 9^2 + 3 \cdot 9 + 1)/2$, proving `IsSimultaneousOptimalDTS A` (simultaneous minimum scope and minimum sum-of-lengths among all $(9, 4)$-DTSs), HOSC encoding memory ratio $743 / 891$, and an induced $(183, 5, 1)$-OOC.
- **Supporting $k = 4$ Formalizations (`exists_perfect_dts_16_4`, `exists_infinite_k4_hosc_memory_1111`)**: Certifies an explicit perfect $(16, 4)$-DTS (`scope = 160`, `sum-of-lengths = 2337`, inducing a cyclic $(321, 5, 1)$-Difference Family and $(321, 5, 1)$-OOC; cf. Tyler Satchel Orden, Palomar Registry `PALOMAR-2026-12-07-000027`, `https://palomar-registry.org/entry?id=PALOMAR-2026-12-07-000027&version=1`, which certifies finite optimal $(n, 4)$-DTSs for $16 \le n \le 22$ and $n = 24$, including a perfect $(16, 4)$-DTS of sum $2333$) and combines `agl1F5Family` ($\mathrm{AGL}(1, \mathbb{F}_5)$) with the Khansefid / Shehadeh et al. (2025, Appendix H-C) zero-excess perfect $(10, 4)$-DTS (`scope = 100`, `sum-of-lengths = 915`) to formalize Proposition 10 of Shehadeh et al. (2025) (`hoscEncodingMemoryRatio 11 (A m) = 9 / 11 + 6 / 1111 + 183 / (2222 * L m)` for $20 L_m + 1 = 201^{m+1}$).

### 3. Eleven New Zero-Excess Perfect $(L, 3)$-DTSs (`16 ≤ L ≤ 30`) and Improved `5/6 + 1/1086` HOSC `M = 3` Limit (`OptimalK3ZeroExcessRecords.lean`)

- **`exists_new_zeroExcess_perfect_k3_table`** (`exists_zeroExcess_perfect_dts_{16,17,18,19,20,21,22,23,25,26,30}_3`): Doubles the largest known zero-excess perfect $(L, 3)$-DTS order from $L = 15$ to $L = 30$ across eleven new sizes $L \in \{16, 17, 18, 19, 20, 21, 22, 23, 25, 26, 30\}$, proving for each witness `IsPerfectDTS A ∧ IsSimultaneousOptimalDTS A` (`dtsMaxScope A = 6 L`, `dtsSumOfLengths A = 5 L^2 + L`) and constructing cyclic $(12 L + 1, 4, 1)$-Difference Families ($v \in \{193, 205, 217, 229, 241, 253, 265, 277, 301, 313, 361\}$) and $(12 L + 1, 4, 1)$-OOCs.
- **`exists_infinite_k3_hosc_memory_1086`**: Iterating Wild–Kotzig–Turgeon composition (`agl1F4Family`, $\mathrm{AGL}(1, \mathbb{F}_4)$) on `certK3L30` ($L_0 = 30, S_0 = 4530$) produces an infinite strictly increasing family of perfect $(L_m, 3)$-DTSs ($12 L_m + 1 = 361^{m+1}$) with:
  - exact sum of lengths $(5 + \tfrac{1}{181}) L_m^2 + (1 - \tfrac{30}{181}) L_m$ (improving Proposition 8's $(5 + \tfrac{1}{91}) L^2 + (1 - \tfrac{15}{91}) L$),
  - exact HOSC $M = 3$ encoding memory ratio $\tfrac{5}{6} + \tfrac{1}{1086} + \tfrac{151}{1086\,L_m}$, and
  - strict inequality `hoscEncodingMemoryRatio 6 (A m) < 5 / 6 + 1 / 546` holding already at **every finite iterate $m \ge 1$** ($L_1 = 10860$).

### 4. Structural Obstructions, Layer Duality, and Wild–Kotzig–Turgeon Algebra (`LayerDualityAndLowerBounds.lean`, `WildKotzigCompositionAndHoscMemory.lean`)

- **Symmetric Layer Duality (`rulerLayerSum_symm`, `dtsLayerSum_symm`)**: Exact equality $D_t(A) = D_{k+1-t}(A)$ for every $1 \le t \le k$.
- **Laufer–Kløve Nonexistence and Parity Scope Bounds (`universal_twoLayer_scope_lower_bound`, `scope_lower_bound_k5`, `not_isPerfectDTS_of_5_le`, `scope_lower_bound_k4_odd`)**: Proves $(4 k^2 - 4 k + 10) n + (2 k - 4) \le 6\,\mathrm{dtsMaxScope}(A)$ for all $k \ge 4$ ($\implies \neg\mathrm{IsPerfectDTS}(A)$ for all $k \ge 5, n \ge 1$, and $15 n + 1 \le \mathrm{dtsMaxScope}(A)$ at $k = 5$) and $10 n + 1 \le \mathrm{dtsMaxScope}(A)$ for all odd $n$ at $k = 4$.
- **Sum-of-Lengths Lower Bounds (`sumOfLengths_lower_bound_k3`, `sumOfLengths_lower_bound_k4_even`, `sumOfLengths_lower_bound_k4_odd`, `sumOfLengths_lower_bound_k5`)**: Proves $5 n^2 + n \le S(A)$ ($k = 3$), $\lceil (18 n^2 + 3 n)/2 \rceil \le S(A)$ ($k = 4$), and $253 n^2 + 25 n \le 18 S(A)$ ($k = 5$).
- **Wild–Kotzig–Turgeon Composition (`wildKotzigCombine_isPerfectDTS`, `wildKotzigCombine_sumOfLengths`, `iteratedWildKotzig_polynomial_invariant`, `iteratedWildKotzig_k3_hoscMemoryRatio`, `iteratedWildKotzig_k4_hoscMemoryRatio`)**: Pure-kernel formalization of Theorem 5 and Proposition 6 over any `SharplyTwoTransitiveFamily k`, instantiated concretely for $\mathrm{AGL}(1, \mathbb{F}_4)$ ($k = 3$) and $\mathrm{AGL}(1, \mathbb{F}_5)$ ($k = 4$).

## Module Map

| File | Role |
| --- | --- |
| `TruthMines/Core/Combinatorics/DifferencePacking.lean` | Reusable $O(n k)$ mirror-shift `Nat` bitmask DTS verifier, soundness theorems, OOC and cyclic-DF bridges |
| `TruthMines/Results/DifferenceTriangleSets/Defs.lean` | `dtsMaxScope`, `IsOptimalScopeDTS`, `IsSimultaneousOptimalDTS`, layer sums, `hoscEncodingMemoryRatio` |
| `TruthMines/Results/DifferenceTriangleSets/LayerDualityAndLowerBounds.lean` | Symmetric layer duality, Laufer–Kløve `k ≥ 5` nonexistence, odd-`n` `k = 4` parity bound, `k = 3, 4, 5` sum-of-lengths lower bounds |
| `TruthMines/Results/DifferenceTriangleSets/WildKotzigCompositionAndHoscMemory.lean` | `SharplyTwoTransitiveFamily` (`AGL(1, 𝔽₄)`, `AGL(1, 𝔽₅)`), Wild–Kotzig–Turgeon Theorem 5 & Proposition 6, iterated HOSC memory ratios |
| `TruthMines/Results/DifferenceTriangleSets/OptimalK3ZeroExcessRecords.lean` | Eleven new zero-excess perfect $(L, 3)$-DTSs ($16 \le L \le 30$) and `5/6 + 1/1086` infinite-family HOSC memory limit |
| `TruthMines/Results/DifferenceTriangleSets/OptimalK4Records.lean` | Simultaneously optimal $(9, 4)$-DTS (`scope = 91, sum = 743`) and supporting perfect $(16, 4)$ / Proposition 10 HOSC `M = 4` formalizations |
| `TruthMines/Results/DifferenceTriangleSets/Statement.lean` | Core definitions (`dtsMaxScope`, `IsOptimalScopeDTS`, `IsSimultaneousOptimalDTS`, `hoscEncodingMemoryRatio`) and headline claims |
| `TruthMines/Results/DifferenceTriangleSets/Solution.lean` | Proves `simultaneousOptimalK4Order9_holds` and `zeroExcessK3Records16To30AndHosc1086_holds` |


## Verification

From the repository root:

```bash
lake build TruthMines.Results.DifferenceTriangleSets.Solution
python3 -E -B tools/verify_lean.py --compiled --require-compiled TruthMines/Results/DifferenceTriangleSets/*.lean
```
