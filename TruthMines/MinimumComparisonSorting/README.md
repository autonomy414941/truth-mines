# Minimum-Comparison Sorting: Pure-Kernel Quotient-DAG Certificates, Stride Dilation, and New Finite-$n$ Records

This directory formalizes comparison-based sorting decision trees, the worst-case optimal comparison count $S(n)$ (`minSortingComparisons n`, OEIS A036604), the information-theoretic lower bound $\lceil \log_2(n!) \rceil$ (`infoLowerBound n`), the Ford–Johnson merge-insertion algorithm $F(n) = \sum_{k=1}^n \lceil \log_2(3k/4) \rceil$ (`fordJohnsonComparisons n`, OEIS A001768), and new pure-kernel (`0 native_decide`) upper bounds and infinite suboptimality cones.

## Main Results

1. **Decision-Tree Foundations & Constructive Ford–Johnson Amplification** (`Defs.lean`, `BinaryInsertionAndFordJohnson.lean`, `FordJohnsonAndRecursivePairing.lean`):
   - `infoLowerBound_le_minSortingComparisons`: $S(n) \ge \lceil \log_2(n!) \rceil$ for all $n \in \mathbb{N}$.
   - `minSortingComparisons_add_fordJohnson_half_le`: constructive Jacobsthal merge-insertion pairing tree proving $S(n) + F(\lfloor n/2 \rfloor) \le S(\lfloor n/2 \rfloor) + F(n)$, hence $S(n) \le F(n)$ (`minSortingComparisons_le_fordJohnsonComparisons`) and exact optimality $S(n) = F(n)$ for all $n \le 11$ and $n \in \{20, 21\}$.

2. **Stride-Two Chain Dilation for Batch Insertion** (`StrideChainDilation.lean`):
   - `batchInsertable_stride_dilation` & `batchInsertable_iterated_stride_dilation`: if $k$ unordered elements can be batch-inserted into a sorted $m$-element chain in $d$ comparisons (`BatchInsertable m k d`), then for every $r \in \mathbb{N}$ and every $m'$ with $m' + 1 \le 2^r(m + 1)$, `BatchInsertable m' k (d + r * k)` holds constructively by inserting into the odd-indexed subchain and resolving the $k$ resulting adjacent-slot binary choices in $k$ comparisons per doubling step.

3. **Pure-Kernel Quotient-DAG Compression & Soundness** (`QuotientDagSoundness.lean`, `QuotientDagBridge.lean`, `BatchInsert42x4Certificate.lean`, `BatchInsert21x5Certificate.lean`):
   - Replaces multi-million-node raw decision trees (which previously required `native_decide` on $3.92\times 10^6$ and $7.89\times 10^6$ nodes in Sager, Oct 2026) with symmetry-quotiented DAGs modulo active-window chain shifts, order-reversing dualities, permutations of inserted elements, and separated component splits:
     - `batchInsertable_42_4_23`: pure-kernel proof of `BatchInsertable 42 4 23` in **2,239** DAG nodes (`minSortingComparisons_46_to_64_le`: $S(n) + 1 \le F(n)$ for $46 \le n \le 64$, with $S(46) \le 194 < 195$).
     - `batchInsertable_21_5_24`: pure-kernel proof of `BatchInsertable 21 5 24` in **8,457** DAG nodes (`minSortingComparisons_26_to_32_le`: $S(n) + 1 \le F(n)$ for $26 \le n \le 32$, with $S(26) \le 90 < 91$ and $S(32) \le 120 < 121$).

4. **87 New Finite-$n$ Upper Bounds & Three Infinite Suboptimal Families** (`SuboptimalConesAndNewRecords.lean`, `Questions.lean`):
   - **87 strict new finite-$n$ upper bounds** beyond prior literature (Bui & Thanh 1985 had established $S(n) \le F(n) - 1$ on $[47, 64]$ and $[90, 129]$, Manacher 1979 had $S(189) \le 1175 = F(189) - 1$, and Sager 2026 had $[26, 32]$ and $n = 46$):
     - $n = 65$: `minSortingComparisons_65_le` proves $S(65) \le 308 < 309 = F(65)$ (`1` new record).
     - $n \in \{89, 130, 131\}$: `minSortingComparisons_89_le` ($S(89) \le 456 < 457$), `minSortingComparisons_130_le` ($S(130) \le 743 < 744$), `minSortingComparisons_131_le` ($S(131) \le 750 < 751$), completing `minSortingComparisons_89_to_131_le` ($S(n) + 1 \le F(n)$ on $[89, 131]$; `3` new endpoint records).
     - $174 \le n \le 178$: `minSortingComparisons_174_to_178_le` proves $S(n) + 1 \le F(n)$ (`5` new records, $S(174) \le 1055 < 1056$).
     - $179 \le n \le 256$: `minSortingComparisons_179_to_256_le` composes $S(174) \le 1055$ with 3-fold dilated `BatchInsertable 174 5 39` to prove **$S(n) + 2 \le F(n)$** across all $78$ values (`78` new records, including $S(179) \le 1094 < 1096$ and $S(189) \le 1174 < 1175$).
     - $260 \le n \le 263$: `minSortingComparisons_260_to_263_le` proves $S(n) + 1 \le F(n)$ (`4` further new records above $256$, totaling $91$ new explicit values for $n \le 263$).
   - **Infinite Families & Constructive $\Omega(n)$ Divergence**:
     - `minSortingComparisons_65_mul_two_pow_add_le`: $S(65 \cdot 2^r + c) + 1 \le F(65 \cdot 2^r + c)$ for all $r \ge 0$, $c < 2^r$.
     - `minSortingComparisons_dilated_batch4_le`: $S(\lfloor 2^{r + 7}/3 \rfloor + 4) + 1 \le F(\lfloor 2^{r + 7}/3 \rfloor + 4)$ for all $r \ge 0$.
     - `minSortingComparisons_22_mul_two_pow_linear_gap`: $S(22 \cdot 2^r) + 2^{r - 3} \le F(22 \cdot 2^r)$ for all $r \ge 3$.

## References

- L. R. Ford Jr. and S. M. Johnson, *A tournament problem*, Amer. Math. Monthly **66** (1959), 387–389, [doi:10.2307/2308750](https://doi.org/10.2307/2308750).
- F. K. Hwang and S. Lin, *A simple algorithm for merging two disjoint linearly ordered sets*, SIAM J. Comput. **1** (1972), 31–39, [doi:10.1137/0201004](https://doi.org/10.1137/0201004).
- G. K. Manacher, *The Ford–Johnson sorting algorithm is not optimal*, J. ACM **26** (1979), 441–456, [doi:10.1145/322139.322145](https://doi.org/10.1145/322139.322145).
- J. Schulte Mönting, *Merging of 4 or 5 elements with $n$ elements*, Theoret. Comput. Sci. **14** (1981), 19–37, [doi:10.1016/0304-3975(81)90003-7](https://doi.org/10.1016/0304-3975(81)90003-7).
- T. D. Bui and M. Thanh, *Significant improvements to the Ford–Johnson algorithm for sorting*, BIT **25** (1985), 70–75, [doi:10.1007/BF01934989](https://doi.org/10.1007/BF01934989).
- M. Peczarski, *New results in minimum-comparison sorting*, Algorithmica **40** (2004), 133–145, [doi:10.1007/s00453-004-1100-7](https://doi.org/10.1007/s00453-004-1100-7); *The Ford–Johnson algorithm still unbeaten for less than 47 elements*, Inform. Process. Lett. **101** (2007), 126–128, [doi:10.1016/j.ipl.2006.09.001](https://doi.org/10.1016/j.ipl.2006.09.001).
- F. Stober and A. Weiß, *On the average case of MergeInsertion*, ALENEX 2023, [arXiv:2206.05597](https://arxiv.org/abs/2206.05597).
- H. G. Sager, *The Ford–Johnson algorithm, no longer unbeaten for less than 47 elements* (Oct 2026), [Zenodo](https://doi.org/10.5281/zenodo.23663357).
