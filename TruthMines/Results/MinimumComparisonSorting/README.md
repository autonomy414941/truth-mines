# Minimum-Comparison Sorting: Refractory-Island Boundary Penetration via Stride-Dilated Batch Insertion

This directory formalizes comparison-based sorting decision trees, the worst-case optimal comparison count $S(n)$ (`minSortingComparisons n`, OEIS A036604), the Ford–Johnson merge-insertion count $F(n) = \sum_{k=1}^n \lceil \log_2(3k/4) \rceil$ (`fordJohnsonComparisons n`, OEIS A001768), and pure-kernel (`0 native_decide`, `0 sorry`) penetration of the refractory islands around the Ford–Johnson thresholds $u_k = \lfloor 4 \cdot 2^k / 3 \rfloor$ for all $k \ge 6$.

## Prior Literature Baseline

- **Ford & Johnson (1959)** established $S(n) \le F(n)$ for all $n$. Exact optimality $S(n) = F(n)$ for all $n \le 22$ was completed by **Peczarski (2004, 2007)** ($n \in \{13, 14, 15, 22\}$) together with **Stober & Weiß (2023)** ($n \in \{16, 17, 18\}$; $n \le 11$ and $n \in \{20, 21\}$ match $\lceil \log_2(n!) \rceil$, $n = 12$ Wells 1965, $n = 19$ Peczarski 2002).
- **Hwang & Lin (1972)**, **Christen (1978)** ($S(63) \le 295 = F(63) - 2$, $S(64) \le 301 = F(64) - 2$, $S(65) \le 308 = F(65) - 1$), **Manacher (1979)** ($\Omega(n)$ divergence above $F(n)$ starting at $n = 189$), **Schulte Mönting (1981)** (optimal 4- and 5-element chain merging, beating $F(n)$ starting at $u_k + 5$ such as $47, 90, 175$), **Bui & Thanh (1985)** ($S(n) < F(n)$ on $[47, 64]$, $[90, 129]$, $[178, 277]$, saving up to $8$ comparisons on $[210, 256]$), and **Manacher, Bui & Mai (1989)** identified the refractory islands around $u_k = \lfloor 4 \cdot 2^k / 3 \rfloor$ ($u_4 = 21$, $u_5 = 42$, $u_6 = 85$, $u_7 = 170$, $u_8 = 341$, $\dots$) where two-chain sort-then-merge cannot improve upon $F(n)$.
- **Sager (Oct 2026)** penetrated the first two islands at $n = 26 = u_4 + 5$ ($S(n) \le F(n) - 1$ on $[26, 32]$) and $n = 46 = u_5 + 4$ ($S(46) \le 194 = F(46) - 1$, $[46, 64]$) via unordered batch insertion verified with `native_decide`, leaving every refractory island $k \ge 6$ ($[79, 89]$ around $u_6 = 85$, $[165, 174]$ around $u_7 = 170$, $\dots$) unbroken.

## Main Results

1. **Strict Finite-$n$ Refractory-Island Penetration at $n = 89 = u_6 + 4$** (`RefractoryBoundaryPenetration.lean`, `Statement.lean` / `Solution.lean`):
   - `batchInsertable_85_4_27`, `minSortingComparisons_89_le`, & `minSortingComparisons_89_lt_fordJohnson`: proves **`BatchInsertable 85 4 27`** and **$S(89) \le 456 < 457 = F(89)$** in the pure Lean 4 kernel (`0 native_decide`) by applying one-step stride-two chain dilation (`StrideChainDilation.lean`) to a 2,239-node symmetry-quotiented batch-insertion DAG seed for `BatchInsertable 42 4 23` (`QuotientDagSoundness.lean`, `QuotientDagBridge.lean`, `BatchInsert42x4Certificate.lean`), penetrating below Schulte Mönting's (1981) and Bui & Thanh's (1985) threshold $u_6 + 5 = 90$.

2. **Infinite Upper-Refractory-Endpoint Penetration ($u_k + 4$ for all $k = r + 5 \ge 6$)** (`StrideChainDilation.lean`, `RefractoryBoundaryPenetration.lean`, `Statement.lean` / `Solution.lean`):
   - `batchInsertable_iterated_stride_dilation` & `minSortingComparisons_dilated_batch4_le`: proves constructively that `BatchInsertable m k d` implies `BatchInsertable m' k (d + r * k)` whenever $m' + 1 \le 2^r(m + 1)$, yielding for every $r \ge 1$ ($u_{r+5} = \lfloor 2^{r + 7} / 3 \rfloor$):
     $$S(\lfloor 2^{r + 7} / 3 \rfloor + 4) + 1 \le F(\lfloor 2^{r + 7} / 3 \rfloor + 4)$$
     (including `minSortingComparisons_89_le`: $S(89) \le 456 < 457$, `minSortingComparisons_174_le`: $S(174) \le 1055 < 1056$, and `minSortingComparisons_345_le`: $S(345) \le 2427 < 2428$), shrinking the upper refractory endpoint above $u_k$ ($k \ge 6$) from Schulte Mönting's (1981) two-part sort-then-merge threshold $u_k + 5$ down to $u_k + 4$.

## Supporting Architecture (Direct Dependency Chain of the Headline Proofs)

- `Defs.lean`: comparison decision trees `CompTree`, `minSortingComparisons` ($S(n)$), and `fordJohnsonComparisons` ($F(n)$).
- `BinaryInsertionAndFordJohnson.lean`: decision-tree relabeling/composition, binary-search prefix insertion, `BatchInsertable`, and `minSortingComparisons_add_le_of_batchInsertable`.
- `FordJohnsonAndRecursivePairing.lean`: recursive Jacobsthal pairing (`sortableIn_recursive_pairing`) proving the Ford–Johnson upper bound `minSortingComparisons_le_fordJohnsonComparisons` ($S(n) \le F(n)$).
- `StrideChainDilation.lean`: odd-subchain insertion and slot-wise linear scan proving `batchInsertable_stride_dilation` and `batchInsertable_iterated_stride_dilation`.
- `QuotientDagSoundness.lean`, `QuotientDagBridge.lean`, `BatchInsert42x4Certificate.lean`: pure-`Init` Quotient-DAG verifier, `verifyQuotientDag_sound`, and the 2,239-node $r = 0$ seed `BatchInsertable 42 4 23`.
- `RefractoryBoundaryPenetration.lean`, `Statement.lean` / `Solution.lean`: headline refractory-boundary penetration theorems, public `Claim.refractoryIslandPenetrationAt89` / `Claim.refractoryUpperEndpointPenetration` specifications, and kernel-checked proofs.

## References

- L. R. Ford Jr. and S. M. Johnson, *A tournament problem*, Amer. Math. Monthly **66** (1959), 387–389, [doi:10.2307/2308750](https://doi.org/10.2307/2308750).
- F. K. Hwang and S. Lin, *A simple algorithm for merging two disjoint linearly ordered sets*, SIAM J. Comput. **1** (1972), 31–39, [doi:10.1137/0201004](https://doi.org/10.1137/0201004).
- C. Christen, *Improving the bounds on optimal merging*, Proc. 19th Annual Symp. Foundations of Computer Science (FOCS 1978), IEEE, 259–266, [doi:10.1109/SFCS.1978.19](https://doi.org/10.1109/SFCS.1978.19).
- G. K. Manacher, *The Ford–Johnson sorting algorithm is not optimal*, J. ACM **26** (1979), 441–456, [doi:10.1145/322139.322145](https://doi.org/10.1145/322139.322145).
- J. Schulte Mönting, *Merging of 4 or 5 elements with $n$ elements*, Theoret. Comput. Sci. **14** (1981), 19–37, [doi:10.1016/0304-3975(81)90003-7](https://doi.org/10.1016/0304-3975(81)90003-7).
- T. D. Bui and M. Thanh, *Significant improvements to the Ford–Johnson algorithm for sorting*, BIT **25** (1985), 70–75, [doi:10.1007/BF01934989](https://doi.org/10.1007/BF01934989).
- G. K. Manacher, T. D. Bui, and T. Mai, *Optimum combinations of sorting and merging*, J. ACM **36** (1989), 290–334, [doi:10.1145/62044.62049](https://doi.org/10.1145/62044.62049).
- M. Peczarski, *New results in minimum-comparison sorting*, Algorithmica **40** (2004), 133–145, [doi:10.1007/s00453-004-1100-7](https://doi.org/10.1007/s00453-004-1100-7); *The Ford–Johnson algorithm still unbeaten for less than 47 elements*, Inform. Process. Lett. **101** (2007), 126–128, [doi:10.1016/j.ipl.2006.09.001](https://doi.org/10.1016/j.ipl.2006.09.001).
- F. Stober and A. Weiß, *On the average case of mergeInsertion*, Proc. Symposium on Algorithm Engineering and Experiments (ALENEX 2023), SIAM, 2023, 142–157, [arXiv:2206.05597](https://arxiv.org/abs/2206.05597).
- H. G. Sager, *The Ford–Johnson algorithm, no longer unbeaten for less than 47 elements* (Oct 2026), [Zenodo](https://doi.org/10.5281/zenodo.23663357).
