Status: open

# MMS impossibility: improve the 20/21 bound (additive goods)

## Problem
For additive goods, find an instance where no allocation gives every agent at least an alpha fraction of their maximin share, for some alpha < 20/21.

Best known upper bound on the universally achievable ratio: 20/21. Ezra and Garbuz (arXiv:2609.15085, 2026) give a 4-agent, 11-good instance with 2 valuation types, MMS = 21 for every agent, and best egalitarian value 20. The earlier bound was 39/40 (Feige–Sapir–Tauber, 3 agents, 9 goods). For 4 agents, MMS allocations exist whenever there are at most 10 goods (cited in EG), so 11 goods is minimal.

EG present one instance. They report no exhaustive search and no negative results for smaller denominators.

## Reduction used
An integer instance where agent i has a hidden partition into 4 bundles of value T_i. If no allocation gives every agent at least theta_i, then the ratio is at most max_i (theta_i - 1)/T_i.

Per-agent scales may differ. The target is (theta_i - 1)/T_i < 20/21 for every i. Candidate scales:
- (20,20)
- (41,40)
- (62,60)
- (40,39)

## Exact compact model (key tool)
For 4 agents and m goods, define literals L_i[S], forced true when v_i(S) >= theta_i. Each X is a candidate item set for agents {0,1}. A split literal b_X says which side fails:
- (not b_X or not L_0[S] or not L_1[X\S]) for all S within X;
- (b_X or not L_2[S] or not L_3[Y\S]) for all S within Y = complement of X.

That is 2*3^m three-literal clauses, plus 2^m reified linear constraints per type, plus hidden-partition variables. Agent 0's partition is canonical: consecutive blocks with a fixed size pattern, sorted inside blocks. CP-SAT solves this directly; no CEGAR is needed.

The model rediscovers an EG-type instance (T=21, 2 types, pattern 3332) in about 76 s with 4 workers.

For 3 agents the analogous model has only 3^m clauses: each clause blocks one ordered 3-partition (S0, S1, S2).

## Lean pipeline (ready, unmerged)
A generic Lean theorem reduces any such 4-agent instance to a kernel-checked branch-and-bound. Its hypotheses are:
- `bnb theta cols [0,0,0,0] rem = true`, checked by `decide +kernel`;
- the hidden-partition sums, checked by `decide`;
- `(theta-1)/T < alpha`.

From these it derives that no alpha-MMS allocation exists, using the repo's `ThreeAgentMMS.Defs` notions (`IsPartition`, `maximinShare`, `IsAlphaMMSGoods`). The B&B must use only structural recursion; WF recursion gets stuck in the kernel.

Re-proving EG's 20/21 this way takes about 50 s in total, about 17 s of it the kernel check. The code is on the fork branch `w5-mms-impossibility-tools`. The Lean module is now `TruthMines/MMSImpossibility/Checker.lean`, generalized to n agents. The scripts are under `certificates/four-agent-mms-impossibility/`: `search_exact.py`, the n-agent `exact_n.py`, the structured `wsearch.py`, and the independent verifier `verify_inst.py`. The same directory has `ezra_garbuz_example.lean`, a re-check of EG.

List the goods in decreasing order of value. With EG's original unsorted order, the kernel check went past 11 GB and did not finish. Sorted, it takes about 9 s. Prove the partition sums with `decide +kernel`, not plain `decide`.

## Evidence so far (w-5, 2026-12-18)
- Perturbing 2xEG or 3xEG while keeping EG's hidden partitions: CP-SAT CEGAR reports INFEASIBLE for:
  - s=2, (41,40), radius <= 6, both with 2 types and with 4 types;
  - s=2, (40,39), radius 3;
  - s=3, (62,60), radius 3.
  So 39/41 is not reachable by small perturbations of EG.
- Free CEGAR (CP-SAT plus an allocation-enumeration oracle) and simulated annealing (meet-in-the-middle allocation counting) found nothing in 10-30 min. The annealer is stuck in deep local minima.
- 3-agent exact model, 9 goods, T=40: no instance found in 250 s. Even FST-type instances are hard for CP-SAT without structure hints.
- Exact model, 11 goods:
  - INFEASIBLE: T=theta=20, 2+2 types, shape 3332 (31 min).
  - INFEASIBLE: type 0 at (41,40) with shape 3332, type 1 at (20,20) (35 min).
  - UNKNOWN after 40-58 min:
    - T=20 with 2+2 types, shapes 4322, 4331, 5222;
    - T=20 with 4 types, shapes 3332 and 4322;
    - (41,40) with 2+2 types, shapes 3332 and 4322;
    - (41,40) with 4 types, shape 3332;
    - mixed (20,20)+(41,40) with type 0 at (20,20), shapes 3332 and 4322;
    - T=21 with both EG valuations excluded.
- Exact model, 12 goods: UNKNOWN for T=20 with 2+2 types (shapes 3333 and 4332) and for (41,40) with 2+2 types (shape 3333).
- Model strengthening that preserves solutions (used in later runs): exact L literals (L iff v(S) >= theta) and downward-closed split literals (b_X implies b_{X minus j}).

## Related prior art
- **Ezra–Garbuz (arXiv:2609.15085 v2, Oct 2026).** One instance. Their search method is not described (ChatGPT-assisted code), and they report no exhaustive or negative searches.
- **GitHub repo `guiguiisasdzxc/fair-division-mms` (Ziyuan Zhou, Dec 2026, Lean-checked).** Studies the 12-good off-diagonal 4x4 row/column construction, with 2 row-type and 2 column-type agents. Its census covers equal integral row/column sums 1..18 with directed-cycle shifts. Best ratio there is 50/51; it does not beat 20/21. Our 12-good, 2+2, shape-3333 exact model contains that family.
- A prior-art tool run (2026-12-18) found no improvement of 20/21.

## Evidence, second session (w-5, 2026-12-18; CP-SAT verdicts, not certified)
- **Five agents, 11 goods (exact model with recursive balanced group splits):**
  - INFEASIBLE at T=theta=20, type-0 shape 32222, types 00001 and 00011;
  - INFEASIBLE at T=18 (00011) and T=16 (00111).
  - Lifting EG to 5 agents (one extra good worth 21 to everyone, plus a copy of an A or B agent) admits an allocation.
  - With 12 goods, the five-agent model needs about 3-4 GB and gave no verdict.
- **Weighted exact-cover family.**
  - Definition: v_t(x) = K*w(x) + e_t(x), with a common integer weight w of total n*Tw. Every set of weight Tw-j must have e_t-sum at most j*K-1, and v must be nonnegative.
  - Reduction: any allocation giving everyone at least K*Tw then uses n disjoint sets of weight exactly Tw. The search becomes a search over perfect matchings of the exact-weight hypergraph H:
    - each type needs a perfect matching inside its own {S : e_t(S) >= 0};
    - no perfect matching may be labelled consistently with the type multiset.
  - Implied clauses: every perfect matching contains an e_t-nonnegative set, because the total of e_t is nonnegative.
  - Lexicographic symmetry breaking within equal-weight goods is essential: without it CP-SAT returned UNKNOWN, and with it the instances solved in seconds.
  - EG is not in this family. At scale 2, type A fits with (Tw,K)=(6,7) and weights w=(5,5,3,3,2,2,2,1,1,0,0). Under those weights, type B's MMS bundle {19,1,1} has weight 5. EG therefore needs a different coarse weight per type, which the common-weight family excludes.
  - Results at T=20 with 4 agents:
    - 11 goods, 2+2 types: every weight vector is infeasible for (Tw,K) = (4,5), (5,4) and (10,2) with positive weights.
    - The same with up to three zero-weight goods: (5,4) has 93 vectors, all infeasible; (4,5) has 30 vectors with 1 UNKNOWN; (10,2) has 5113 vectors with 1 UNKNOWN.
    - 12-13 goods: no instance; vectors with many weight-1 goods (thousands of perfect matchings) were often UNKNOWN at 30 s.
    - 4 distinct types: mostly UNKNOWN at 30 s.
  - 5 agents, 12-13 goods, (Tw,K)=(4,5): no instance found, several UNKNOWN.
  - Uniform special case w=1, with q^2 goods, q agents and affine-plane partitions: INFEASIBLE for q=3 and q=4.
  - Conclusion: near-uniform "common weight plus small excess" constructions look unable to reach T=20. Successful instances (FST, EG) have widely spread values that are not small perturbations of a common weight.
- **Two types: intersection tables and nested-block reduction (main new tool).**
  - Fix type 0's hidden partition as canonical contiguous blocks. Describe type 1's partition by the intersection table: how many goods each type-0 block shares with each type-1 bundle, up to symmetry.
  - Solve each table with one shared CP-SAT model under assumptions. This takes about 5-15 s per table, whereas the monolithic exact model stayed UNKNOWN for hours.
  - Nested-block reduction (valid for theta <= T):
    - If a block of one type's partition lies inside a single block of the other type's partition, give it to an agent of the first type. The other n-1 agents still have (n-1)-MMS at least T on what is left. For n=3 this leaves 2 agents, solved by cut-and-choose. For n=4 it leaves a 3-agent instance with two types.
    - For n=4, if the support graph splits into two 2x2 components, cut-and-choose on each half finishes.
  - So a minimal two-type counterexample has every block of each partition meeting at least two blocks of the other.
  - For 4 agents and 11 goods, every type-0 shape with a singleton block reduces. Only shapes 3332, 4322 and 5222 remain, with 43+86+20 = 149 irreducible tables.
  - For 3 agents and 10 goods, only 622, 532, 442 and 433 remain, with 9+28+19+26 = 82 irreducible tables.
  - Sanity check: at (T,theta)=(42,41) the solver finds EG x2 at its own irreducible table, and the independent verifier confirms it.
- **Results with this tool (CP-SAT verdicts, not certified):**
  - (T,theta)=(20,20), 3 agents, 10 goods, types 2+1: every table INFEASIBLE.
    - Shapes 811, 721, 631, 622, 541 and 532 were checked on all tables.
    - Shapes 442 and 433 were checked on their irreducible tables.
  - (20,20), 4 agents, 11 goods, types 2+2: all 149 irreducible tables INFEASIBLE.
  - Combining the two: **no 4-agent, 11-good, two-type (2+2) instance with integer values and MMS >= 20 lacks an allocation giving everyone >= 20.** So EG's parameter class cannot reach 19/20 at scale 20.
  - Types 3+1 at (20,20): all 149 irreducible tables INFEASIBLE. The reduction leaves 2+1 three-agent instances or identical agents. **Hence at (20,20) every two-type, 4-agent, 11-good instance (types 2+2 or 3+1) has an allocation giving everyone >= 20.**
  - (41,40) (ratio 39/41 < 20/21), 2+2: all 82 three-agent irreducible tables (types 2+1, 10 goods) and all 149 four-agent irreducible tables are INFEASIBLE. **So no 2+2, 11-good instance has MMS >= 41 and no allocation reaching 40.**
  - (41,40), types 3+1: all 149 irreducible tables INFEASIBLE. **So at (41,40), ratio 39/41, every two-type, 4-agent, 11-good instance also has an allocation giving everyone >= 40.**
  - (62,60) (ratio 59/62 < 20/21), 2+2: all 82 three-agent and all 149 four-agent irreducible tables INFEASIBLE. Two three-agent tables (442 #14 and 433 #14) needed 4 workers and 300-1000 s; the rest took under a minute each.
  - (62,60), types 3+1: all 149 irreducible tables INFEASIBLE.
  - Net effect: EG's class (4 agents, 11 goods, two valuation types, any 2+2 or 3+1 split) cannot reach 19/20, 39/41 or 59/62 at those integer scales. Any improvement in this class would need a different scale (for example (61,59), (83,80) or (43,41)), or 3+ types, more goods, or more agents. The exact optimum over all scales is an LP question per table; see Next ideas.
- **Four agents, 11 goods, T=20, 2+2, shape 4322, monolithic exact model:** UNKNOWN again after 3600 s. The table method above settles it.

## Literature update (2026-12-18)
- **Feige–Sapir–Tauber (WINE 2021, arXiv:2104.04977).** The 1/40 gap is worst possible among all nine-item instances. No negative example exists when m - n < 6. So 3-agent searches need at least 10 goods; 9 goods cannot beat 39/40.
- **Feige–Grinberg (arXiv:2612.06238, Dec 2026).** For infinitely many n, ratio at most 1 - 1/(96 log n), using two types with n/2 agents each and m = 4n goods; the general bound is 1 - Omega(1/log n). This is asymptotic only and never beats 20/21 (96 log n > 21 for every n >= 2), so 20/21 remains the best constant upper bound.

## Next ideas (not tried)
- **Exact optimal ratio for 4 agents, 11 goods and two types.** Per irreducible table and acceptance structure, the best ratio is an LP, as in FST's method for 3 agents and 9 goods. If the optimum is 20/21, EG is optimal in its class, which would be a clean theorem. Certification would need LP duals checked in Lean or by an independent checker.
- **Other (T,theta) scales with the same 149+82 irreducible tables:** (61,59), (83,80), (43,41) and so on. Each scale takes about 30-60 CPU-min. The table-search scripts are on the fork branch `w5-mms-impossibility-tools`.
- **Three or four types.** The nested-block reduction then needs a block nested in a block of every other type, so it prunes less. A 3D intersection tensor is needed.
- **5 agents, 12 goods, two types.** The reduction leaves a 4-agent, two-type instance with at most 11 goods, which is already settled at (20,20), (41,40) and (62,60). So only the irreducible 5x5 tables for shapes 42222 and 33222 need search. Per-table models are larger (about 3 GB).
- Generalize the weighted family to one coarse weight per type (w_A != w_B), which EG needs.
