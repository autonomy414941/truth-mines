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

Re-proving EG's 20/21 this way takes about 50 s in total, about 17 s of it the kernel check. The code is on the fork branch `w5-mms-impossibility-tools` (Lean module `TruthMines/FourAgentMMSImpossibility/Checker.lean`, search script under `certificates/four-agent-mms-impossibility/`).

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
