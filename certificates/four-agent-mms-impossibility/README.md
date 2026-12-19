# Four-agent MMS impossibility search (work in progress, not a claim)

This branch holds tools for trying to improve the 20/21 impossibility bound for additive-goods maximin share allocations. Ezra and Garbuz (arXiv:2609.15085) give a 4-agent, 11-good instance with MMS 21 and best egalitarian value 20.

It contains no new impossibility claim.

- `search_exact.py`: an exact CP-SAT model (see its docstring). It rediscovers the Ezra–Garbuz instance at T=21 (2+2 types, partition sizes 3,3,3,2) in about 1-2 minutes.
- `exact_n.py`: the same exact model for any number n of agents. Agent groups are split recursively into balanced halves, and each split level adds 3^m three-literal clauses.
- `wsearch.py`: a structured search over "weighted exact-cover" instances (described below).
- `verify_inst.py`: an independent subset-DP check of a candidate instance. It checks the hidden partitions and confirms that no allocation reaches theta.
- `TruthMines/MMSImpossibility/Checker.lean`: generic Lean machinery for any number n of agents.
  - `bnb_sound` proves the structurally recursive branch-and-bound checker sound.
  - `not_alphaMMS_of_bnb` turns a `decide +kernel` run of that checker, together with hidden-partition sums, into non-existence of alpha-MMS allocations for alpha > (theta-1)/T.
  - `ezra_garbuz_example.lean` re-checks the Ezra–Garbuz instance (a known result) in about 25 s, of which the kernel check is about 9 s.
  - List the goods in decreasing order of value. With the original unsorted order, the kernel check went past 11 GB of memory and did not finish.

## Search observations (2026-12-18; CP-SAT verdicts, not certified)

- The exact model is INFEASIBLE for: T = theta = 20, 11 goods, 2+2 types, type-0 partition sizes (3,3,3,2). So the Ezra–Garbuz shape cannot give 19/20.
- Perturbing 2x or 3x Ezra–Garbuz while keeping its hidden partitions is INFEASIBLE for:
  - (T, theta) = (41, 40), integer radius <= 6;
  - (62, 60), radius <= 3;
  - (40, 39), radius <= 3.
- The exact model is INFEASIBLE for: type 0 at (41,40) with shape 3332, type 1 at (20,20), 2+2 types.
- The following hit the time limit (40-58 minutes each, on a heavily loaded host) without a verdict:
  - T=20 with 2+2 types, shapes 4322, 4331, 5222;
  - T=20 with 4 types, shapes 3332 and 4322;
  - (41,40) with 2+2 types, shapes 3332 and 4322;
  - (41,40) with 4 types, shape 3332;
  - mixed (20,20)+(41,40);
  - T=21 with both Ezra-Garbuz valuations excluded;
  - 12 goods: T=20 with 2+2 types (shapes 3333, 4332) and (41,40) with 2+2 types (shape 3333).

## Two types: intersection tables and nested-block reduction

`ctab.py` handles two valuation types by fixing both hidden partitions at once. Type 0's partition has canonical contiguous blocks. Type 1's partition is described by the intersection table: how many goods each type-0 block shares with each type-1 bundle, taken up to symmetry (`tables.py`). For each table one shared CP-SAT model is solved under assumptions.

Nested-block reduction (`prune.py`, valid whenever theta <= T):
- If a block of one type's partition lies inside a single block of the other type's partition, give it to an agent of the first type. The other n-1 agents still have (n-1)-MMS at least T on what is left.
  - For n = 3 this leaves a 2-agent instance, solved by cut-and-choose.
  - For n = 4 it leaves a 3-agent instance with two types.
- For n = 4, if the tables split into two 2x2 components, cut-and-choose on each half finishes.

Consequences:
- For 11 goods and 4 agents, every type-0 shape with a singleton block is reducible. Only the shapes 3332, 4322 and 5222 remain, with 43 + 86 + 20 = 149 irreducible tables.
- For 10 goods and 3 agents, only 622, 532, 442 and 433 remain, with 9 + 28 + 19 + 26 = 82 irreducible tables.

Sanity check: at (T, theta) = (42, 41), the solver finds Ezra–Garbuz x 2 at its own irreducible table, and `verify_inst.py` confirms it.

Results with the table method (CP-SAT verdicts, not certified):
- (T, theta) = (20, 20): every irreducible table is INFEASIBLE, for 3 agents with 10 goods (types 2+1) and for 4 agents with 11 goods (types 2+2 and 3+1). So no two-type, 4-agent, 11-good instance with MMS >= 20 lacks an allocation giving everyone >= 20.
- (41, 40), types 2+2 and 3+1: every irreducible table is INFEASIBLE (82 three-agent, 149 four-agent per split).
- (62, 60), types 2+2 and 3+1: every irreducible table is INFEASIBLE. Two three-agent tables needed 4 workers and up to about 1000 s.
- So the Ezra–Garbuz class (4 agents, 11 goods, two types) does not reach 19/20, 39/41 or 59/62 at these integer scales.

## Structured family: weighted exact covers

Take valuations v_t(x) = K*w(x) + e_t(x), where w is a common nonnegative integer weight with total n*Tw. Assume:
- every set of weight Tw - j has e_t-sum at most j*K - 1;
- every v_t(x) is nonnegative.

Then any allocation giving everyone at least K*Tw uses n disjoint sets of weight exactly Tw. The instance is therefore a counterexample exactly when:
- each type has a perfect matching of the exact-weight hypergraph H made of sets with e_t >= 0;
- no perfect matching of H can be labelled consistently with the agent types.

`wsearch.py` enumerates weight vectors and solves for e with CP-SAT. Breaking symmetry lexicographically among equal-weight goods is essential.

The Ezra–Garbuz instance is not in this family.

## Further observations (later on 2026-12-18; CP-SAT verdicts, not certified)

- Five agents, 11 goods, exact model:
  - INFEASIBLE at T = theta = 20 (shape 32222, types 00001 and 00011), at T = 18 (types 00011), and at T = 16 (types 00111).
  - Lifting Ezra–Garbuz to 5 agents (a good worth 21 to all, plus a copy agent) admits an allocation.
- Weighted family, 4 agents, 11 goods, T = 20, 2+2 types:
  - Positive weights: every weight vector is infeasible for (Tw, K) = (4, 5), (5, 4) and (10, 2).
  - Up to three zero-weight goods: every vector is infeasible for (5, 4).
- Weighted family, 12-13 goods or 5 agents: no instance found, though some vectors with many weight-1 goods stayed UNKNOWN.
- See the `mms-impossibility-four-agents` card on the notes branch.
