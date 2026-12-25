# Three-Agent Additive Maximin Share Fair Division (`TruthMines/Results/ThreeAgentMMS`)

Formal Lean 4 proof and exact finite-polytope reduction proving that every three-agent indivisible-goods
fair-division instance with nonnegative additive valuations admits a **`(12 / 13)`-maximin-share**
allocation (`0.923076923...`), strictly improving the `11 / 12` (`0.916666667...`) lower bound of
Uriel Feige and Alexey Norkin (*Improved maximin fair allocation of indivisible items to three agents*,
`arXiv:2205.05363`, May 2022) toward the `39 / 40` (`0.975`) upper bound of Feige, Sapir, and Tauber
(WINE 2021).

## Architecture

1. **`Defs.lean`**: Exact model of `n`-partitions (`IsPartition`), additive bundle values (`bundleVal`),
   proportional shares (`proportionalShare`), Budish's maximin share (`maximinShare`), attainment of
   optimal MMS partitions (`exists_isPartition_maximinShare`), and universal 3-agent approximation
   (`ThreeAgentAdditiveGoodsMMS`).
2. **`CutAndChoose.lean`**: Exact 3-agent asymmetric lone-bundle Cut-and-Choose
   (`exists_three_agent_of_bundle_goods`), non-unanimous divider allocation
   (`exists_three_agent_of_distinct_bundles_goods`), and the singleton heavy-item reduction
   (`alphaMMSGoods_of_singleton`).
3. **`AtomicTensor.lean`**: Lossless `3 × 3 × 3` (`Atom27`) intersection compression across all three
   agents' optimal MMS partitions (retaining exact unit-slice normalization `IsUnitSliceTensor27` for
   all three agents without relaxing the third agent to proportional share), off-diagonal hard-slice
   bounds (`IsHardSliceTensor27Goods`), 48-fold commuting symmetry breaking (`IsSymHardTensor27Goods`
   and `threeAgentAdditiveGoodsMMS_of_noSymHardTensor27`), and the **Paired Cut-and-Choose dichotomy**
   (`IsSymHardTensor27Goods.paired_cnc_dichotomy`): for any subset `S ⊆ atomSlice i₁ s` of a cutter's
   unit slice, if no `α`-MMS partition exists then the other two agents must *simultaneously* satisfy
   `w_j(S) < α` or *simultaneously* satisfy `w_j(S) > 3 - 2α`.
4. **[`Statement.lean`](Statement.lean), [`ProofTree.lean`](ProofTree.lean), and [`Solution.lean`](Solution.lean)**: Exact integer representation (`ExactRow`) of the 116-row linear inequality system
   on `81` nonnegative variables (`w ≥ 0`), recursive `ProofNode` specification (`leaf`, `splitCnC`,
   `splitPart`), integer Motzkin transposition checker (`checkLeaf`, `checkRootProof`), formal soundness
   theorem (`checkRootProof_sound`, handling strict `<` and non-strict `≤` inequalities directly on
   `IsSymHardTensor27Goods` with zero closure gap), and the main theorem
   `threeAgentAdditiveGoodsMMS_twelve_thirteenths` (linked to [`certificates/three-agent-additive-mms`](../../../certificates/three-agent-additive-mms/README.md)).
