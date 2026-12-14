# Pure-Kernel Formalization of `Θ(C₇) > 3.258840783182449645800016987965`

End-to-end Lean 4 formalization of the `700`-coordinate cross-decomposition independent-set lower bound for the Shannon capacity of the seven-cycle $C_7$, proved purely inside Lean's kernel (`by decide +kernel`, zero `native_decide`, zero `sorry`, standard axioms only):

$$
\Theta(C_7) \ > \ \frac{3258840783182449645800016987965}{10^{30}} \ = \ 3.258840783182449645800016987965.
$$

See [`certificates/seven-cycle-rectangle-repacking`](../../certificates/seven-cycle-rectangle-repacking/README.md) for the mathematical construction, prior-work comparison against Tandon (`arXiv:2608.30273`), LaVerdi, Sparks, Ahmed (`doi:10.5281/zenodo.24837393`), and the earlier rectangle-repacking certificate, as well as standalone Python replay scripts.

## Main Formally Verified Results

* **Strong Product Graph Powers and Rational Root Lower Bounds ([`StrongProductCapacity.lean`](StrongProductCapacity.lean))**:
  Defines the $d$-fold strong power `strongPower G d` on `Fin d → V` (`f ≠ g ∧ ∀ i, f i = g i ∨ G.Adj (f i) (g i)`), proves supermultiplicativity of independence numbers under `Fin.addCases` word concatenation (`mul_le_indepNum_strongPower_add`, `pow_le_indepNum_strongPower_mul`), defines `shannonCapacity G`, and proves `shannonCapacity_gt_of_indepSet`: any finite independent set $S \subseteq V(G^{\boxtimes d})$ ($d > 0$) with $|S| \ge M$ and $q^d < p^d M$ ($p > 0$) certifies $q / p < \Theta(G)$.
* **Pure-Kernel Grammar, Bitwise Block-Transpose Symmetry, and `PureKernelStreamEngine`-Backed Bitwise `PTree` Tile Evaluators ([`GrammarEvaluator.lean`](GrammarEvaluator.lean), [`FastSymmEvaluator.lean`](FastSymmEvaluator.lean), [`BitwiseSymmEvaluator.lean`](BitwiseSymmEvaluator.lean), [`BitwiseSymmSoundness.lean`](BitwiseSymmSoundness.lean), [`CompactTileEvaluator.lean`](CompactTileEvaluator.lean), [`CompactTileSoundness.lean`](CompactTileSoundness.lean), [`EvaluatorSoundness.lean`](EvaluatorSoundness.lean), [`TileSoundness.lean`](TileSoundness.lean))**:
  Builds on `TruthMines.Core.PureKernelStreamEngine` (`PTree`, `ptreeLookupFast`, `forceNatK`, `bitIsSet`, `natLt`) and `TruthMines.Core.PureKernelStreamSoundness` together with shared binary fuel DAGs (`BLoop`) and `14`-level unrolled `BST.casesOn` lookups (`bstGet14`), an `8`-stage GMP bitwise delta-swap `256 × 256` block-transpose symmetry verifier (`checkBwSymmBlockBatch`), and a pure-bitwise `256`-bit band-grouped `1`-bit boolean Kronecker tile evaluator (`checkCompactTileBatch`) checking diagonal intra-row separation directly and verifying all off-diagonal `v`-lanes in a single bitwise mask test.
* **Explicit Flat-Word Grammar Soundness ([`GrammarSoundness.lean`](GrammarSoundness.lean), [`ShardHelpers.lean`](ShardHelpers.lean))**:
  Defines `ValidShape d nG sizes sepByA` directly over actual finite codes `words : ℕ → Finset (Fin d → Fin 7)` of pairwise `WordSeparated (SimpleGraph.cycleGraph 7)` words and establishes closed soundness theorems for `letter`, `mixed`, and single/multi-shard `product` shapes (`validShape_of_letter`, `validShape_of_mixed`, `validShape_of_directProduct`, `validShape_of_singleBatchProduct`, `validShape_of_tiledProduct`, `validShape_of_fastShardedProduct`, `validShape_of_localShardedProduct`).
* **Demand-Pruned Cross-Decomposition DAG Certificate Suite and Closed Root Bound ([`MainTheorem.lean`](MainTheorem.lean), [`Questions.lean`](Questions.lean))**:
  Verifies all reachable shapes from root `(global shape 59, state 0)` directly from the `7`-letter alphabet `UnitLetter` (including `20`-state width-`55` `FiftyFiveCross` and `21`-state width-`80` `OctogesimalCross`, the demand-pruned projection of `23`-state `U80` omitting unreferenced `U80` states `6` and `7`), proves `exists_sevenCycle_sevenHundred_indepSet` for the `360`-digit integer $M$, checks $q^{700} < (10^{30})^{700} M$ in the kernel, and concludes `shannonCapacity_sevenCycle_gt_crossDecomposition` and `#frontier` registration.
