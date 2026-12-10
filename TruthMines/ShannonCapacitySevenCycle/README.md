# Pure-Kernel Formalization of `Θ(C₇) > 3.258840783182449645800016987965`

End-to-end Lean 4 formalization of the `700`-coordinate cross-decomposition independent-set lower bound for the Shannon capacity of the seven-cycle $C_7$, proved purely inside Lean's kernel (`by decide +kernel`, zero `native_decide`, zero `sorry`, standard axioms only):

$$
\Theta(C_7) \ > \ \frac{3258840783182449645800016987965}{10^{30}} \ = \ 3.258840783182449645800016987965.
$$

See [`experiments/seven-cycle-rectangle-repacking`](../../experiments/seven-cycle-rectangle-repacking/README.md) for the mathematical construction, prior-work comparison against Tandon (`arXiv:2608.30273`), LaVerdi, Sparks, Ahmed (`doi:10.5281/zenodo.24837393`), and the earlier rectangle-repacking certificate, as well as standalone Python replay scripts.

## Main Formally Verified Results

* **Strong Product Graph Powers and Rational Root Lower Bounds ([`StrongProductCapacity.lean`](StrongProductCapacity.lean))**:
  Defines the $d$-fold strong power `strongPower G d` on `Fin d → V` (`f ≠ g ∧ ∀ i, f i = g i ∨ G.Adj (f i) (g i)`), proves supermultiplicativity of independence numbers under `Fin.addCases` word concatenation (`mul_le_indepNum_strongPower_add`, `pow_le_indepNum_strongPower_mul`), defines `shannonCapacity G`, and proves `shannonCapacity_gt_of_indepSet`: any finite independent set $S \subseteq V(G^{\boxtimes d})$ ($d > 0$) with $|S| \ge M$ and $q^d < p^d M$ ($p > 0$) certifies $q / p < \Theta(G)$.
* **Pure-Kernel Grammar, Karatsuba Block-Transpose Symmetry, and `2D` Horner–Kronecker Polynomial Tile Evaluators ([`GrammarEvaluator.lean`](GrammarEvaluator.lean), [`FastSymmEvaluator.lean`](FastSymmEvaluator.lean), [`EvaluatorSoundness.lean`](EvaluatorSoundness.lean), [`TileSoundness.lean`](TileSoundness.lean))**:
  Implements an `Init`-only first-order evaluator using shared binary fuel DAGs (`BLoop`) and balanced binary search trees (`BST`) over `256`-bit hexadecimal separation band masks, a divide-and-conquer `256 × 256` block-transpose symmetry verifier (`checkFastSymmBlockBatch`), and a hinted `2D` Horner–Kronecker polynomial tile evaluator (`checkProductTile`) verifying up to `64` right-hand columns simultaneously via big-integer `Nat.mul` inside GMP with runtime non-overflow guards (`expectedVTerms * B^V < X` and `|row[u]| * max |row[v]| < B`), plus complete `2D` upper-triangular coverage (`checkTileListCovers`).
* **Explicit Flat-Word Grammar Soundness and Associative Re-Parenthesization ([`GrammarSoundness.lean`](GrammarSoundness.lean), [`ShardHelpers.lean`](ShardHelpers.lean))**:
  Defines `ValidShape d nG sizes sepByA` directly over actual finite codes `words : ℕ → Finset (Fin d → Fin 7)` of pairwise `WordSeparated (SimpleGraph.cycleGraph 7)` words, proves strict associativity of flat word concatenation (`castWord_concatWords_assoc` and `flatWordSet_reparenthesization_eq`), and establishes closed soundness theorems for `letter`, `mixed`, and single/multi-shard `product` shapes (`validShape_of_letter`, `validShape_of_mixed`, `validShape_of_singleBatchProduct`, `validShape_of_tiledProduct`, `validShape_of_fastShardedProduct`).
* **Demand-Pruned Cross-Decomposition DAG Certificate Suite and Closed Root Bound ([`MainTheorem.lean`](MainTheorem.lean), [`Questions.lean`](Questions.lean))**:
  Verifies all reachable shapes from root `(global shape 59, state 0)` (including the associative width-`55` unification `FiftyFiveCross` and width-`80` unification `OctogesimalCross` replayed directly from the `7`-letter alphabet `UnitLetter`), proves `exists_sevenCycle_sevenHundred_indepSet` for the `360`-digit integer $M$, checks $q^{700} < (10^{30})^{700} M < (q + 1)^{700}$ in the kernel, and concludes `shannonCapacity_sevenCycle_gt_crossDecomposition` and `#frontier` registration.
