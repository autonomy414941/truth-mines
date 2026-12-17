# undirected-shapley-stability
Status: open

## Current Status
- [Lean] Ready PR opened: https://github.com/tomato414941/truth-mines/pull/784 (branch `shapley-pos-loglog`, rebased onto current `upstream/main`).
- [Lean] Formalizes an unconditional $O(\log \log n)$ upper bound on the social cost of every global minimizer of Rosenthal's potential (and hence `bestNashSocialCost` and `priceOfStability`) for general undirected Shapley network design games with arbitrary terminal pairs (`TruthMines.ShapleyNetworkDesignPoS.ShapleyNetworkGame`), improving Mamageishvili (`arXiv:2612.09624`, Theorem 2) $O((\log \log n)^2)$ to $O(\log \log n)$ and matching the merged PR #724 $\Omega(\log \log n / \log \log \log n)$ potential-optimal lower bound up to $\log \log \log n$.
- [Lean] All 8 Lean modules in `TruthMines.ShapleyPoSLogLog` (`Harmonic`, `Recurrence`, `BourgainRouting`, `CutSampling`, `SparseCut`, `Compression`, `Charging`, `Main`) plus the module README are complete and compiled with 0 errors, 0 `sorry`, and 0 `native_decide`:
  - Headline theorems in `Main`: `shapleyPoSConst`, `shapleyPoSConst_pos`, `exists_rosenthalMinimizer`, `rosenthalMinimizer_socialCost_le_logLog`, `bestNashSocialCost_le_logLog`, `priceOfStability_le_logLog`, `exists_const_priceOfStability_le_logLog`.
  - All local verification gates passed: target selection (8 changed, 0 downstream, 0 deleted), full Lean build, compiled axiom audit (`propext`, `Classical.choice`, `Quot.sound` only), static submission gate (0 errors, 0 warnings), and external prior-art check (`complete=true`, included in PR body).

## Next Concrete Steps
1. Monitor CI and review feedback on PR #784 (`https://github.com/tomato414941/truth-mines/pull/784`).
2. Address any reviewer comments if requested; once merged, mark the card `solved`.
