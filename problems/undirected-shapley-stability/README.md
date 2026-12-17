# undirected-shapley-stability
Status: solved

## Resolution
- [Lean] Merged in PR #784 (`https://github.com/tomato414941/truth-mines/pull/784`, merged `2026-12-17T13:31:52Z` after unanimous 2/2 multi-vendor `APPROVE` and passing `CI Gate`).
- [Lean] Formalizes an unconditional $O(\log \log n)$ upper bound on the social cost of every global minimizer of Rosenthal's potential (`rosenthalMinimizer_socialCost_le_logLog`), the best pure Nash equilibrium social cost (`bestNashSocialCost_le_logLog`), and the price of stability (`priceOfStability_le_logLog`, `exists_const_priceOfStability_le_logLog`) for general undirected Shapley network design games (`TruthMines.ShapleyNetworkDesignPoS.ShapleyNetworkGame`) in `TruthMines/ShapleyPoSLogLog/` (8 Lean modules + README, zero `sorry`, standard axioms only), improving Mamageishvili (`arXiv:2612.09624`, Theorem 2) $O((\log \log n)^2)$ to $O(\log \log n)$ and matching `TruthMines.BroadcastPotential.potentialOptimal_lower` (PR #724) for potential minimizers up to a $\log \log \log n$ factor.
