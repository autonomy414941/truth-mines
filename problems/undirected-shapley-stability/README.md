# undirected-shapley-stability
Status: open

## Current Status
- [Lean] Ready PR #784 (`https://github.com/tomato414941/truth-mines/pull/784`, branch `shapley-pos-loglog`) passed initial CI Gate and received unanimous multi-vendor review confirming novelty, significance, and mathematical soundness, with 4 concrete blocking revisions (prior-art attribution, two docstrings, and unused helper lemmas).
- [Lean] All 4 blocking review items have been resolved and pushed in commit `c8d713a403`:
  - Corrected prior-art attribution in `README.md`, `Main.lean`, and the PR body: Kawase & Makino (METR 2011-38 Theorem 18 / TCS 2013) proved $\Omega(\sqrt{\log\log n})$, Huang & Yuan (`arXiv:2612.04364` §6) identified the gap to $O(\log\log n)$, and this repository's `TruthMines.BroadcastPotential.potentialOptimal_lower` (PR #724) proved $\Omega(\log\log n / \log\log\log n)$ for potential minimizers (noting ordinary PoS lower bound for general pairs remains constant and `shapleyPoSConst` is not optimized).
  - Updated `CutSampling.lean` docstring to distinguish `karger_cut_count_choose` ($2\alpha \le |U|$) from unconditional `karger_cut_count`.
  - Updated `Compression.lean` and `README.md` to state accurately that `Heavy`/`Light` segments are pairwise and mutually edge-disjoint and `Opt` segments are pairwise edge-disjoint (may overlap equilibrium segments).
  - Removed all unused helper lemmas and orphaned dependencies across all supporting modules (`Harmonic`, `BourgainRouting`, `CutSampling`, `SparseCut`, `Compression`; 165 lines removed, 0 unused declarations remaining).
- [Lean] Re-verified after edits: full Lean build succeeded, compiled axiom audit passed on all 8 modules (`propext`, `Classical.choice`, `Quot.sound` only; 0 `sorry`, 0 `native_decide`), and static submission gate passed (0 errors, 0 warnings).

## Next Concrete Steps
1. Monitor re-run CI and follow-up review on PR #784 (`https://github.com/tomato414941/truth-mines/pull/784`).
2. Once merged, mark `undirected-shapley-stability` as `solved`.
