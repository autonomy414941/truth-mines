# undirected-shapley-stability
Status: open


## Current Status
- [argument] Target: formalize the O(log log n) upper bound on the social cost of every global minimizer of Rosenthal's potential (and hence `bestNashSocialCost` and `priceOfStability`) for general undirected Shapley network design games with arbitrary terminal pairs, improving Mamageishvili (arXiv:2612.09624) O((log log n)^2) to O(log log n) and matching the merged PR #724 Omega(log log n / log log log n) lower bound up to log log log n.
- [Lean] Six of eight modules in `TruthMines.ShapleyPoSLogLog` are compiled cleanly (0 errors, 0 `sorry`) and committed on branch `shapley-pos-loglog`: `Harmonic`, `Recurrence`, `BourgainRouting`, `CutSampling`, `SparseCut`, and `Compression` (3,460 lines).
- [Lean] `Charging` (1,934 lines written, 0 `sorry`):
  - Lines 1–716 (`Helpers`, `WalkRealization`, `ParamBounds`, `ActiveLift`) compiled cleanly with 0 errors and 0 `sorry` (`isPureNash_of_rosenthalMinimizer`, `pigeonhole_weighted_assign`, `harmonicSum_mul_le_mul_add`, `charging_param_bounds`, `origToActive`, `activeChain_realize_walk`).
  - Lines 717–1934 (`DeviationConstruction`: `list_countP_eq_card_fin_filter`, `sum_countP_eq_card_sigma`, `exists_colored_deviations`) are written with 0 `sorry` and ran their first build check; ~40 minor Lean API/syntax errors remain (e.g., `Finset.filter_card_add_filter_neg_card_eq_card`, `ActiveStep.origSteps`, `Sym2.isDiag_iff_proj_eq`, `Fin.sum_univ_get`, minor `assumption` / `whnf` heartbeat budget on `exists_colored_deviations`).
  - Remaining in `Charging`: fix the ~40 minor Lean API errors in lines 717–1934, then append `band_potential_inequality` (~150 lines) combining `isPureNash_of_rosenthalMinimizer`, `exists_compressedNetwork`, `exists_colored_deviations`, and `charging_param_bounds` with `K = 5` and `C_band = 2^38 + 200`.
- [Lean] Remaining modules to write after `Charging`:
  - `Main`: prove `rosenthalMinimizer_socialCost_le_logLog`, `bestNashSocialCost_le_logLog`, and `priceOfStability_le_logLog` on `ShapleyNetworkGame` via `close_squared_threshold_recurrence` + `band_potential_inequality` (handling `n = 0` and `optSocialCost = 0`).
  - Module README documenting theorem names, proof architecture, and prior art (Mamageishvili arXiv:2612.09624, Huang & Yuan arXiv:2612.04364 §6, Kawase & Makino TCS 2013, merged PR #724).

## Next Concrete Steps
1. Fix the ~40 minor Lean 4 API/tactic errors in `Charging` lines 717–1934 (and raise `maxHeartbeats` or split `exists_colored_deviations` if needed so it compiles cleanly).
2. Append `band_potential_inequality` to `Charging`, verify 0 errors / 0 `sorry`, and commit.
3. Write, compile, and commit `Main` and the module README.
4. Run full Ready-PR verification gates (targets check, full build, compiled verification, submission check, prior-art check), push `shapley-pos-loglog`, and open a Ready PR.
