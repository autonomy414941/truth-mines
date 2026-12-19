# additive-efx-three-types-four-agents (Draft PR #487)

Status: parked

## Current State (Parked at `d0fcbab811` on Draft PR #487)
- `[Lean]` Cleanly compiled and pushed to Draft PR `#487` (`0 sorry`, `0 warnings`, `0 native_decide`, standard 3 axioms `[propext, Classical.choice, Quot.sound]`):
  - `AlmostCommonWorst.lean`, `RealTypedEFX.lean`, and `ThreeZerosComplete.lean` (`m 0 >= 3` complete for 4 agents, 3 good types over `Z` and `R`).
  - `OneZeroWalk.lean`, `OneZeroForcedA.lean`, `OneZeroM1Eq4.lean` (+ `OneZeroM1Eq4Part*`), `OneZeroM1Eq5.lean` (+ `OneZeroM1Eq5Part*`), `OneZeroM1Ge5Aux.lean`, and `FarkasRUP.lean` (`m 0 = 1` complete through `M_1 <= 5` for all `M_2 >= M_1`, plus `one_zero_reduces_to_cardA2_M1_ge_five`).
  - `TwoZerosPeeling.lean`, `TwoZerosScarceSubfav.lean`, `TwoZerosScarceThreeGroup.lean`, `TwoZerosSpillover.lean`, `SubfavSymmetryWaterfill.lean`, and `TwoZerosAux.lean` (`m 0 = 2` reduced to `two_zeros_reduces_to_sorted_m1_le_m2` and `two_zeros_sorted_reduces_to_22_and_31`).
- `[argument]` Parked by decision to halt large-scale linear-arithmetic case-split certificate generation (`> 60k` lines across `m 0 = 2` and `m 0 = 1, M_1 >= 6` slices) in favor of structural/algorithmic approaches (envy/champion-graph cycle elimination and monotone potentials) targeting general-`N` additive EFX directly. Draft PR `#487` remains open as preserved reference work.
