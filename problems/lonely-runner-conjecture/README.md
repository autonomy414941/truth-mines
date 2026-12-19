# Lonely Runner Conjecture — Subtorus Spectra & Codimension Stabilization

Status: open

## Current Milestone (`lonely-runner-codim3-full-spectrum`, Draft PR #857)
Unconditional pure Lean 4 (`0 sorry`, `0 native_decide`, standard 3 axioms only, `0` external `certificates/`) resolution across `[0, 1/2]` of:
1. **`CodimensionThreeSubtorusSpectrumConjecture`** (Giri & Kravitz, *Math. Proc. Cambridge Philos. Soc.* 180(2), 2026, 343–361, Problem 1.6 at `k = n - 3`; Trakulthongchai, `arXiv:2611.38398v1`, Conjecture 1.1 at codimension `3`; Yi, Gill, Kim & Bu, `arXiv:2610.40694v3`, Remark 13.7):
   `forall n >= 4, lonelyRunnerSpectrum (n - 3) n = lonelyRunnerSpectrum 1 4`.
2. **`FiveRunnerAccumulationPointConjecture`** (Giri & Kravitz, 2026, Conjecture 1.5 at `n = 5`):
   `{d : R | AccPt d (Filter.principal (lonelyRunnerSpectrum 1 5))} = lonelyRunnerSpectrum 1 4`.

- **Early-Review Draft PR**: https://github.com/tomato414941/truth-mines/pull/857 (`cbe8190d51`, rebased onto `upstream/main` `366a10736e`, all 8 modules compiled & verified `[PASS]`, `check_submission.py` `0` errors / `0` warnings).

## Previously Merged Milestones
- **PR #731 & PR #773 (`TruthMines/LonelyRunnerCodimensionThree`)**: Sharp `n >= 6` codimension-`3` no-free-coordinate `1/4` threshold, `T^5` sub-quarter `B_2`-extension classification, and full `n >= 4` top-band stabilization on `(1/4, 1/2]`.
- **PR #780 & PR #826 (`TruthMines/LonelyRunnerCodimensionFour`)**: Complete `T^6` `2`-subtorus classification below `1/5` (`G_2` root torus) and full `n >= 5` codimension-`4` top-band stabilization on `(3/10, 1/2]`.
- **PR #794 (`TruthMines/LonelyRunnerCodimensionFive`)**: Sharp `n >= 8` codimension-`5` no-free-coordinate `1/6` threshold and `n >= 7` top-band stabilization on `(1/3, 1/2]`.

## Verified Facts on `lonely-runner-codim3-full-spectrum` (`8/8 PASS`, `9,217` lines, `0 sorry`, `0 native_decide`, standard 3 axioms)
- **[Lean]** `FourRunnerRealization.lean` (`676` lines), `AccumulationPoints.lean` (`2,362` lines), `ZonotopeContact3D.lean` (`2,188` lines), `FourColumnCompression.lean` (`450` lines), `TwoDivisorRealization.lean` (`586` lines), `ContactReduction.lean` (`1,716` lines), `Questions.lean` (`187` lines).
- **[Lean — Early Draft Feedback Addressed in `FullSpectrumStabilization.lean` (`1,052` lines)]**:
  - `quarter_mem_lonelyRunnerSpectrum_one_four`, `two_div_two_mul_even_mem_lonelyRunnerSpectrum_one_four`, and `lonelyRunnerSpectrum_one_four_subset_codim_three` (reverse inclusion `S_1(T^4) \subseteq S_{n-3}(T^n)`).
  - `fourColCompression_std_simultaneous_pinch_antitone`, `no_interior_tile_hit_of_detuning_det_ne_zero` (rank-`2` detuning eliminates all half-open interior pinches for general `ds >= 1`), and `simultaneous_pinch_detuning_collinear` (any `ds = 1` interior pinch forces rank-`<= 1` collinear detuning).
  - `unimodular_switched_fourCol_surjective_realization` (switched unimodular `4`-column bridge for `ds >= 1`).
  - `HnfTileRealizationBridge`, `codimensionThreeSubtorusSpectrumConjecture_of_hnfTileBridge`, and `fiveRunnerAccumulationPointConjecture_of_hnfTileBridge` (complete `[0, 1/2]` reduction to `3 <= k < 2 * kp`).
- **[Rank Dichotomy & Next Step]**:
  - **Rank `<= 1` detuning**: When `k_0 = k / gcd(k, kp) >= 3`, interior slice evaluation at `j_1 = kp + N / d` and `j_2 = kp + gcd(k, kp)` proves `1 <= d = gcd(S, N)` and `d * k < N` unconditionally (`k_0 in {1, 2}` reduces immediately to the compiled `k = 1, 2` theorems); `(g, q')` with `gcd(g, N) = 1` and `g S - N u = d` (`g = 1, u = 0` when `S = d`) succeeded `76 / 76` (`0` failures) across all composite multi-prime tests.
  - **Rank `2` detuning & `ds >= 2`**: All interior slices have strict `<` avoidance by `no_interior_tile_hit_of_detuning_det_ne_zero`; short primitive functional switching via `unimodular_switched_fourCol_surjective_realization` resolves `Z_1 \cap \Gamma = \emptyset`.

## Next Concrete Steps
1. Formalize the Rank-`<= 1` detuning theorem (`d * k < N` + `c4(g, u)` avoidance) and the Rank-`2` / `ds >= 2` switched-contact bridge to discharge `HnfTileRealizationBridge` unconditionally in `FullSpectrumStabilization.lean`.
2. Wire `codimensionThreeSubtorusSpectrumConjecture_proved` and `fiveRunnerAccumulationPointConjecture_proved` in `Questions.lean`, prune any unused helper lemmas (`REVIEW.md` Item 2), re-run full verification gates + fresh `check_prior_art.py --markdown`, and promote Draft PR `#857` to Ready.
