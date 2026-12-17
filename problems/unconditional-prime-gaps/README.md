Status: open

### Current State (Unconditional `DHL 49 2` / `BoundedPrimeGapAtMost 1 242`)
- `[Lean]` Compiled and pushed 52 Lean 4 modules on branch `prime-gaps-tilted-simplex-wip` (`0` `sorry`, `0` `native_decide`, standard 3 axioms only):
  - `ProbedOrdinarySieve*` + `ProbedEulerAsymptotics`: unconditional master sieve reduction `unconditional_dhl_of_canonical_probed_coordPoly_rayleigh`.
  - `ChebyshevTubeAlgebra`, `BackgroundSimplexPeel`, `ActiveBackgroundTree`: polynomial tube algebra, 45..49-site simplex peeling, active-background correlation tree collapse.
  - `Witness49Bg*` + `Witness49Num*` + `Witness49Numerator`: exact `S = 54` dyadic `K = 49` witness, 75 certified `S_R = 88` background tubes `inChebTube_bgDensity49`, and certified numerator bound `twoArrayMarginalEnergy_49_ge : (3957655 : ℝ) / 1000000 ≤ 49 * twoArrayMarginalEnergy α49 β49 0 F49 U49`.
  - `KroneckerPolyMul` + `Kronecker2D`: Peano-free 1D and 2-level 2D balanced-tree Kronecker unsigned/signed convolution (`fastConv2DNatGuarded`, `fastConv2DZGuarded`, `fastConv1DNatGuarded` with `getD` equivalence theorems, compiled in 4.8s with zero warnings).
- `[computation]` Completed 100%-Lean-synced `Ng_m = 198` (`N_sub = 396`, `hh = 1/375`) full 5-branch denominator verification against target ceiling `3957655 / 4000000 = 0.9894137500`:
  - `D_val = 0.9889398320` (`v0 = 1.04441536`, `v_1ll = 0.04509864`, `v_2hh = 0.00319717`, `v_L = 0.43741309`, `v_H = -0.54118442`).
  - Fast `d = 9` (`200 x 200` inside `512 x 512`) 4-parity `Mp_exact` + rank-3 diagonal `T_tri - T_sq` on `I - J in {0, 21}` + single-macro-pooled `A_mac_max` + pure rational constants (`13/200` Peano, `25/16` Lebesgue, `5/4`-combined `D^3`, `lx_max`): `D_err = 0.0003772609`, `D_hi = 0.9893170930 < 0.9894137500` (margin `+0.0000966570`, `Rayleigh_lo = 4.00039080 > 4`; with `M_par` on `H`-branch error steps, `D_hi = 0.9891102189`, margin `+0.0003035311`, `Rayleigh_lo = 4.00122749 > 4`).
- `[argument]` Verified 1D dimension collapse of `probe2H2dC` (`conv1Dx + conv1Dy = 0` identically on `[0, inf)^2`) and `probe2Line1C..4C`, exact piecewise degree-`<= 35` polynomial structure of `probe2Density`, and pure triangle-inequality `|D^3_x K2|` bounds (`L2_diag <= 3680`, `L3_diag <= 3034` for `HH`), bounding quarter-grid `P_2` kernel perturbation to `<= 0.000123`.
- `[Lean]` Implementation note for next turn: discharge concrete matrix convolution certificates in the C++ kernel via `Eq.refl` (`rfl`) with custom structural accessors (as in `Witness49Numerator.lean`), avoiding Meta `whnf` `decide` unfolding on `List.getD` or `Bcol^(2^9)`.

### Next Steps
1. Implement `Probe2RealEnclosure.lean` (real-space `probe1Density` & 1D-collapsed `probe2Density` exact piecewise-polynomial evaluation + `|D^3 K2|` interpolation enclosure producing certified `M12` and `A` half-cell kernels).
2. Implement `DyadicIntervalEnclosure.lean` + `UnconditionalPrimeGap242.lean` (kernel `rfl` `d = 9` tree evaluation proving `0 < denom` and `denom < 3957655 / 4000000`, deducing `DHL 49 2` and `BoundedPrimeGapAtMost 1 242`).
3. Unbundle weaker standalone claims per `REVIEW.md`, run `verify_lean.py --compiled --require-compiled`, `check_submission.py`, and `check_prior_art.py`, and open the PR.
