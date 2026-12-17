Status: open

### Current State (Unconditional `DHL 49 2` / `BoundedPrimeGapAtMost 1 242`)
- `[Lean]` Compiled and pushed `BitKronecker2D.lean` (Mathlib-free `Init`-only bit-shifted 2-level Kronecker 2D contraction core, 0.99s compile, 0.80 GiB RSS) and `Kronecker2D.lean` Section 4 (`packMat2DChecked_spec`, `evalDot2DNatWin_spec`, `packSignedMat2DChecked_spec`, `evalDot2DZWin_spec`, 5.3s compile, zero warnings) on branch `prime-gaps-tilted-simplex-wip` (HEAD `e0a59347c3`).
  - `[computation]` Benchmarked `decide +kernel` on 100 pre-packed `200 x 200` 2D convolutions accumulated in bit-packed form and unpacked once via `BitKronecker2D`: 24.4s total (0.24s per `200 x 200` convolution) and 3.70 GiB peak RSS (down from 70s and 11.2 GiB RSS for single unwindowed `Nat.div`/`Nat.mod` calls).
- `[Lean]` Drafted `Probe12BandTubes.lean` (all typechecking & local degree-16 `ring` proofs verified; replace `q ^ cs.length` in `sAffineTail` with iterative running power `qPow` next turn so all 6 `decide +kernel` panel checks run in < 3s).
- `[computation]` Verified zero-calculus 1D `sAffineTube` global polynomial approximation + `L^1`-norm perturbation route for `probe2Density` (`HH`, `LL`, `LH`):
  - Global 1D Chebyshev tubes (`deg = 96` for `probeH49`, `deg = 68..80` for `probeL49`) certified across uniform panels give `TOTAL delta_D <= 0.000071` (at 52/60 panels; `<= 0.000020` at `deg = 120`), well inside the verified `Ng_m = 198` (`hh = 1/375`) `d = 9` denominator margin (`+0.000304` with `|M_par|` on `H`-branch error propagation, `Rayleigh_lo = 4.0012 > 4`).
  - Also verified SVD rank `R = 20..24` separation of `bpH(r + a)` on `[0, c_H] x [0, alpha]` (`L1` Chebyshev residual `9.3e-8` at `R = 20`, `4.3e-14` at `R = 24`), reducing all 2D/3D integrals in `probe2Line1C..4C` to 1D `fastApplyPM` (`conv0`) and `sPolyInt` operations.
  - Verified 2-mode (`T_0, T_{48}`) endpoint adjustment `< 2.1e-10` enforces `P_bg(0) = P_bg'(0) = 0` identically so `bgCorrW_poly` has zero boundary jumps across `X = Y_1` and `Y = Y_2`.

### Next Steps
1. Finish compiling `Probe12BandTubes.lean` (using iterative running power in `sAffineTail` for < 3s `decide +kernel`) and complete `Probe12MomentsCert.lean` (certified `Mp_*` and `A_*` half-cell kernels for `K_L, K_H, K_{LL}, K_{HH}, K_{LH}`).
2. Implement `PeanoQuadrature2D.lean` + `Denom49Cert*.lean` shards (using `BitKronecker2D` `evalDot2DZWin` / `evalDot2DNatWin` + `decide +kernel`) + `UnconditionalPrimeGap242.lean` (`DHL 49 2` and `BoundedPrimeGapAtMost 1 242`).
3. Unbundle weaker standalone claims per `REVIEW.md`, run `verify_lean.py --compiled --require-compiled`, `check_submission.py`, and `check_prior_art.py`, and open the PR.
