Status: open

### Current State (Unconditional `DHL 49 2` / `BoundedPrimeGapAtMost 1 242`)
- `[Lean]` Compiled, verified (zero errors, zero warnings, zero `sorry`), and pushed on branch `prime-gaps-tilted-simplex-wip` (HEAD `f857d348d2`):
  - `BitKronecker2D.lean` & `Kronecker2D.lean`: Mathlib-free bit-shifted 2-level Kronecker 2D contraction engine (`evalDot2DNatWin_spec`, `evalDot2DZWin_spec`).
  - `BitClenshaw.lean` & `Probe12BandTubes.lean` & `Probe12BandTubesHi.lean`: bit-packed 1D Clenshaw affine Chebyshev tube verifier certifying global 1D tubes for `bH` (`deg 96`, `eps 5.73e-8`), `bpH` (`deg 140`, `eps 2.83e-7`), `bL` (`deg 68`, `eps 7.56e-9 / 1.59e-8`), and `bpL` (`deg 88 / 104`, `eps 7.23e-8 / 4.50e-8`) on `[0, LHH49]` and `[0, LLL49]`.
  - `PeanoQuadrature2D.lean`: formal `Q2`/`P2` vertex-to-cell Lebesgue bound (`25/16`) and rational `C^3` Peano remainder (`(13/200) * h^3`).
  - `Probe12L1Perturb.lean`: formal `probe2Density_eq_trunc`, `probe2H2dR_self` / `probe2H2dR_symm_add` cancellation, and zero-calculus `L^1`+`sup` perturbation bounds `abs_probe1Density_sub_le` and `abs_probe2KernelR_trunc_sub_le` (certified tubes give total denominator perturbation `delta_D ≈ 5.04e-5`, ~16% of the `3.04e-4` margin to `0.98941375`).
  - `BitClenshaw2D.lean` (`8.7s`, 4.14 GiB RSS): bit-packed 2D Clenshaw shift-separation verifier (`bitCheb2DSepChecked`, `abs_evalChebScaled_add_sub_sep_le`).
  - `Probe12ShiftSep.lean` (`206s`, 9.02 GiB RSS): all 9 kernel-certified 2D Chebyshev shift-separations `P(a + b) ≈ ∑_k U_k(a) V_k(b)` (`bH/bpH/bL/bpL` on `[0, cH] × [0, 2α]`, `bL/bpL` on `[0, cL] × [0, 2α]`, and `bH/bL` on `[0, α] × [0, α]`, `l1` residuals `1.08e-9` to `8.67e-8`).
- `[computation]` Verified the exact 1D-integral reduction of all 4 lines (`L1`–`L4`) of `probe2KernelR_trunc` on `0 ≤ y ≤ x ≤ α` for global 1D polynomial inputs (using the `tent(x, y, u) = (x+y-u)_+ - (x-u)_+ - (y-u)_+` identity, `B(w) = ∫_0^w b`, and `w = r - z` change of variables), matching the 15-digit panel-exact reference for `HH`, `LL`, and `LH`.

### Next Steps
1. Implement `Probe12KernelCert.lean`: use `Probe12ShiftSep` + `Probe12L1Perturb` and the verified `L1`–`L4` 1D-integral reduction to certify the `N_sub = 396` cell moments (`M12`/`Mp`/`A_ker`) and `K_ak`/`dK_ak` bounds for `K1_H`, `K1_L`, `K2_HH`, `K2_LL`, `K2_LH`.
2. Implement `BgBase198Cert.lean` (leaf arrays `W_*`, `E_*`, `D3_*` from `Witness49BgDensity.lean`) and sharded `Denom49Cert*.lean` (using `BitKronecker2D` `evalDot2DZWin`/`evalDot2DNatWin` via `decide +kernel`), proving `canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 < 3957655 / 4000000`.
3. Assemble `UnconditionalPrimeGap242.lean` (`DHL 49 2` and `BoundedPrimeGapAtMost 1 242`), unbundle weaker standalone claims per `REVIEW.md`, run all verification gates (`verify_lean.py --compiled --require-compiled`, `check_submission.py`, `check_prior_art.py`), and open the Ready PR.
