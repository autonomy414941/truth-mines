# Inverse Galois Problem over Q — SL_2(F_17)

Status: open

## Target
Construct an explicit degree-4896 Galois extension M / Q and formalize unconditionally in Lean 4 (v4.35.0, Mathlib v4.35.0) that `IsGalois ℚ M` and `Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`, together with the root existential theorem `exists_galois_extension_rat_sl2f17` stated purely in standard Mathlib types.

## Literature & Novelty Verification
- [argument] Prior art audit confirmed that while `PSL_2(F_l)` is realized over `Q` for all primes `l >= 5` (Zywina, Duke Math. J. 2015), `SL_2(F_l)` was previously realized over `Q` only for `l in {2, 3, 5, 7, 11, 13, 19}` (Sonn 1980, Mestre 1990/1994, Klueners 2000, and Karabiyik `arXiv:2609.03946v1`, September 2026 for `l = 13, 19`). Both Klueners (`l = 11`) and Karabiyik (`l = 13, 19`) rely on Boege's trace-form criterion (`l === 3, 5 (mod 8)`), whereas for `l === +-1 (mod 8)` the pullback of the Schur double cover of `A_{l+1}` to `PSL_2(F_l)` splits as `{+-I} x PSL_2(F_l)` (`arXiv:2609.03946v1`, Section 2.1). Thus `l = 17` (`17 === 1 (mod 8)`, order `4896`) is the smallest prime for which `SL_2(F_l)` over `Q` was open.

## Verified Progress
- [Lean] Merged latest `main` cleanly (`0` trust-boundary diffs, `check_submission.py` PASS with 0 errors and 0 warnings), authored package documentation `README.md`, and backed up all 27 Lean modules + `README.md` to branch `inverse-galois-over-q`.
- [Lean] Splitting `wGamSigmaOk18_cert` into two 4-product declarations (`wGamLoOk18_cert` and `wGamSigmaOk18_cert`) compiled `AutSigmaW2` cleanly to `.olean` in `542s` with `9.40 GiB` peak RSS (down from `16.54 GiB`), bringing compiled `.olean` count with valid cache to 18 of 27 modules (`SL2F17` through `AutSigmaW2`).
- [Lean] Isolated and solved the remaining 16 GB CI memory bottleneck on `[17x8] x [17x8]` products in `AutSigmaMid1` and `AutSigma`:
  - Profiling inside Lean's kernel showed `packTreeShift` takes `3.11 GiB` (`8.1s`), while unfactored `outerInt` + `contractOk18Aux` added `+5.37 GiB` and elementwise CPS `l2448RedFused` added `+10 to +13.5 GiB` (`731` separate `18x18` matrix-vector multiplies + `77,760` `redF18` scalar ops cached in `m_whnf_cache`).
  - Zero-CPS factored bilinear multiplication `ok18MulDirect` reduced the multiplication stage from `8.48 GiB` (`29.4s`) to `3.68 GiB` (`10.3s`).
  - Bit-packed three-stage modular reduction `l2448RedPacked` (`redF18Packed` packing 270 slice entries into 1 integer, `redB17Packed` packing 15 `z`-slices, `mapE144RedPacked` packing 17 `y`-slices) reduced full `[17x8] x [17x8]` `AutSigmaMid1` peak RSS from `18.00 GiB` down to `5.87 GiB` (`6,158,948 KB`).

## Next Steps
1. Verify and prove `ok18Kron2DFast2_eq` and `l2448RedPacked_eq` (`= l2448Red`) in a helper or at the top of `AutSigmaMid1.lean` (preserving all 18 compiled `.olean`s through `AutSigmaW2`), so `AutSigmaMid1`, `AutSigmaMid2`, `AutSigma`, and `AutTau1..AutTau` all compile under `6–9.5 GiB` peak RSS.
2. Compile the remaining 9 modules (`AutSigmaMid1` through `SteinbergVerify` and root `TruthMines.InverseGaloisOverQ`), run `lean_targets.py`, `verify_lean.py --compiled --require-compiled`, `check_submission.py`, and `check_prior_art.py`, open the Ready PR, and mark this card `solved`.
