# Inverse Galois Problem over Q — SL_2(F_17)

Status: open

## Target
Construct an explicit degree-4896 Galois extension M / Q and formalize unconditionally in Lean 4 (v4.35.0, Mathlib v4.35.0) that `IsGalois ℚ M` and `Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`.

## Verified Progress
- Extracted and `nfcertify`-verified a totally real degree-18 `PSL_2(F_17)` polynomial `f_18(x)` over Q from the genus-2 Humbert family `Y_-(17)` at parameter `(2/5, -66/229)` with zero local and global `SL_2(F_17)` lifting obstructions across all 10 ramified primes (`2, 11, 17, 19, 53, 421, 433, 10391, 72949, 134023342983857`).
- Constructed the explicit degree-8 integral odd Weil representation `W_8 : SL_2(F_17) -> GL_8(O_{k_4})` over the PID `k_4 = Q(sqrt(17), sqrt(-3))` (`u^4 - 7 u^2 + 25`, class number 1, discriminant 2601) together with its positive-definite invariant Hermitian form and exact quaternionic intertwiner (`C_0 * bar(C_0) = -I_8`).
- Applied Gurvits congruence Sinkhorn whitening and central `sqrt(-3)` skew-Hermitian division (`F_3`-rank 56, index reduction `3^16`) to reduce the transporter lattice of `Lambda_max ~= M_8(O_{k_4})` from determinant norm `~10^283` all the way down to the exact unimodular `Herm_8(O_{k_4})` covolume (`log10(det G_128) = 105.4675 = log10(17^8 * 2601^28)`), isolating elements with `|N_{F_1/Q}(det T)| = 1` (exact unimodular unit) and `19`, and pinning down the 8-point `Q(sqrt(17))`-regulator shift grid (`log(rho) = 0.021 + k * reg / 8`).
- Compiled and backed up two Lean 4 modules (`SL2F17.lean` and `SteinbergPresentation.lean`, 1153 lines, 0 errors, 0 warnings, 0 sorry, 0 native_decide) on `fork/inverse-galois-over-q`: `Fintype.card SL2F17 = 4896` via the algebraic Bruhat decomposition, central-involution injectivity, top-level Galois equivalence criterion, and the 3-generator 7-relation Steinberg homomorphism constructor `SL2F17Generators.mkHom : SL2F17 ->* G`.

## Remaining Steps
- Run BKZ-46 re-leveling and unpruned full-128 exact USVP (`R^2 = 2.25`) across the 8 pinned `Q(sqrt(17))`-regulator shifts on the unimodular `Herm_8(O_{k_4})` transporter lattice to extract `E_11` (`|N(Nrd)| = 0`), split to a rank-1 idempotent `e`, descend and height-reduce the Kummer generator `gamma` in `E_144^*` with certified `C_8`-norm `-1`, and compile the explicit degree-4896 tower and 7-relation automorphism verification modules in Lean 4.
