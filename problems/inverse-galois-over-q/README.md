# Inverse Galois Problem over Q — SL_2(F_17)

## Target
Construct an explicit degree-4896 Galois extension M / Q and formalize unconditionally in Lean 4 (v4.35.0, Mathlib v4.35.0) that `IsGalois ℚ M` and `Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`.

## Verified Progress
- Extracted and `nfcertify`-verified a totally real degree-18 `PSL_2(F_17)` polynomial `f_18(x)` over Q from the genus-2 Humbert family `Y_-(17)` at parameter `(2/5, -66/229)` with zero local and global `SL_2(F_17)` lifting obstructions across all 10 ramified primes (`2, 11, 17, 19, 53, 421, 433, 10391, 72949, 134023342983857`).
- Constructed the explicit degree-8 integral odd Weil representation `W_8 : SL_2(F_17) -> GL_8(O_{k_4})` over the PID `k_4 = Q(sqrt(17), sqrt(-3))` (`u^4 - 7 u^2 + 25`, class number 1, discriminant 2601) together with its positive-definite invariant Hermitian form and exact quaternionic intertwiner (`C_0 * bar(C_0) = -I_8`, Frobenius-Schur indicator `-1` over `Q(sqrt(17))`).
- Certified the global maximal order `Lambda_max` isomorphic to `M_8(O_{k_4})` (`|det(T_max)| = 2601^64`) and reduced the lattice-splitting dimension from `256 -> 128 -> 56` using the Hermitian involution (`tau`, `d_tau = 2 * 17 * 19 * 53 * 421 * 433 * 72949`) and commuting order-2 quaternionic ring automorphism (`theta`, `d_theta = 19 * 421 * 433 * 72949`), isolating the 56-dimensional quaternionic-Hermitian sublattices of `M_4(D_{Q(sqrt(17))})` with full 113-bit quad-precision BKZ reduction.
- Compiled and backed up two Lean 4 modules (`SL2F17.lean` and `SteinbergPresentation.lean`, 0 errors, 0 warnings, 0 sorry, 0 native_decide): `Fintype.card SL2F17 = 4896` via the algebraic Bruhat decomposition, central-involution injectivity (`ρ (-1) ≠ 1 -> Function.Injective ρ`), top-level Galois equivalence criterion, and the 3-generator 7-relation Steinberg homomorphism constructor `SL2F17Generators.mkHom : SL2F17 ->* G` with `mkHom (-1) = δ ^ 8`.

## Remaining Steps
- Complete quad-precision BKZ and local unimodularization at `{19, 53, 421, 433, 72949}` on the 128-dim and 56-dim Hermitian transporter sublattices to extract a rank-1 idempotent `e` of `Lambda_max`, descend and height-reduce the Kummer generator `gamma` in `E_144^*` with certified `C_8`-norm `-1`, and compile the explicit degree-4896 tower and automorphism verification modules in Lean 4.
