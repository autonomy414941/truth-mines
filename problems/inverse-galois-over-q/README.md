# Inverse Galois Problem over Q — SL_2(F_17)

## Target
Construct an explicit degree-4896 Galois extension M / Q and formalize unconditionally in Lean 4 (v4.35.0, Mathlib v4.35.0) that `IsGalois ℚ M` and `Nonempty ((M ≃ₐ[ℚ] M) ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 17))`.

## Verified Progress
- Extracted and `nfcertify`-verified a totally real degree-18 `PSL_2(F_17)` polynomial `f_18(x)` over Q from the genus-2 Humbert family `Y_-(17)` at parameter `(2/5, -66/229)` with zero local and global `SL_2(F_17)` lifting obstructions across all 10 ramified primes (`2, 11, 17, 19, 53, 421, 433, 10391, 72949, 134023342983857`).
- Constructed the explicit degree-8 integral odd Weil representation `W_8 : SL_2(F_17) -> GL_8(O_{k_4})` over the PID `k_4 = Q(sqrt(17), sqrt(-3))` (`u^4 - 7 u^2 + 25`, class number 1, discriminant 2601) together with its positive-definite invariant Hermitian form.
- Computed the saturated `C_8`-isotypic integral basis of `O_{E_144}` and certified all 256 exact integer structure-constant matrices of a global maximal order `Lambda_max` isomorphic to `M_8(O_{k_4})` (`|det(T_max)| = 2601^64`), reduced via progressive BKZ up to block size 46 (`||V||^2 = 6284.24`, `|N_{k_4/Q}(Nrd)| = 2.08e31`).
- Compiled the Lean 4 foundation module (`SL2F17.lean`, 0 errors, 0 warnings, 0 sorry, 0 native_decide) proving `Fintype.card SL2F17 = 4896` via the algebraic Bruhat decomposition, central-involution injectivity (`ρ (-1) ≠ 1 -> Function.Injective ρ`), and the top-level Galois group equivalence criterion.

## Remaining Steps
- Complete deterministic rank reduction of `Lambda_max ~= M_8(O_{k_4})` to a rank-1 idempotent `e`, run two-step Galois descent (`k_4 -> Q(sqrt(17)) -> Q`) to extract and height-reduce the Kummer generator `gamma` in `E_144^*` with certified `C_8`-norm `-1`, and compile the tower and Steinberg presentation modules in Lean 4.
